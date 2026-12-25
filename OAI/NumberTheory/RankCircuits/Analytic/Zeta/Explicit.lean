-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Arch
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Decay
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Partial

/-! Explicit formula in the two-integral normalization. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open Set Complex Moments Filter DirSeries

variable {K : Type*} [Field K] [NumberField K]

def Spectrum.signal (w : Spectrum K) (x : ℝ) :=
  ((((x:ℂ)^w.z + (x:ℂ)^(1-w.z)) - 1) - x) / (2*w.z*(1-w.z))

def waves (K : Type*) [Field K] [NumberField K] (x : ℝ) :=
  ∑' w : Spectrum K, w.signal x

lemma cpow_le {z : ℂ} (hz : 0 < z.re) {x : ℝ} (hx : x ∈ Moments.I) :
    ‖(x:ℂ)^z‖ ≤ 1 := by
  rcases hx.1.eq_or_lt with e | hp
  · have hn : z ≠ 0 := by intro he; simp [he] at hz
    rw [← e, ofReal_zero, zero_cpow hn, norm_zero]
    exact zero_le_one
  rw [norm_cpow_eq_rpow_re_of_pos hp]
  exact Real.rpow_le_one hx.1 hx.2 hz.le

variable [IsGalois ℚ K]

namespace Spectrum

variable (w : Spectrum K)

lemma strip' : 0 < (1-w.z).re := by rw [sub_re, one_re]; exact sub_pos.mpr w.strip.2

lemma norm_signal {x : ℝ} (hx : x ∈ Moments.I) : ‖w.signal x‖ ≤ 2*w.mass := by
  rw [signal, mass, norm_div, norm_mul, norm_mul, norm_ofNat, mul_assoc, div_mul_eq_div_div_swap,
    ← mul_div_assoc]
  have hp := norm_pos_iff.mpr w.ne
  have hq := norm_pos_iff.mpr w.one_sub_ne
  have hj := norm_sub_le (((x:ℂ)^w.z + (x:ℂ)^(1-w.z))-1) (x:ℂ)
  rw [norm_real, Real.norm_of_nonneg hx.1] at hj
  have hk := norm_sub_le ((x:ℂ)^w.z + (x:ℂ)^(1-w.z)) 1
  rw [norm_one] at hk
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := ofReal x ^ z w
   let q3 := 1 - z w
   let q4 := ofReal x ^ q3
   let q5 := q2 + q4
   let q6 := ‖q5 - 1 - ofReal x‖
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q8 := ‖q3‖
   let q9 := ‖z w‖ * q8
   let q11 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q12 := q9⁻¹
   have q14 := fun (q10 : 0 < q12) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q12 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q12) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.azr ℝ _ _)) q10
   let q16 := Cash.Proof.pre q8 1 Cash.Proof.eps
   have q17 := Cash.Proof.preL (‖z w‖) _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q16)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 (@Eq.refl Bool true)
   have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 (‖z w‖)) (@Cash.Proof.normAtom ℝ q11 q8) q18
   let q20 := Cash.Proof.pre ‖z w‖ 1 q16
   have q21 := @Cash.Proof.cLeaf ℝ q11 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q11) (Cash.Proof.normNeg _ _ _ q19 q21) (@Cash.Proof.azl ℝ _ _)
   have q24 := fun (q15 : q9 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 q15
   have q25 := And.right (And.right (@Cash.Rules.inv_rule ℝ q11 q9))
   have q27 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 (‖z w‖)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q11) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.azr ℝ _ _)) hp
   have q28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q8) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q11) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) hq
   have q29 := @Cash.Proof.cLeaf ℝ q11 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q31 := fun (q26 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)) => have q30 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 (Cash.Proof.hmul _ _ _ _ _ q27 q28 q18) q29 :); (Cash.Proof.hfalse q30 :)
   have q32 := Or.resolve_right (Or.imp q14 q24 (And.left q25)) q31
   let q33 := ‖q4‖
   let q34 := Cash.Proof.pre q33 1 Cash.Proof.eps
   have q35 := @Cash.Proof.cLeaf ℝ q11 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 q33) q35
   have q37 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
   have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q11) q36 q37
   have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 (cpow_le (@strip' _ _ qi2 qi3 w) hx)
   let q40 := Cash.Proof.pre q12 1 Cash.Proof.eps
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q40) (@Eq.refl Bool true)
   have q42 := @Cash.Proof.preL ℝ _ q12 Cash.Proof.eps q34 q34 1 (@Cash.Proof.epsL ℝ q11 q34)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q42 (@Eq.refl Bool true)
   let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
   let q45 := Cash.Proof.pre q12 1 q34
   have q46 := @Cash.Proof.aj ℝ q11 q44 (Cash.Proof.leaf ⟨0, 1, 0⟩ q45)
   have q47 := Cash.Proof.hmul _ _ _ _ _ q32 q39 (Cash.Proof.mulR _ _ _ _ _ _ q41 q43 q46)
   let q48 := Cash.Proof.pre x 1 Cash.Proof.eps
   have q49 := @Cash.Proof.cLeaf ℝ q11 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 x) q49
   have q51 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q48)
   have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q11) q50 q51
   have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q52 (And.right hx)
   have q54 := Cash.Proof.preL q12 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q48)
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q54 (@Eq.refl Bool true)
   let q56 := Cash.Proof.pre q12 1 q48
   have q57 := @Cash.Proof.aj ℝ q11 q44 (Cash.Proof.leaf ⟨0, 1, 0⟩ q56)
   have q58 := Cash.Proof.hmul _ _ _ _ _ q32 q53 (Cash.Proof.mulR _ _ _ _ _ _ q41 q55 q57)
   let q59 := ‖q2 + q4‖
   let q60 := Cash.Proof.pre q59 1 Cash.Proof.eps
   let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
   have q62 := @Cash.Proof.ajs ℝ q11 q61 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q63 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q59) (@Cash.Proof.normOne ℝ q11) q62
   let q64 := ‖q5 - 1‖
   let q65 := Cash.Proof.pre q64 1 Cash.Proof.eps
   have q66 := @Cash.Proof.cLeaf ℝ q11 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q67 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 q64) q66
   let q68 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
   have q69 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q61 q68)
   have q70 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q11 q61 q68) q69
   have q71 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q63 q67 q70) hk
   have q72 := @Cash.Proof.preL ℝ _ q12 Cash.Proof.eps q60 q60 1 (@Cash.Proof.epsL ℝ q11 q60)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 (@Eq.refl Bool true)
   have q74 := @Cash.Proof.preL ℝ _ q12 Cash.Proof.eps q65 q65 1 (@Cash.Proof.epsL ℝ q11 q65)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q74 (@Eq.refl Bool true)
   let q76 := Cash.Proof.pre q12 1 q60
   let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ q76
   let q78 := Cash.Proof.pre q12 1 q65
   have q79 := @Cash.Proof.aj ℝ q11 q77 (Cash.Proof.leaf ⟨0, 1, 0⟩ q78)
   have q80 := Cash.Proof.mulR _ _ _ _ _ _ q41 (Cash.Proof.mulR _ _ _ _ _ _ q73 q75 q79) (@Cash.Proof.aj ℝ _ q44 _)
   have q81 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q64) (@Cash.Proof.normAtom ℝ q11 x) (@Cash.Proof.aj ℝ _ _ _)
   let q82 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q83 := @Cash.Proof.cLeaf ℝ q11 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q84 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 q6) q83
   let q85 := Cash.Proof.leaf ⟨0, 1, 0⟩ q82
   have q86 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q48) q85
   have q87 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q48) q85)
   have q88 := Cash.Proof.normSub _ _ _ _ _ q81 q84 (Cash.Proof.left1 _ _ _ _ _ q86 q87)
   have q89 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q88 hj
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
   have q92 := @Cash.Proof.preL ℝ _ q12 Cash.Proof.eps q82 q82 1 (@Cash.Proof.epsL ℝ q11 q82)
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q92 (@Eq.refl Bool true)
   let q94 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
   let q95 := Cash.Proof.pre q12 1 q82
   let q96 := Cash.Proof.leaf ⟨0, 1, 0⟩ q95
   have q97 := Cash.Proof.mulR _ _ _ _ _ _ q91 q93 (@Cash.Proof.ajs ℝ q11 q94 q96)
   let q98 := Cash.Proof.node q96 q94
   have q99 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q78) q98
   have q100 := Cash.Proof.hmul _ _ _ _ _ q32 q89 (Cash.Proof.mulR _ _ _ _ _ _ q90 q97 q99)
   have q101 := @Cash.Proof.cLeaf ℝ q11 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q102 := @Cash.Proof.left1 ℝ _ q77 (Cash.Proof.leaf ⟨0, 1, 0⟩ q78) (Cash.Proof.leaf ⟨1, 0, 0⟩ q78) Cash.Proof.z q77 q101 (@Cash.Proof.azr ℝ q11 q77)
   have q103 := Cash.Proof.right0 _ _ _ _ _ q102 (@Cash.Proof.aj ℝ q11 q77 q98)
   have q104 := @Cash.Proof.aj ℝ q11 q44 (Cash.Proof.node q77 q98)
   have q105 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q32 q71 q80) q100 (Cash.Proof.left1 _ _ _ _ _ q103 q104)
   have q106 := @Cash.Proof.preR ℝ _ q12 q82 Cash.Proof.eps q82 1 (@Cash.Proof.epsR ℝ q11 q82)
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 (@Eq.refl Bool true)
   have q108 := Cash.Proof.invOther _ _ _ _ q19 q19 (@Cash.Proof.normAtom ℝ q11 q12)
   have q109 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q6) q108 q107
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps) rfl
   have q111 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q11 2) q110
   have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q11 q95) (@Eq.refl Bool true)
   let q113 := Cash.Proof.leaf ⟨1, 0, 0⟩ q95
   have q114 := @Cash.Proof.normMul ℝ _ (q6 / (‖z w‖ * ‖q3‖)) ((2)⁻¹) q113 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q95) (Eq.trans (@Cash.Rules.div_rule ℝ _ q6 _) q109) q111 q112
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps) rfl
   have q116 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q11 2) (@Cash.Proof.normOne ℝ q11) q115
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 q40) (@Eq.refl Bool true)
   have q118 := @Cash.Proof.normMul ℝ _ (2 * 1) q12 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q44 (Cash.Proof.leaf ⟨2, 0, 0⟩ q40) q116 (@Cash.Proof.normAtom ℝ q11 q12) q117
   have q119 := Eq.trans (@Cash.Rules.div_rule ℝ q11 (2 * 1) q9) q118
   have q120 := @Cash.Proof.cLeaf ℝ q11 q40 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let q121 := Cash.Proof.leaf ⟨0, 2, 0⟩ q40
   have q122 := @Cash.Proof.normNeg ℝ _ (2 * 1 / q9) (Cash.Proof.leaf ⟨2, 0, 0⟩ q40) q121 q119 q120
   have q123 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q114) q122 (@Cash.Proof.ajs ℝ _ _ q121)
   have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q11 q40) rfl
   have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q95) rfl
   have q127 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨0, 4, 0⟩ q40) q113
   have q129 := @norm_add_le ℂ SeminormedAddCommGroup.toSeminormedAddGroup q2 q4
   have q130 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 ‖q2‖) (@Cash.Proof.normAtom ℝ q11 q33) (@Cash.Proof.ajs ℝ _ _ _)
   have q131 := @Cash.Proof.cLeaf ℝ q11 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q132 := Cash.Proof.leaf ⟨0, 1, 0⟩ q60
   have q133 := @Cash.Proof.normNeg ℝ _ q59 q61 q132 (@Cash.Proof.normAtom ℝ q11 q59) q131
   let q134 := Cash.Proof.pre ‖q2‖ 1 Cash.Proof.eps
   let q135 := Cash.Proof.leaf ⟨1, 0, 0⟩ q134
   have q136 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q34) (Cash.Proof.node q132 q135)
   have q137 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q11 q135 q132) q136
   have q138 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q130 q133 q137) q129
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
   have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q72 rfl
   have q141 := @Cash.Proof.preL ℝ _ q12 Cash.Proof.eps q134 q134 1 (@Cash.Proof.epsL ℝ q11 q134)
   have q142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q141 (@Eq.refl Bool true)
   let q143 := Cash.Proof.leaf ⟨0, 1, 0⟩ q76
   let q144 := Cash.Proof.pre q12 1 q134
   let q145 := Cash.Proof.leaf ⟨1, 0, 0⟩ q144
   have q146 := Cash.Proof.mulR _ _ _ _ _ _ q140 q142 (@Cash.Proof.aj ℝ q11 q143 q145)
   let q147 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
   have q148 := @Cash.Proof.aj ℝ q11 q147 (Cash.Proof.node q143 q145)
   have q149 := Cash.Proof.hmul _ _ _ _ _ q32 q138 (Cash.Proof.mulR _ _ _ _ _ _ q139 q146 q148)
   have q151 := @Cash.Proof.cLeaf ℝ q11 q134 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q152 := @Cash.Proof.normNeg ℝ _ ‖q2‖ q135 (Cash.Proof.leaf ⟨0, 1, 0⟩ q134) (@Cash.Proof.normAtom ℝ q11 ‖q2‖) q151
   have q153 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q134)
   have q154 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q11) q152 q153
   have q155 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q154 (cpow_le (And.left (@strip _ _ qi2 qi3 w)) hx)
   have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q141 rfl
   have q157 := @Cash.Proof.aj ℝ q11 q44 (Cash.Proof.leaf ⟨0, 1, 0⟩ q144)
   have q158 := Cash.Proof.hmul _ _ _ _ _ q32 q155 (Cash.Proof.mulR _ _ _ _ _ _ q41 q156 q157)
   have q159 := @Cash.Proof.aLeaf ℝ q11 q40 (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   let q160 := Cash.Proof.leaf ⟨0, 3, 0⟩ q40
   have q161 := Cash.Proof.left0 _ _ _ _ _ q159 (@Cash.Proof.aj ℝ q11 q160 q147)
   have q162 := @Cash.Proof.cLeaf ℝ q11 q144 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q163 := @Cash.Proof.left1 ℝ _ q113 q145 (Cash.Proof.leaf ⟨0, 1, 0⟩ q144) Cash.Proof.z q113 q162 (@Cash.Proof.azr ℝ q11 q113)
   have q164 := Cash.Proof.left1 _ _ _ _ _ q163 (@Cash.Proof.aj ℝ q11 q143 q113)
   have q165 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q160 q147) (Cash.Proof.node q143 q113)
   have q167 := @Cash.Proof.cLeaf ℝ q11 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q168 := @Cash.Proof.cLeaf ℝ q11 q95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q169 := @Cash.Proof.left0 ℝ _ q96 q94 q113 Cash.Proof.z q94 q168 (@Cash.Proof.azl ℝ q11 q94)
   have q170 := @Cash.Proof.both ℝ _ q77 q98 q143 q113 Cash.Proof.z q94 q94 q167 q169 (@Cash.Proof.azl ℝ q11 q94)
   have q171 := @Cash.Proof.aLeaf ℝ q11 q40 (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 2, 0⟩) rfl
   have q172 := @Cash.Proof.right0 ℝ _ q160 q147 q44 q121 (Cash.Proof.node q121 q147) q171 (@Cash.Proof.aj ℝ q11 q121 q147)
   have q173 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q121 q147) q94
   have q175 := @Cash.Proof.cLeaf ℝ q11 q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q176 := @Cash.Proof.aLeaf ℝ q11 q40 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   let q177 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
   have q178 := Cash.Proof.right0 _ _ _ _ _ q176 (@Cash.Proof.aj ℝ q11 q177 q147)
   have q179 := @Cash.Proof.azr ℝ q11 (Cash.Proof.node q177 q147)
   have q182 := fun (q1 : ¬q6 / (‖z w‖ * ‖q3‖) / 2 ≤ 2 * 1 / q9) => have q124 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q123 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q128 := (Cash.Proof.hmul _ _ _ _ _ q124 (@Cash.Proof.hpos ℝ q11
     (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q125 q126 q127) :); have q150 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q128 q149 (@Cash.Proof.both ℝ _ _ q113 q147 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q147)
     (@Cash.Proof.right1 ℝ _ q143 q145 q113 _ _ (@Cash.Proof.aj ℝ _ q113 q145) (@Cash.Proof.aj ℝ _ q143 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q166 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q150 q158
     (Cash.Proof.both _ _ _ _ _ _ _ q161 q164 q165) :); have q174 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q105 q166 (Cash.Proof.both _ _ _ _ _ _ _ q172 q170 q173) :);
     have q180 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q58 q174 (Cash.Proof.both _ _ _ _ _ _ _ q178 q175 q179) :); have q181 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q47 q180
     (@Cash.Proof.both ℝ _ q44 _ q177 q147 _ _ _ (@Cash.Proof.cLeaf ℝ _ q40 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q45 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q181 :)
   exact Classical.byContradiction q182)

lemma signal_moment (n : ℕ) :
    Moment n w.signal (-w.fraction (n+2)) := by
  have u := (unit n).cast
  have v := (linear n).cast
  push_cast at u v
  refine (((((Moments.cpow n w.strip.1).add (Moments.cpow n w.strip')).sub u).sub v).div _).reval ?_
  rw [fraction, show (n:ℂ)+w.z+1 = -(1-(n+2)-w.z) by ring,
    show (n:ℂ)+(1-w.z)+1 = n+2-w.z by ring]
  have ha : 1 - ((n:ℂ)+2) - w.z ≠ 0 := by
    intro e; apply_fun Complex.re at e; simp at e; (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1 qi2 qi3
                                                    let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                    have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                    have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                                    have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q3 q4
                                                    have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 (@Cash.Rules.natNonneg ℝ q2 n)
                                                    have q7 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                    have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q9 := Cash.Proof.both _ _ _ _ _ _ _ q7 q8 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                    have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _)) q9
                                                    have q11 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q12 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                                    have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q10 (Cash.Proof.right0 _ _ _ _ _ q11 q12)
                                                    have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (z w).re 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 ((z w).re)) q14
                                                    have q16 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))) (Cash.Proof.leaf
                                                      ⟨0, 1, 0⟩ (Cash.Proof.pre (z w).re 1 Cash.Proof.eps))
                                                    have q17 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q18 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q19 := Cash.Proof.both _ _ _ _ _ _ _ q17 q18 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                    have q20 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (z w).re 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                    have q22 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q15 q16) q21
                                                    have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q22 (@Cash.Proof.azl ℝ _ _)
                                                    have q24 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q23 e
                                                    have q25 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (z w).re 1 Cash.Proof.eps)
                                                    have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q25 rfl
                                                    have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                    have q28 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                                                    have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q28 rfl
                                                    have q30 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q27 q29 q12) q26 q16
                                                    have q31 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.heqMul _ _ _ q24 q30) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                      (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                    have q32 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ((z w).re)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2)
                                                      (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (@strip _ _ qi2 qi3 w))
                                                    have q33 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                                    have q34 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q31 q32 (Cash.Proof.left1 _ _ _ _ _ q20 q33)
                                                    have q35 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q6 q34 q8
                                                    exact Classical.byContradiction (fun (q1 : ¬False) => Cash.Proof.hfalse q35))
  have hb : (n:ℂ)+2-w.z ≠ 0 := by
    intro e; apply_fun Complex.re at e; simp at e; (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1 qi2 qi3
                                                    let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                    have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (z w).re 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 ((z w).re)) q3
                                                    have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (z w).re 1 Cash.Proof.eps))
                                                    have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q4 q5
                                                    have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q6 (And.right (@strip _ _ qi2 qi3 w))
                                                    have q8 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                    have q9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (@Cash.Proof.normNat ℝ q2 2) q8
                                                    have q10 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))) (Cash.Proof.leaf
                                                      ⟨0, 1, 0⟩ (Cash.Proof.pre (z w).re 1 Cash.Proof.eps))
                                                    have q11 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                    have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q13 := Cash.Proof.both _ _ _ _ _ _ _ q11 q12 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                    have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (z w).re 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q15 := Cash.Proof.both _ _ _ _ _ _ _ q13 q14 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                    have q16 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ q9 q4 q10) q15
                                                    have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q16 (@Cash.Proof.azl ℝ _ _)
                                                    have q18 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q17 e
                                                    have q19 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q20 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                                    have q21 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))) (Cash.Proof.leaf
                                                      ⟨1, 0, 0⟩ (Cash.Proof.pre (z w).re 1 Cash.Proof.eps))
                                                    have q22 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q19 q20) q21
                                                    have q23 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q18 q22
                                                    have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                    have q25 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                                    have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q24 q25
                                                    have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 (@Cash.Rules.natNonneg ℝ q2 n)
                                                    have q28 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q23 q27 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                                                      (@Cash.Proof.aj ℝ _ _ _))
                                                    have q29 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q28 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q14 (@Cash.Proof.azl ℝ q2 Cash.Proof.z))
                                                    exact Classical.byContradiction (fun (q1 : ¬False) => Cash.Proof.hfalse q29))
  field_simp [w.ne, w.one_sub_ne]
  ring

end Spectrum

variable (K)

lemma waves_sum {x : ℝ} (hx : x ∈ Moments.I) :
    HasSum (fun w : Spectrum K ↦ w.signal x) (waves K x) :=
  ((summable_mass K).mul_left 2 |>.of_norm_bounded (fun w ↦ w.norm_signal hx)).hasSum

lemma wave_moment (n : ℕ) : Moment n (waves K) (-formGrad K (n+2)) := by
  have := countable_spectrum K
  have hm := Moment.tsum_both (fun w : Spectrum K ↦ w.signal_moment n)
    ((summable_mass K).mul_left 2) (by
      intro w x hx
      rw [RCLike.ofReal_eq_complex_ofReal, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hx.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans
        (w.norm_signal hx))
  refine hm.1.reval (tendsto_nhds_unique (hm.2.hasSum.comp (packet_top K)) ?_)
  simp only [Function.comp_def, Finset.sum_neg_distrib]
  exact (partial_limit K (by simp; (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                    have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                    have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast n)) q4 q5
                                    have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (@Cash.Rules.natNonneg ℝ q3 n)
                                    have q8 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                    have q9 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q10 := Cash.Proof.both _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast n)) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _)) q10
                                    have q12 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q13 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                    have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q11 (Cash.Proof.right0 _ _ _ _ _ q12 q13)
                                    have q16 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q17 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                    have q20 := fun (q1 : @Not (@LT.lt ℝ _ 1 (Nat.cast n + 2))) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (Cash.Proof.negLT _ _ _ q1) :); have q18 := (Cash.Proof.hadd _ _ _ _ _
                                      (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q15 (Cash.Proof.right0 _ _ _ _ _ q16 q17) :); have q19 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q18 q9 :); (Cash.Proof.hfalse q19 :)
                                    exact Classical.byContradiction q20))).neg

def ramps (x : ℝ) := ∑' q : PP, von K q * max (Real.exp (-q.y)-x) 0

omit [NumberField K] [IsGalois ℚ K] in
lemma ramps_cut (x t : ℝ) (hx : Real.exp (-t) ≤ x) :
    ramps K x = ∑ q ∈ through t, von K q * max (Real.exp (-q.y)-x) 0 := by
  refine tsum_eq_sum (fun q hq ↦ ?_)
  rw [mem_through, not_le] at hq
  rw [max_eq_right (sub_nonpos.mpr ((Real.exp_le_exp.mpr (neg_le_neg hq.le)).trans hx)),
    mul_zero]

private lemma bound {x c : ℝ} (hx : x ∈ Moments.I) (hc : 0 ≤ c)
    (n : ℕ) (hn : 0 < n) (m : ℝ) (hm : 0 ≤ m) :
    ‖x^n * (m * max (c-x) 0)‖ ≤ m * c^2 := by
  by_cases h : x ≤ c
  · have hp : x^n ≤ x := by
      cases n with
      | zero => cases hn
      | succ n => rw [pow_succ]; exact mul_le_of_le_one_left hx.1 (pow_le_one₀ hx.1 hx.2)
    rw [max_eq_left (sub_nonneg.mpr h), mul_left_comm,
      Real.norm_of_nonneg (mul_nonneg hm (mul_nonneg (pow_nonneg hx.1 _) (sub_nonneg.mpr h)))]
    apply mul_le_mul_of_nonneg_left _ hm
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := x ^ n
     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     let q5 := Cash.Proof.pre x 1 Cash.Proof.eps
     let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
     have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q4 (@Cash.Proof.azr ℝ q3 q6)
     have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (And.left hx)
     have q11 := fun (q9 : 0 ≤ x ^ n) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3)
       (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q9
     have q13 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q13
     let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
     have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q14 (@Cash.Proof.azl ℝ q3 q15)
     have q18 := fun (q12 : x < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 q12
     have q19 := Or.imp q11 q18 (And.left (@Cash.Rules.powFacts ℝ q3 x n))
     have q21 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q23 := fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.gt q15) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q20 q8 q21)
     have q24 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q5)
     have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
     have q26 := Cash.Proof.hmul _ _ _ _ _ q8 (Or.resolve_right q19 q23) q25
     let q27 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q28 := @Cash.Proof.cLeaf ℝ q3 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q28
     let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
     have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q29 (@Cash.Proof.aj ℝ q3 q6 q30)
     have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 hp
     have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ c x _ q15 _ (@Cash.Proof.normAtom ℝ _ c) q14 (@Cash.Proof.ajs ℝ _ _ q15)) h
     have q34 := @Cash.Proof.right0 ℝ _ q6 q30 q15 Cash.Proof.z q30 q21 (@Cash.Proof.azl ℝ q3 q30)
     let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)
     have q36 := @Cash.Proof.left0 ℝ _ q15 q35 (Cash.Proof.node q6 q30) q30 (Cash.Proof.node q30 q35) q34 (@Cash.Proof.aj ℝ q3 q30 q35)
     have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 c) q4 (@Cash.Proof.azr ℝ q3 q35)
     have q38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q37 hc
     have q39 := Cash.Proof.preR c _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q27)
     have q40 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q39 rfl
     have q41 := Cash.Proof.preB c _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
     have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
     have q43 := Cash.Proof.mulL _ _ _ _ _ _ q40 q42 (@Cash.Proof.ajs ℝ _ _ _)
     have q44 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q33 q32 q36) q38 q43
     have q45 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q5)
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q45 rfl
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
     have q48 := Cash.Proof.mulR _ _ _ _ _ _ q46 q47 (@Cash.Proof.aj ℝ _ _ _)
     have q49 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normSub ℝ _ c x q35 q15 _ (@Cash.Proof.normAtom ℝ q3 c) q14 (@Cash.Proof.ajs ℝ _ q35 q15)) q48
     have q50 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 c)
     have q51 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre c 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q52 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q50 q42) q51
     have q53 := Cash.Proof.normSub _ _ _ _ _ q49 q52 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q56 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q2 1 q5) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q58 := fun (q1 : ¬q2 * (c - x) ≤ c ^ 2) => have q54 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q53 (Cash.Proof.negLE _ _ _ q1) :); have q55 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q44 q54
       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q51 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :);
       have q57 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q26 q55 q56 :); (Cash.Proof.hfalse q57 :)
     exact Classical.byContradiction q58)
  rw [max_eq_right (by (set_option backward.isDefEq.respectTransparency false in
                        let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 c) q3
                        have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps))
                        have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q4 q5
                        have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ h)
                        have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                        have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q9
                        have q11 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                        have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 c) q10 q11
                        have q13 := @Cash.Proof.azr ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)))
                        have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q16 := Cash.Proof.both _ _ _ _ _ _ _ q9 q15 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                        have q18 := fun (q1 : ¬c - x ≤ 0) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q12 q8 q13) (Cash.Proof.negLE _ _ _ q1) :);
                          (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q7 q14 q16) :)
                        exact Classical.byContradiction q18))]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := x ^ n * (m * 0)
   let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q5 := @Cash.Proof.mzr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 Cash.Proof.eps))
   have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 m) (@Cash.Proof.normZero ℝ q4) q5
   have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (x ^ n)) q6 (@Cash.Proof.mzr ℝ _ _)
   have q8 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre |q2| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q2|)) q8
   have q10 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |q2| 1 Cash.Proof.eps))
   have q12 := fun (q3 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q7 q9 q10) q3
   have q15 := fun (q13 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ q2 _ _ q7 (@Cash.Proof.azl ℝ _ _)) q9 q10) q13
   have q16 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q2))
   have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q19 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 Cash.Proof.eps))
   have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 m) q18 q19
   have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 hm
   have q22 := Cash.Proof.preB c _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
   have q24 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre c 2 Cash.Proof.eps)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL m _ _ _ 1 q24) rfl
   have q26 := Cash.Proof.hmul _ _ _ _ _ q21 (Cash.Proof.hsq _ _ q23) q25
   have q27 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 c)
   have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 m) (Cash.Proof.powDouble _ _ _ _ q27 q23) q25
   have q29 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre m 1 (Cash.Proof.pre c 2 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q30 := Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.realNorm q2) (@Cash.Proof.normAtom ℝ q4 (|q2|))) (Cash.Proof.normNeg _ _ _ q28 q29) (@Cash.Proof.aj ℝ _ _ _)
   have q37 := fun (q1 : ¬‖q2‖ ≤ m * c ^ 2) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q32 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q26 q31
     (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q29 (@Cash.Proof.azr ℝ _ _)) :); have q34 := (fun (q17 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |q2| 1 Cash.Proof.eps))) =>
     have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q17 q32 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) :); (Cash.Proof.hfalse q33 :) :); have q35 := (Or.resolve_left (Or.imp q12 q15 (And.right q16)) q34 :);
     have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q35 q32 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) :); (Cash.Proof.hfalse q36 :)
   exact Classical.byContradiction q37)

lemma ramps_moment (n : ℕ) (hn : 0 < n) :
    Moment n (fun x ↦ (ramps K x : ℂ)) (pitch K (n+2)) := by
  have hc (q : PP) : Real.exp (-q.y) ∈ Moments.I :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr q.y_pos.le)⟩
  have hm := Moment.tsum_both
    (fun q ↦ (ramp n (hc q)).smul (von K q)) (abs_von K (σ := 2) (by norm_num))
    (fun q x hx ↦ by
      rw [norm_real, Real.norm_of_nonneg (von_nonneg K q),
        show -2*q.y = (2:ℕ)* -q.y by (set_option backward.isDefEq.respectTransparency false in
                                      have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let qq3 := -2 * PP.y q
                                      let qq4 := Nat.cast 2 * -PP.y q
                                      let qq6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                      have qq7 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (PP.y q) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 (PP.y q)) qq7
                                      have qq9 := @Cash.Proof.epsL ℝ qq6 (Cash.Proof.pre (PP.y q) 1 Cash.Proof.eps)
                                      have qq10 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) qq9 rfl
                                      have qq11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq6 2) qq8 qq10
                                      have qq12 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                      have qq13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq6 2) qq12
                                      have qq14 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) qq9 rfl
                                      have qq15 := Cash.Proof.normMul _ _ _ _ _ qq13 (@Cash.Proof.normAtom ℝ qq6 (PP.y q)) qq14
                                      have qq16 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (PP.y q) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have qq17 := Cash.Proof.normSub _ _ _ _ _ qq11 (Cash.Proof.normNeg _ _ _ qq15 qq16) qq16
                                      have qq18 := fun (qq5 : Cash.Proof.cmp Cash.Proof.Kind.gt qq3 qq4) => Cash.Proof.certify _ _ _ _ qq17 qq5
                                      have qq20 := Cash.Proof.normSub _ _ _ _ _ qq15 (Cash.Proof.normNeg _ _ _ qq11 qq16) qq16
                                      have qq21 := fun (qq19 : Cash.Proof.cmp Cash.Proof.Kind.gt qq4 qq3) => Cash.Proof.certify _ _ _ _ qq20 qq19
                                      have qq23 := @Cash.Proof.mzl ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                      have qq24 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ qq6) qq23
                                      have qq26 := fun (qq22 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have qq25 := (Cash.Proof.hadd _ _ _ _ _ qq22 qq24 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z) :);
                                        (Cash.Proof.hfalse qq25 :)
                                      have qq29 := fun (qq1 : ¬qq3 = qq4) => have qq27 := (Or.resolve_left (Or.imp qq18 qq21 (Cash.Proof.neCases _ _ _ qq1)) qq26 :); have qq28 := (Cash.Proof.hadd _ _ _ _ _ qq27 (@Cash.Proof.hz ℝ qq6)
                                        (@Cash.Proof.azl ℝ qq6 Cash.Proof.z) :); (Cash.Proof.hfalse qq28 :)
                                      exact Classical.byContradiction qq29), Real.exp_nat_mul]
      exact bound hx (hc q).1 n hn _ (von_nonneg K q))
  refine hm.1.cast.reval ?_
  rw [pitch, total, Complex.ofReal_tsum]
  refine tsum_congr fun q ↦ ?_
  rw [term, ← Real.exp_nat_mul]
  push_cast
  ring_nf

def offsetTerm := d K / 2 * Real.eulerMascheroniConstant - C K

lemma explicit {x : ℝ} (hx : x ∈ Ioc 0 1) :
    waves K x = (( (1-x)*Real.log x + offsetTerm K * (1-x) +
      d K / 2 * arch (k K) x + ramps K x : ℝ) : ℂ) := by
  refine moment_unique (g := fun x ↦ (( (1-x)*Real.log x + offsetTerm K * (1-x) +
    d K / 2 * arch (k K) x + ramps K x : ℝ) : ℂ)) ?_ hx
  intro j
  let n := 2*j+2
  have hn : 0 < n := by omega
  refine ⟨_, wave_moment K n, ?_⟩
  obtain ⟨m,hm⟩ : k K ∣ n+2 := by rcases k_cases K with h|h <;> rw [h] <;> omega
  have h := ((((poleTerm n hn).add ((line n).smul (offsetTerm K))).cast.add
    ((arch_moment (k K) n m (by rcases k_cases K with h|h <;> omega) hm).smul
      ((d K : ℂ)/2))).add (ramps_moment K n hn))
  change Moment n _ _
  push_cast at h ⊢
  refine h.reval ?_
  rw [offsetTerm, formGrad]
  push_cast
  ring

end OAI.NumberTheory.RankCircuits.Zeta
