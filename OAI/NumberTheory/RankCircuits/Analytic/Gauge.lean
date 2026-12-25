-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Cash
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.GScan

open Real Set

lemma exp_pair (x : ℝ) : exp x * exp (-x) = 1 := by rw [← exp_add]; simp


/-- Unlimited quadratic-Gaussian gauge. -/
def free (s : ℝ) : ℝ := (s * log s - s) / 2

def plane (s h : ℝ) : ℝ := s * h - (exp h)^2 / 2

/-- Limit slopes to restrict gauge growth. -/
def gauge (g s : ℝ) : ℝ :=
  sSup (plane s '' Icc (-g) g)

lemma gauge_support {g : ℝ} (hg : 0 ≤ g) (s : ℝ) :
    ∃ h, |h| ≤ g ∧ gauge g s = plane s h ∧
      ∀ k, |k| ≤ g → plane s k ≤ gauge g s := by
  obtain ⟨h,hh,hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show -g ≤ g by (set_option backward.isDefEq.respectTransparency false in
                                       have q4 := fun (q1 : ¬-g ≤ g) => have q2 : (g : ℝ) < (-g) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination hg + (1 / 2) * q2 : (0 : ℝ) < 0) :)
                                       exact Classical.byContradiction q4)))
    (f := plane s) (by unfold plane; fun_prop)
  have hi : IsGreatest (plane s '' Icc (-g) g) (plane s h) :=
    ⟨⟨h,hh,rfl⟩, by rintro _ ⟨k,hk,rfl⟩; exact hm hk⟩
  unfold gauge
  rw [hi.csSup_eq]
  exact ⟨h,abs_le.mpr hh,rfl,fun _ hk ↦ hm (abs_le.mp hk)⟩

lemma le_gauge (s : ℝ) {g h : ℝ} (hh : |h| ≤ g) :
    plane s h ≤ gauge g s :=
  (gauge_support (g := g) (by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @Cash.Rules.abs_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) h
                               have q6 := fun (q1 : ¬0 ≤ g) => have q3 : (0 : ℝ) ≤ (|h|) := ((And.left q2) :); have q4 : (g : ℝ) < 0 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + hh + q4 : (0 : ℝ) < 0) :)
                               exact Classical.byContradiction q6)) s).choose_spec.2.2 _ hh

lemma gauge_lip {g : ℝ} (hg : 0 ≤ g) (x y : ℝ) :
    |gauge g x - gauge g y| ≤ g * |x-y| := by
  obtain ⟨hx,hx1,hx2,-⟩ := gauge_support hg x
  obtain ⟨hy,hy1,hy2,-⟩ := gauge_support hg y
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := gauge g x - gauge g y
   let q3 := |q2|
   let q4 := |x - y|
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q6 := Cash.Proof.pre |hy| (nat_lit 1) Cash.Proof.eps
   have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q8 := @Cash.Proof.normNeg _ q5 _ _ _ (@Cash.Proof.normAtom ℝ q5 (|hy|)) q7
   have q9 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
   have q10 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 g) q8 q9
   have q11 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q10 hy1
   let q12 := Cash.Proof.pre x (nat_lit 1) Cash.Proof.eps
   have q13 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q14 := Cash.Proof.pre y (nat_lit 1) Cash.Proof.eps
   have q15 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q16 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q13 q15 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q17 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := @Cash.Proof.normNeg _ q5 _ _ _ (@Cash.Proof.normAtom ℝ q5 y) q17
   have q19 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
   have q20 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 x) q18 q19
   let q21 := Cash.Proof.pre q4 (nat_lit 1) Cash.Proof.eps
   have q22 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (Cash.Proof.leaf ⟨1, 0, 0⟩ q14))
   have q23 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (@Cash.Proof.normNeg _ q5 _ _ _ q20 q16) q22
   have q24 := And.left (And.right (@Cash.Rules.abs_rule ℝ q5 (x - y)))
   have q25 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q23 q24
   have q26 := @Cash.Proof.preR _ q5 x _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q6)
   have q27 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q26 rfl
   have q28 := @Cash.Proof.preR _ q5 y _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q6)
   have q29 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q28 rfl
   let q30 := Cash.Proof.pre x (nat_lit 1) q6
   let q31 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q30
   let q32 := Cash.Proof.pre y (nat_lit 1) q6
   let q33 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q32
   have q34 := @Cash.Proof.mulR _ q5 _ _ _ _ _ _ q27 q29 (@Cash.Proof.ajs ℝ q5 q31 q33)
   have q35 := @Cash.Proof.preR _ q5 q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q6)
   have q36 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q35 rfl
   let q37 := Cash.Proof.pre q4 (nat_lit 1) q6
   let q38 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q37
   let q39 := Cash.Proof.node q33 q31
   have q40 := @Cash.Proof.mulR _ q5 _ _ _ _ _ _ q36 q34 (@Cash.Proof.aj ℝ q5 q38 q39)
   have q41 := @Cash.Proof.preL _ q5 g _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q21)
   have q42 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
   have q43 := @Cash.Proof.preL _ q5 g _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q12)
   have q44 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q43 rfl
   have q45 := @Cash.Proof.preL _ q5 g _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q14)
   have q46 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
   let q47 := Cash.Proof.pre g (nat_lit 1) q12
   let q48 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q47
   let q49 := Cash.Proof.pre g (nat_lit 1) q14
   let q50 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q49
   have q51 := @Cash.Proof.mulR _ q5 _ _ _ _ _ _ q44 q46 (@Cash.Proof.aj ℝ q5 q48 q50)
   let q52 := Cash.Proof.pre g (nat_lit 1) q21
   let q53 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q52
   have q54 := @Cash.Proof.ajs ℝ q5 q53 (Cash.Proof.node q48 q50)
   let q55 := Cash.Proof.node q38 q48
   have q56 := @Cash.Proof.right0 _ q5 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q38 q48) (@Cash.Proof.aj ℝ q5 q55 q50)
   let q57 := Cash.Proof.node q33 q53
   have q58 := @Cash.Proof.left0 _ q5 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q33 q53) (@Cash.Proof.aj ℝ q5 q57 q31)
   have q59 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q55 q50) (Cash.Proof.node q57 q31)
   have q60 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q40 (@Cash.Proof.mulR _ q5 _ _ _ _ _ _ q42 q51 q54) (@Cash.Proof.both _ q5 _ _ _ _ _ _ _ q56 q58 q59)
   let q62 := Cash.Proof.pre (gauge g y) (nat_lit 1) Cash.Proof.eps
   have q63 := @Cash.Proof.cLeaf ℝ q5 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q64 := @Cash.Proof.normNeg _ q5 _ _ _ (@Cash.Proof.normAtom ℝ q5 (gauge g y)) q63
   let q65 := Cash.Proof.pre (gauge g x) (nat_lit 1) Cash.Proof.eps
   let q66 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q65
   let q67 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q62
   have q68 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (gauge g x)) q64 (@Cash.Proof.aj ℝ q5 q66 q67)
   let q69 := Cash.Proof.pre q3 (nat_lit 1) Cash.Proof.eps
   have q70 := @Cash.Proof.cLeaf ℝ q5 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := @Cash.Proof.normNeg _ q5 _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q70
   let q72 := Cash.Proof.node q66 q67
   let q73 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q69
   have q74 := @Cash.Proof.normSub _ q5 _ _ _ _ _ q68 q71 (@Cash.Proof.ajs ℝ q5 q72 q73)
   have q76 := fun (q61 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q74 q61
   have q78 := @Cash.Proof.cLeaf ℝ q5 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q79 := @Cash.Proof.cLeaf ℝ q5 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q80 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q78 q79 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   let q81 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q65
   let q82 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q62
   let q83 := Cash.Proof.node q81 q82
   have q84 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normNeg _ q5 _ _ _ q68 q80) q71 (@Cash.Proof.ajs ℝ q5 q83 q73)
   have q86 := fun (q77 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q84 q77
   have q87 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q2))
   let q89 := Cash.Proof.pre hx (nat_lit 1) Cash.Proof.eps
   have q90 := @Cash.Proof.preL _ q5 y _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q89)
   have q91 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q90 rfl
   have q92 := @Cash.Proof.normMul _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 y) (@Cash.Proof.normAtom ℝ q5 hx) q91
   have q93 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q94 := @Cash.Proof.normPowOne _ q5 _ _ (@Cash.Proof.normAtom ℝ q5 (rexp hx))
   have q95 := @Cash.Proof.preB _ q5 (rexp hx) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q96 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 rfl
   have q97 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q98 := @Cash.Proof.invConst _ q5 _ _ _ (@Cash.Proof.normNat ℝ q5 2) q97
   let q99 := Cash.Proof.pre (rexp hx) (nat_lit 2) Cash.Proof.eps
   have q100 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q99) rfl
   have q101 := @Cash.Proof.normMul _ q5 _ _ _ _ _ (@Cash.Proof.powDouble _ q5 _ _ _ _ q94 q96) q98 q100
   have q102 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (rexp hx ^ 2 :) 2) q101
   have q103 := @Cash.Proof.cLeaf ℝ q5 q99 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   let q104 := Cash.Proof.pre y (nat_lit 1) q89
   let q105 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q104
   let q106 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q99
   have q107 := @Cash.Proof.normSub _ q5 _ _ _ _ _ q92 (@Cash.Proof.normNeg _ q5 _ _ _ q102 q103) (@Cash.Proof.ajs ℝ q5 q105 q106)
   have q108 := @Cash.Proof.cLeaf ℝ q5 q99 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q109 := @Cash.Proof.cLeaf ℝ q5 q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q110 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q108 q109 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   let q111 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q104
   have q112 := @Cash.Proof.ajs ℝ q5 q82 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q99) q111)
   have q113 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (gauge g y)) (@Cash.Proof.normNeg _ q5 _ _ _ q107 q110) q112
   have q114 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q113 (le_gauge y hx1)
   have q115 := @Cash.Proof.preR _ q5 hx _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q12)
   have q116 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q115 rfl
   have q117 := @Cash.Proof.normMul _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 x) (@Cash.Proof.normAtom ℝ q5 hx) q116
   let q118 := Cash.Proof.pre hx (nat_lit 1) q12
   let q119 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q118
   have q120 := @Cash.Proof.normSub _ q5 _ _ _ _ _ q117 (@Cash.Proof.normNeg _ q5 _ _ _ q102 q103) (@Cash.Proof.ajs ℝ q5 q119 q106)
   have q121 := @Cash.Proof.normNeg _ q5 _ _ _ (@Cash.Proof.normAtom ℝ q5 (gauge g x)) q78
   have q122 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q106 q119) q81
   have q123 := @Cash.Proof.normSub _ q5 _ _ _ _ _ q120 q121 q122
   have q124 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.eq _ _ _ q123 hx2
   have q125 := @Cash.Proof.right0 ℝ q5 q106 q119 (Cash.Proof.leaf ⟨1, 0, 1⟩ q99) Cash.Proof.z q119 q103 (@Cash.Proof.azl ℝ q5 q119)
   let q126 := Cash.Proof.node q119 q111
   have q127 := @Cash.Proof.left0 ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ q99) q111 (Cash.Proof.node q106 q119) q119 q126 q125 (@Cash.Proof.aj ℝ q5 q119 q111)
   have q128 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q127 (@Cash.Proof.ajs ℝ q5 q82 q81) (@Cash.Proof.aj ℝ q5 q126 q83)
   let q129 := Cash.Proof.pre |hx| (nat_lit 1) Cash.Proof.eps
   have q130 := @Cash.Proof.cLeaf ℝ q5 q129 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q131 := @Cash.Proof.normNeg _ q5 _ _ _ (@Cash.Proof.normAtom ℝ q5 (|hx|)) q130
   have q132 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q129)
   have q133 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 g) q131 q132
   have q134 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q133 hx1
   have q135 := @Cash.Proof.preR _ q5 q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q129)
   have q136 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q135 rfl
   let q137 := Cash.Proof.pre q4 (nat_lit 1) q129
   let q138 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q137
   have q139 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q42 q136 (@Cash.Proof.ajs ℝ q5 q53 q138)
   have q140 := @Cash.Proof.preR _ q5 x _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q129)
   have q141 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q140 rfl
   let q142 := Cash.Proof.pre x (nat_lit 1) q129
   let q143 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q142
   have q144 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q44 q141 (@Cash.Proof.ajs ℝ q5 q48 q143)
   have q145 := @Cash.Proof.preR _ q5 y _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q129)
   have q146 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q145 rfl
   let q147 := Cash.Proof.pre y (nat_lit 1) q129
   let q148 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q147
   have q149 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q46 q146 (@Cash.Proof.aj ℝ q5 q50 q148)
   let q150 := Cash.Proof.node q143 q48
   let q151 := Cash.Proof.node q50 q148
   have q152 := @Cash.Proof.mulR _ q5 _ _ _ _ _ _ q144 q149 (@Cash.Proof.aj ℝ q5 q150 q151)
   let q153 := Cash.Proof.node q138 q53
   have q154 := @Cash.Proof.ajs ℝ q5 q153 (Cash.Proof.node q150 q151)
   have q155 := @Cash.Proof.hmul _ q5 _ _ _ _ _ q134 q25 (@Cash.Proof.mulR _ q5 _ _ _ _ _ _ q139 q152 q154)
   have q156 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q142) rfl
   have q157 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q47) rfl
   let q158 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q142
   have q159 := @Cash.Proof.aj ℝ q5 q158 (Cash.Proof.leaf ⟨0, 1, 1⟩ q47)
   have q160 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q49) rfl
   have q161 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q147) rfl
   let q162 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q147
   have q163 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ q49) q162
   let q164 := Cash.Proof.node q158 (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q47)
   let q165 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q49) q162
   have q166 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ (@Cash.Proof.mulL _ q5 _ _ _ _ _ _ q156 q157 q159) (@Cash.Proof.mulL _ q5 _ _ _ _ _ _ q160 q161 q163) (@Cash.Proof.aj ℝ q5 q164 q165)
   have q167 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q137) (@Eq.refl Bool true)
   have q168 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q52) rfl
   let q169 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q137
   let q170 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q52
   have q171 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q167 q168 (@Cash.Proof.aj ℝ q5 q169 q170)
   let q172 := Cash.Proof.node q169 q170
   have q173 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q164 q165) q172
   have q174 := @Cash.Proof.hmul _ q5 Cash.Proof.Kind.ge _ _ _ _ q155 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.mulL _ q5 _ _ _ _ _ _ q166 q171 q173)
   have q175 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q176 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q175 q17 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q177 := @Cash.Proof.normNeg _ q5 _ _ _ (@Cash.Proof.normNeg _ q5 _ _ _ q20 q16) q176
   have q178 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14))
   have q179 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q177 q178
   have q180 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 (x - y)))
   have q181 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q179 (And.left q180)
   have q182 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
   have q183 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q140 rfl
   let q184 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q47
   let q185 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q142
   have q186 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q182 q183 (@Cash.Proof.ajs ℝ q5 q184 q185)
   have q187 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q45 rfl
   have q188 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q145 rfl
   let q189 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q49
   let q190 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q147
   have q191 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q187 q188 (@Cash.Proof.aj ℝ q5 q189 q190)
   let q192 := Cash.Proof.node q185 q184
   let q193 := Cash.Proof.node q189 q190
   have q194 := @Cash.Proof.mulR _ q5 _ _ _ _ _ _ q186 q191 (@Cash.Proof.aj ℝ q5 q192 q193)
   have q195 := @Cash.Proof.ajs ℝ q5 q153 (Cash.Proof.node q192 q193)
   have q196 := @Cash.Proof.hmul _ q5 _ _ _ _ _ q134 q181 (@Cash.Proof.mulR _ q5 _ _ _ _ _ _ q139 q194 q195)
   have q197 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q142) rfl
   have q198 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q47) rfl
   let q199 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q142
   have q200 := @Cash.Proof.aj ℝ q5 q199 (Cash.Proof.leaf ⟨1, 0, 1⟩ q47)
   have q201 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q49) rfl
   have q202 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q147) rfl
   let q203 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q147
   have q204 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 1⟩ q49) q203
   let q205 := Cash.Proof.node q199 (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q47)
   let q206 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q49) q203
   have q207 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ (@Cash.Proof.mulL _ q5 _ _ _ _ _ _ q197 q198 q200) (@Cash.Proof.mulL _ q5 _ _ _ _ _ _ q201 q202 q204) (@Cash.Proof.aj ℝ q5 q205 q206)
   have q208 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q205 q206) q172
   have q209 := @Cash.Proof.hmul _ q5 Cash.Proof.Kind.ge _ _ _ _ q196 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.mulL _ q5 _ _ _ _ _ _ q207 q171 q208)
   have q210 := @Cash.Proof.cLeaf ℝ q5 q142 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q211 := @Cash.Proof.cLeaf ℝ q5 q47 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q212 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q210 q211 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q213 := @Cash.Proof.cLeaf ℝ q5 q49 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q214 := @Cash.Proof.cLeaf ℝ q5 q147 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q215 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q213 q214 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q216 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q212 q215 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q217 := @Cash.Proof.aLeaf ℝ q5 q137 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
   have q218 := @Cash.Proof.aLeaf ℝ q5 q52 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q219 := @Cash.Proof.both ℝ q5 q169 q170 q169 q170 q138 q53 q153 q217 q218 (@Cash.Proof.aj ℝ q5 q138 q53)
   have q220 := @Cash.Proof.both ℝ q5 (Cash.Proof.node q164 q165) q172 (Cash.Proof.node q205 q206) q172 Cash.Proof.z q153 q153 q216 q219 (@Cash.Proof.azl ℝ q5 q153)
   have q221 := @Cash.Proof.hadd _ q5 Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q174 q209 q220
   let q222 := Cash.Proof.node q81 q153
   have q223 := @Cash.Proof.left0 _ q5 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q81 q153) (@Cash.Proof.aj ℝ q5 q222 q82)
   have q224 := @Cash.Proof.aj ℝ q5 q126 (Cash.Proof.node q222 q82)
   have q225 := @Cash.Proof.hadd _ q5 Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hadd _ q5 _ _ _ _ _ q114 q124 q128) q221 (@Cash.Proof.left1 _ q5 _ _ _ _ _ q223 q224)
   have q226 := And.left (And.right (@Cash.Rules.abs_rule ℝ q5 hx))
   have q227 := @Cash.Proof.cLeaf ℝ q5 q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q228 := @Cash.Proof.normNeg _ q5 _ _ _ (@Cash.Proof.normAtom ℝ q5 hx) q227
   have q229 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q129) (Cash.Proof.leaf ⟨0, 1, 0⟩ q89)
   have q230 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (|hx|)) q228 q229
   have q231 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q230 q226
   have q232 := @Cash.Proof.preR _ q5 q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q89)
   have q233 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q232 rfl
   have q234 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q135 rfl
   let q235 := Cash.Proof.pre q4 (nat_lit 1) q89
   let q236 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q235
   let q237 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q137
   have q238 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q233 q234 (@Cash.Proof.ajs ℝ q5 q236 q237)
   have q239 := @Cash.Proof.preL _ q5 hx _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q12)
   have q240 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q239 rfl
   have q241 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q140 rfl
   let q242 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q118
   have q243 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q240 q241 (@Cash.Proof.ajs ℝ q5 q242 q143)
   have q244 := @Cash.Proof.preR _ q5 y _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q89)
   have q245 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q244 rfl
   have q246 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q145 rfl
   let q247 := Cash.Proof.node q105 q148
   have q248 := @Cash.Proof.mulL ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q89) (Cash.Proof.leaf ⟨1, 0, 0⟩ q129) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14) q105 q148 q247 q245 q246 (@Cash.Proof.aj ℝ q5 q105 q148)
   let q249 := Cash.Proof.node q143 q242
   have q250 := @Cash.Proof.mulR _ q5 _ _ _ _ _ _ q243 q248 (@Cash.Proof.aj ℝ q5 q249 q247)
   have q251 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node q237 q236) (Cash.Proof.node q249 q247)
   have q252 := @Cash.Proof.hmul _ q5 _ _ _ _ _ q231 q181 (@Cash.Proof.mulR _ q5 _ _ _ _ _ _ q238 q250 q251)
   have q253 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q118) rfl
   let q254 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q118
   have q255 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q156 q253 (@Cash.Proof.aj ℝ q5 q158 q254)
   have q256 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q104) rfl
   let q257 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q104
   have q258 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q256 q161 (@Cash.Proof.aj ℝ q5 q257 q162)
   let q259 := Cash.Proof.node q158 q254
   let q260 := Cash.Proof.node q257 q162
   have q261 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q255 q258 (@Cash.Proof.aj ℝ q5 q259 q260)
   have q262 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q137) rfl
   have q263 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q235) rfl
   let q264 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q137
   let q265 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q235
   have q266 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q262 q263 (@Cash.Proof.aj ℝ q5 q264 q265)
   have q267 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q259 q260) (Cash.Proof.node q264 q265)
   have q268 := @Cash.Proof.hmul _ q5 Cash.Proof.Kind.ge _ _ _ _ q252 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.mulL _ q5 _ _ _ _ _ _ q261 q266 q267)
   have q269 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 hx))
   have q270 := @Cash.Proof.cLeaf ℝ q5 q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q271 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q129) (Cash.Proof.leaf ⟨1, 0, 0⟩ q89)
   have q272 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (|hx|)) (@Cash.Proof.normNeg _ q5 _ _ _ q228 q270) q271
   have q273 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q272 (And.left q269)
   have q274 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q232 rfl
   let q275 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q235
   have q276 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q274 q234 (@Cash.Proof.ajs ℝ q5 q275 q237)
   have q277 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q239 rfl
   have q278 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q140 rfl
   let q279 := Cash.Proof.node q185 q242
   have q280 := @Cash.Proof.mulL ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q89) (Cash.Proof.leaf ⟨1, 0, 0⟩ q129) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) q242 q185 q279 q277 q278 (@Cash.Proof.ajs ℝ q5 q242 q185)
   have q281 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q244 rfl
   have q282 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q145 rfl
   let q283 := Cash.Proof.node q105 q190
   have q284 := @Cash.Proof.mulL ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q89) (Cash.Proof.leaf ⟨1, 0, 0⟩ q129) (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) q105 q190 q283 q281 q282 (@Cash.Proof.aj ℝ q5 q105 q190)
   have q285 := @Cash.Proof.mulR _ q5 _ _ _ _ _ _ q280 q284 (@Cash.Proof.aj ℝ q5 q279 q283)
   have q286 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node q237 q275) (Cash.Proof.node q279 q283)
   have q287 := @Cash.Proof.hmul _ q5 _ _ _ _ _ q273 q25 (@Cash.Proof.mulR _ q5 _ _ _ _ _ _ q276 q285 q286)
   let q288 := Cash.Proof.node q199 q254
   have q289 := @Cash.Proof.mulL ℝ q5 q185 q242 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q199 q254 q288 q197 q253 (@Cash.Proof.aj ℝ q5 q199 q254)
   let q290 := Cash.Proof.node q257 q203
   have q291 := @Cash.Proof.mulL ℝ q5 q105 q190 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q257 q203 q290 q256 q202 (@Cash.Proof.aj ℝ q5 q257 q203)
   have q292 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q289 q291 (@Cash.Proof.aj ℝ q5 q288 q290)
   have q293 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q235) rfl
   let q294 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q235
   have q295 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q262 q293 (@Cash.Proof.aj ℝ q5 q264 q294)
   have q296 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q288 q290) (Cash.Proof.node q264 q294)
   have q297 := @Cash.Proof.hmul _ q5 Cash.Proof.Kind.ge _ _ _ _ q287 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.mulL _ q5 _ _ _ _ _ _ q292 q295 q296)
   have q298 := @Cash.Proof.cLeaf ℝ q5 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q299 := @Cash.Proof.normMul _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 g) (@Cash.Proof.normAtom ℝ q5 q4) q42
   let q300 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q69
   let q301 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q52
   have q302 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normNeg _ q5 _ _ _ q299 q298) (@Cash.Proof.aj ℝ q5 q300 q301)
   let q304 := Cash.Proof.node q254 q300
   have q305 := @Cash.Proof.left1 _ q5 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q254 q300) (@Cash.Proof.aj ℝ q5 q199 q304)
   let q306 := Cash.Proof.node q199 q304
   have q307 := @Cash.Proof.left0 _ q5 _ _ _ _ _ q305 (@Cash.Proof.aj ℝ q5 q306 q290)
   let q308 := Cash.Proof.node q294 q301
   have q309 := @Cash.Proof.left1 _ q5 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q294 q301) (@Cash.Proof.aj ℝ q5 q264 q308)
   have q310 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q306 q290) (Cash.Proof.node q264 q308)
   have q311 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q307 q309 q310
   have q313 := @Cash.Proof.aLeaf ℝ q5 q104 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q314 := @Cash.Proof.both ℝ q5 q257 q162 q257 q203 q105 Cash.Proof.z q105 q313 q214 (@Cash.Proof.azr ℝ q5 q105)
   have q315 := @Cash.Proof.aLeaf ℝ q5 q118 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
   let q316 := Cash.Proof.node q242 q300
   have q317 := @Cash.Proof.right0 ℝ q5 q254 q300 q254 q242 q316 q315 (@Cash.Proof.aj ℝ q5 q242 q300)
   have q318 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q210 q317 (@Cash.Proof.azl ℝ q5 q316)
   have q319 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q318 q314 (@Cash.Proof.aj ℝ q5 q316 q105)
   have q320 := @Cash.Proof.aLeaf ℝ q5 q137 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q321 := @Cash.Proof.cLeaf ℝ q5 q235 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q322 := @Cash.Proof.right0 ℝ q5 q294 q301 q265 Cash.Proof.z q301 q321 (@Cash.Proof.azl ℝ q5 q301)
   have q323 := @Cash.Proof.both ℝ q5 q264 q265 q264 q308 q237 q301 (Cash.Proof.node q237 q301) q320 q322 (@Cash.Proof.aj ℝ q5 q237 q301)
   have q324 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q316 q105) (Cash.Proof.node q237 q301)
   have q325 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q319 q323 q324
   have q327 := @Cash.Proof.cLeaf ℝ q5 q118 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q328 := @Cash.Proof.right0 ℝ q5 q242 q300 q119 Cash.Proof.z q300 q327 (@Cash.Proof.azl ℝ q5 q300)
   have q329 := @Cash.Proof.cLeaf ℝ q5 q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q330 := @Cash.Proof.both ℝ q5 q119 q111 q316 q105 q300 Cash.Proof.z q300 q328 q329 (@Cash.Proof.azr ℝ q5 q300)
   have q331 := @Cash.Proof.cLeaf ℝ q5 q137 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q332 := @Cash.Proof.both ℝ q5 q138 q53 q237 q301 Cash.Proof.z Cash.Proof.z Cash.Proof.z q331 q298 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q333 := @Cash.Proof.left1 ℝ q5 q81 q153 (Cash.Proof.node q237 q301) Cash.Proof.z q81 q332 (@Cash.Proof.azr ℝ q5 q81)
   have q334 := @Cash.Proof.left0 _ q5 _ _ _ _ _ q333 (@Cash.Proof.aj ℝ q5 q81 q82)
   have q335 := @Cash.Proof.both ℝ q5 q126 (Cash.Proof.node q222 q82) (Cash.Proof.node q316 q105) (Cash.Proof.node q237 q301) q300 q83 (Cash.Proof.node q300 q83) q330 q334 (@Cash.Proof.aj ℝ q5 q300 q83)
   have q337 := @Cash.Proof.cLeaf ℝ q5 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q338 := @Cash.Proof.both ℝ q5 q73 q72 q300 q83 Cash.Proof.z Cash.Proof.z Cash.Proof.z q337 q80 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q342 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q69) (@Eq.refl Bool true)
   have q343 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q65) rfl
   have q344 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q62) rfl
   let q345 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q65
   let q346 := Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q62
   have q347 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q343 q344 (@Cash.Proof.aj ℝ q5 q345 q346)
   let q348 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q69
   have q349 := @Cash.Proof.aj ℝ q5 q348 (Cash.Proof.node q345 q346)
   have q351 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q26 rfl
   have q352 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q28 rfl
   let q353 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q30
   let q354 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q32
   have q355 := @Cash.Proof.mulR _ q5 _ _ _ _ _ _ q351 q352 (@Cash.Proof.ajs ℝ q5 q353 q354)
   let q356 := Cash.Proof.node q354 q353
   have q357 := @Cash.Proof.mulR _ q5 _ _ _ _ _ _ q36 q355 (@Cash.Proof.aj ℝ q5 q38 q356)
   have q358 := @Cash.Proof.mulR ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)) q184 q189 (Cash.Proof.node q184 q189) q182 q187
     (@Cash.Proof.aj ℝ q5 q184 q189)
   have q359 := @Cash.Proof.ajs ℝ q5 q53 (Cash.Proof.node q184 q189)
   let q360 := Cash.Proof.node q38 q184
   have q361 := @Cash.Proof.right0 _ q5 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q38 q184) (@Cash.Proof.aj ℝ q5 q360 q189)
   let q362 := Cash.Proof.node q354 q53
   have q363 := @Cash.Proof.left0 _ q5 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q354 q53) (@Cash.Proof.aj ℝ q5 q362 q353)
   have q364 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q360 q189) (Cash.Proof.node q362 q353)
   have q365 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q361 q363 q364
   have q366 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q357 (@Cash.Proof.mulR _ q5 _ _ _ _ _ _ q42 q358 q359) q365
   let q367 := Cash.Proof.node q348 q184
   have q368 := @Cash.Proof.right1 _ q5 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q348 q184) (@Cash.Proof.aj ℝ q5 q38 q367)
   let q369 := Cash.Proof.node q38 q367
   have q370 := @Cash.Proof.right0 _ q5 _ _ _ _ _ q368 (@Cash.Proof.aj ℝ q5 q369 q189)
   let q371 := Cash.Proof.node q345 q362
   let q372 := Cash.Proof.node q353 q346
   have q373 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q345 q362) (@Cash.Proof.ajs ℝ q5 q346 q353) (@Cash.Proof.aj ℝ q5 q371 q372)
   have q374 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q369 q189) (Cash.Proof.node q371 q372)
   have q375 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q370 q373 q374
   let q377 := Cash.Proof.pre hy (nat_lit 1) Cash.Proof.eps
   have q378 := @Cash.Proof.preL _ q5 x _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q377)
   have q379 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q378 rfl
   have q380 := @Cash.Proof.normMul _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 x) (@Cash.Proof.normAtom ℝ q5 hy) q379
   have q381 := @Cash.Proof.normPowOne _ q5 _ _ (@Cash.Proof.normAtom ℝ q5 (rexp hy))
   have q382 := @Cash.Proof.preB _ q5 (rexp hy) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q383 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q382 rfl
   let q384 := Cash.Proof.pre (rexp hy) (nat_lit 2) Cash.Proof.eps
   have q385 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q384) rfl
   have q386 := @Cash.Proof.normMul _ q5 _ _ _ _ _ (@Cash.Proof.powDouble _ q5 _ _ _ _ q381 q383) q98 q385
   have q387 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (rexp hy ^ 2 :) 2) q386
   have q388 := @Cash.Proof.cLeaf ℝ q5 q384 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   let q389 := Cash.Proof.pre x (nat_lit 1) q377
   let q390 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q389
   let q391 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q384
   have q392 := @Cash.Proof.normSub _ q5 _ _ _ _ _ q380 (@Cash.Proof.normNeg _ q5 _ _ _ q387 q388) (@Cash.Proof.ajs ℝ q5 q390 q391)
   have q393 := @Cash.Proof.cLeaf ℝ q5 q384 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q394 := @Cash.Proof.cLeaf ℝ q5 q389 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q395 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q393 q394 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q396 := @Cash.Proof.ajs ℝ q5 q66 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q384) (Cash.Proof.leaf ⟨0, 1, 0⟩ q389))
   have q397 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (gauge g x)) (@Cash.Proof.normNeg _ q5 _ _ _ q392 q395) q396
   have q398 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q397 (le_gauge x hy1)
   have q399 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q65) rfl
   have q400 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q384) rfl
   have q401 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q389) rfl
   let q402 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q384
   let q403 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q389
   have q404 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q400 q401 (@Cash.Proof.aj ℝ q5 q402 q403)
   have q405 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q402 q403) (Cash.Proof.leaf ⟨2, 0, 0⟩ q65)
   have q406 := @Cash.Proof.hmul _ q5 _ _ _ _ _ q398 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.mulL _ q5 _ _ _ _ _ _ q404 q399 q405)
   let q407 := Cash.Proof.node q402 q38
   have q408 := @Cash.Proof.left0 _ q5 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q38 q402) (@Cash.Proof.aj ℝ q5 q407 q367)
   let q409 := Cash.Proof.node q407 q367
   let q410 := Cash.Proof.node q403 q189
   have q411 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q408 (@Cash.Proof.ajs ℝ q5 q189 q403) (@Cash.Proof.aj ℝ q5 q409 q410)
   have q412 := @Cash.Proof.cLeaf ℝ q5 q65 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q413 := @Cash.Proof.left0 ℝ q5 q345 q362 (Cash.Proof.leaf ⟨2, 0, 0⟩ q65) Cash.Proof.z q362 q412 (@Cash.Proof.azl ℝ q5 q362)
   have q414 := @Cash.Proof.left0 _ q5 _ _ _ _ _ q413 (@Cash.Proof.aj ℝ q5 q362 q372)
   have q415 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q409 q410) (Cash.Proof.node q362 q372)
   have q416 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q411 q414 q415
   have q418 := @Cash.Proof.cLeaf ℝ q5 q377 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q419 := @Cash.Proof.normNeg _ q5 _ _ _ (@Cash.Proof.normAtom ℝ q5 hy) q418
   have q420 := @Cash.Proof.cLeaf ℝ q5 q377 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q421 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨1, 0, 0⟩ q377)
   have q422 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (|hy|)) (@Cash.Proof.normNeg _ q5 _ _ _ q419 q420) q421
   have q423 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 hy))
   have q424 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q422 (And.left q423)
   have q425 := @Cash.Proof.preL _ q5 q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q6)
   have q426 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q425 rfl
   have q427 := @Cash.Proof.preL _ q5 q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q377)
   have q428 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q427 rfl
   let q429 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q37
   let q430 := Cash.Proof.pre q4 (nat_lit 1) q377
   let q431 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q430
   have q432 := @Cash.Proof.mulR _ q5 _ _ _ _ _ _ q426 q428 (@Cash.Proof.aj ℝ q5 q429 q431)
   have q433 := @Cash.Proof.preL _ q5 x _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q6)
   have q434 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q433 rfl
   have q435 := @Cash.Proof.preL _ q5 y _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q6)
   have q436 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q435 rfl
   have q437 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q434 q436 (@Cash.Proof.ajs ℝ q5 q31 q33)
   have q438 := @Cash.Proof.preL _ q5 y _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q377)
   have q439 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q438 rfl
   let q440 := Cash.Proof.pre y (nat_lit 1) q377
   let q441 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q440
   have q442 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q379 q439 (@Cash.Proof.ajs ℝ q5 q390 q441)
   let q443 := Cash.Proof.node q441 q390
   have q444 := @Cash.Proof.mulR _ q5 _ _ _ _ _ _ q437 q442 (@Cash.Proof.ajs ℝ q5 q39 q443)
   let q445 := Cash.Proof.node q441 q429
   have q446 := @Cash.Proof.right0 _ q5 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q429 q441) (@Cash.Proof.aj ℝ q5 q445 q390)
   let q447 := Cash.Proof.node q31 q431
   have q448 := @Cash.Proof.right1 _ q5 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q431 q31) (@Cash.Proof.aj ℝ q5 q33 q447)
   let q449 := Cash.Proof.node q445 q390
   have q450 := @Cash.Proof.aj ℝ q5 q449 (Cash.Proof.node q33 q447)
   have q451 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q446 q448 q450
   have q452 := @Cash.Proof.hmul _ q5 _ _ _ _ _ q181 q424 (@Cash.Proof.mulL _ q5 _ _ _ _ _ _ q432 q444 q451)
   have q453 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q69) rfl
   have q454 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q52) rfl
   let q455 := Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q69
   let q456 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q52
   have q457 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q453 q454 (@Cash.Proof.aj ℝ q5 q455 q456)
   let q459 := Cash.Proof.node q445 q455
   have q460 := @Cash.Proof.left0 _ q5 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q445 q455) (@Cash.Proof.aj ℝ q5 q459 q390)
   let q461 := Cash.Proof.node q33 q456
   have q462 := @Cash.Proof.left0 _ q5 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q33 q456) (@Cash.Proof.aj ℝ q5 q461 q447)
   have q463 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q459 q390) (Cash.Proof.node q461 q447)
   have q464 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q460 q462 q463
   have q466 := And.left (And.right (@Cash.Rules.abs_rule ℝ q5 hy))
   have q467 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ q377)
   have q468 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (|hy|)) q419 q467
   have q469 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q468 q466
   have q470 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q427 rfl
   let q471 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q430
   have q472 := @Cash.Proof.mulR _ q5 _ _ _ _ _ _ q426 q470 (@Cash.Proof.aj ℝ q5 q429 q471)
   have q473 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q433 rfl
   have q474 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q435 rfl
   have q475 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q473 q474 (@Cash.Proof.ajs ℝ q5 q353 q354)
   have q476 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q378 rfl
   have q477 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q438 rfl
   have q478 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q476 q477 (@Cash.Proof.ajs ℝ q5 q390 q441)
   have q479 := @Cash.Proof.mulR ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ q377) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)) q356 q443 (Cash.Proof.node q443 q356) q475 q478
     (@Cash.Proof.ajs ℝ q5 q356 q443)
   let q480 := Cash.Proof.node q353 q471
   have q481 := @Cash.Proof.right1 _ q5 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q471 q353) (@Cash.Proof.aj ℝ q5 q354 q480)
   have q482 := @Cash.Proof.aj ℝ q5 q449 (Cash.Proof.node q354 q480)
   have q483 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q446 q481 q482
   have q484 := @Cash.Proof.hmul _ q5 _ _ _ _ _ q25 q469 (@Cash.Proof.mulL _ q5 _ _ _ _ _ _ q472 q479 q483)
   have q485 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q438 rfl
   have q486 := @Cash.Proof.normMul _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 y) (@Cash.Proof.normAtom ℝ q5 hy) q485
   let q487 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q440
   have q488 := @Cash.Proof.normSub _ q5 _ _ _ _ _ q486 (@Cash.Proof.normNeg _ q5 _ _ _ q387 q388) (@Cash.Proof.ajs ℝ q5 q487 q391)
   have q489 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q391 q487) q67
   have q490 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ q5 _ _ _ _ _ q488 q64 q489) hy2
   have q491 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q62) rfl
   have q492 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q384) rfl
   have q493 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q440) rfl
   let q494 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q384
   have q495 := @Cash.Proof.aj ℝ q5 q494 (Cash.Proof.leaf ⟨2, 0, 0⟩ q440)
   let q496 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q62
   have q497 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q494 (Cash.Proof.leaf ⟨2, 0, 0⟩ q440)) q496
   have q498 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ (@Cash.Proof.mulL _ q5 _ _ _ _ _ _ q492 q493 q495) q491 q497
   have q499 := @Cash.Proof.aLeaf ℝ q5 q440 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   let q500 := Cash.Proof.node q494 q487
   have q501 := @Cash.Proof.right1 ℝ q5 q494 (Cash.Proof.leaf ⟨2, 0, 0⟩ q440) q441 q487 q500 q499 (@Cash.Proof.aj ℝ q5 q494 q487)
   have q502 := @Cash.Proof.left0 _ q5 _ _ _ _ _ q501 (@Cash.Proof.aj ℝ q5 q500 q429)
   let q503 := Cash.Proof.node q500 q429
   have q504 := @Cash.Proof.left0 _ q5 _ _ _ _ _ q502 (@Cash.Proof.aj ℝ q5 q503 q390)
   let q505 := Cash.Proof.node q471 q496
   have q506 := @Cash.Proof.left1 _ q5 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q471 q496) (@Cash.Proof.aj ℝ q5 q353 q505)
   let q507 := Cash.Proof.node q353 q505
   have q508 := @Cash.Proof.left1 _ q5 _ _ _ _ _ q506 (@Cash.Proof.aj ℝ q5 q354 q507)
   have q509 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q503 q390) (Cash.Proof.node q354 q507)
   have q510 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q504 q508 q509
   have q511 := @Cash.Proof.hadd _ q5 Cash.Proof.Kind.ge _ _ _ _ q484 (@Cash.Proof.heqMul _ q5 _ _ _ q490 q498) q510
   have q512 := @Cash.Proof.cLeaf ℝ q5 q440 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q513 := @Cash.Proof.right1 _ q5 _ _ _ _ _ q512 (@Cash.Proof.azr ℝ q5 q494)
   have q514 := @Cash.Proof.aLeaf ℝ q5 q37 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q515 := Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q37
   have q516 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q513 q514 (@Cash.Proof.aj ℝ q5 q494 q515)
   let q517 := Cash.Proof.node q494 q515
   have q518 := @Cash.Proof.left0 _ q5 _ _ _ _ _ q516 (@Cash.Proof.aj ℝ q5 q517 q455)
   have q519 := @Cash.Proof.aLeaf ℝ q5 q389 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q520 := Cash.Proof.node q517 q455
   have q521 := @Cash.Proof.aj ℝ q5 q520 (Cash.Proof.leaf ⟨2, 0, 0⟩ q389)
   have q522 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q518 q519 q521
   have q523 := @Cash.Proof.cLeaf ℝ q5 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q524 := @Cash.Proof.left0 ℝ q5 q33 q456 q354 Cash.Proof.z q456 q523 (@Cash.Proof.azl ℝ q5 q456)
   have q525 := @Cash.Proof.cLeaf ℝ q5 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q526 := @Cash.Proof.cLeaf ℝ q5 q430 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q527 := @Cash.Proof.right0 ℝ q5 q471 q496 q431 Cash.Proof.z q496 q526 (@Cash.Proof.azl ℝ q5 q496)
   have q528 := @Cash.Proof.both ℝ q5 q31 q431 q353 q505 Cash.Proof.z q496 q496 q525 q527 (@Cash.Proof.azl ℝ q5 q496)
   have q529 := @Cash.Proof.both ℝ q5 q461 q447 q354 q507 q456 q496 (Cash.Proof.node q456 q496) q524 q528 (@Cash.Proof.aj ℝ q5 q456 q496)
   have q530 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q520 (Cash.Proof.leaf ⟨2, 0, 0⟩ q389)) (Cash.Proof.node q456 q496)
   have q531 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q522 q529 q530
   have q533 := @Cash.Proof.cLeaf ℝ q5 q384 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q534 := @Cash.Proof.aLeaf ℝ q5 q37 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   have q535 := @Cash.Proof.both ℝ q5 q402 q38 q494 q515 Cash.Proof.z q429 q429 q533 q534 (@Cash.Proof.azl ℝ q5 q429)
   have q536 := @Cash.Proof.cLeaf ℝ q5 q69 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q537 := @Cash.Proof.left0 ℝ q5 q348 q184 q455 Cash.Proof.z q184 q536 (@Cash.Proof.azl ℝ q5 q184)
   let q538 := Cash.Proof.node q429 q184
   have q539 := @Cash.Proof.both ℝ q5 q407 q367 q517 q455 q429 q184 q538 q535 q537 (@Cash.Proof.aj ℝ q5 q429 q184)
   have q540 := @Cash.Proof.cLeaf ℝ q5 q389 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q541 := @Cash.Proof.left0 ℝ q5 q403 q189 (Cash.Proof.leaf ⟨2, 0, 0⟩ q389) Cash.Proof.z q189 q540 (@Cash.Proof.azl ℝ q5 q189)
   have q542 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q539 q541 (@Cash.Proof.aj ℝ q5 q538 q189)
   have q543 := @Cash.Proof.cLeaf ℝ q5 q62 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q544 := @Cash.Proof.left1 ℝ q5 q353 q346 q496 Cash.Proof.z q353 q543 (@Cash.Proof.azr ℝ q5 q353)
   have q545 := @Cash.Proof.aLeaf ℝ q5 q52 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   let q546 := Cash.Proof.node q354 q301
   have q547 := @Cash.Proof.left1 ℝ q5 q354 q53 q456 q301 q546 q545 (@Cash.Proof.aj ℝ q5 q354 q301)
   have q548 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q547 q544 (@Cash.Proof.aj ℝ q5 q546 q353)
   have q549 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q538 q189) (Cash.Proof.node q546 q353)
   have q550 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q542 q548 q549
   have q552 := @Cash.Proof.cLeaf ℝ q5 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q553 := @Cash.Proof.cLeaf ℝ q5 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q554 := @Cash.Proof.both ℝ q5 q38 q48 q429 q184 Cash.Proof.z Cash.Proof.z Cash.Proof.z q552 q553 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q555 := @Cash.Proof.cLeaf ℝ q5 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q556 := @Cash.Proof.both ℝ q5 q55 q50 q538 q189 Cash.Proof.z Cash.Proof.z Cash.Proof.z q554 q555 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q557 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q523 q298 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q558 := @Cash.Proof.both ℝ q5 q57 q31 q546 q353 Cash.Proof.z Cash.Proof.z Cash.Proof.z q557 q525 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q559 := @Cash.Proof.both ℝ q5 (Cash.Proof.node q55 q50) (Cash.Proof.node q57 q31) (Cash.Proof.node q538 q189) (Cash.Proof.node q546 q353) Cash.Proof.z Cash.Proof.z Cash.Proof.z q556 q558 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q561 := fun (q1 : ¬q3 ≤ g * q4) => have q303 := (@Cash.Proof.certify _ q5 Cash.Proof.Kind.gt _ _ _ q302 (Cash.Proof.negLE _ _ _ q1) :); have q312 := (@Cash.Proof.hadd _ q5 Cash.Proof.Kind.ge _ _ _ _ q297 q303 q311 :);
     have q326 := (@Cash.Proof.hadd _ q5 Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q268 q312 q325 :); have q336 := (@Cash.Proof.hadd _ q5 Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q225 q326 q335 :); have q340 := (fun
     (q88 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q73 q72)) => have q339 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q88 q336 q338 :); (Cash.Proof.hfalse q339 :) :); have q341 := (Or.resolve_left (Or.imp q76 q86
     (And.right q87)) q340 :); have q350 := (@Cash.Proof.heqMul _ q5 _ _ _ q341 (@Cash.Proof.mulL _ q5 _ _ _ _ _ _ q342 q347 q349) :); have q376 := (@Cash.Proof.hadd _ q5 _ Cash.Proof.Kind.ge _ _ _ q350
     (@Cash.Proof.hmul _ q5 _ _ _ _ _ q11 q181 q366) q375 :); have q417 := (@Cash.Proof.hadd _ q5 Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q376 q406 q416 :); have q458 := (@Cash.Proof.hmul _ q5 _ _ _ _ _ q303 (@Cash.Proof.hpos ℝ q5
     (⟨2, 0, 0⟩) rfl) q457 :); have q465 := (@Cash.Proof.hadd _ q5 Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q452 q458 q464 :); have q532 := (@Cash.Proof.hadd _ q5 Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q465 q511 q531 :);
     have q551 := (@Cash.Proof.hadd _ q5 Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q417 q532 q550 :); have q560 := (@Cash.Proof.hadd _ q5 Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
     (@Cash.Proof.hmul _ q5 _ _ _ _ _ q11 q25 q60) q551 q559 :); (@Cash.Proof.hfalse _ q5 q560 :)
   exact Classical.byContradiction q561)

lemma gauge_lipschitz {g : ℝ} (hg : 0 ≤ g) : LipschitzWith ⟨g,hg⟩ (gauge g) :=
  LipschitzWith.of_dist_le_mul (gauge_lip hg)

lemma gauge_le_free {g x : ℝ} (hg : 0 ≤ g) (hx : 0 < x) :
    gauge g x ≤ free x := by
  obtain ⟨h,-,e,-⟩ := gauge_support hg x
  have han := add_one_le_exp (2*h - log x)
  rw [exp_sub, exp_log hx, two_mul, exp_add] at han
  (set_option backward.isDefEq.respectTransparency false in
   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q4 := Cash.Proof.pre x 1 Cash.Proof.eps
   have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q5
   let q7 := Cash.Proof.leaf ⟨0, 1, 0⟩ q4
   have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q6 (@Cash.Proof.azl ℝ q3 q7)
   have q10 := fun (q2 : x = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q8 q2
   let q12 := Cash.Proof.pre x⁻¹ 1 Cash.Proof.eps
   have q13 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q12)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
   have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x) (@Cash.Proof.normAtom ℝ q3 (x⁻¹)) q14
   let q16 := Cash.Proof.pre x 1 q12
   have q17 := @Cash.Proof.cLeaf ℝ q3 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q15 q17) (@Cash.Proof.aj ℝ _ _ _)
   have q20 := fun (q11 : x * x⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q18 q11
   have q21 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 x))
   have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q24 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
   have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q23 q24
   have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 hx
   have q27 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q29 := fun (q22 : Cash.Proof.Holds Cash.Proof.Kind.eq q7) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q22 q26 q27)
   have q30 := Or.resolve_left (Or.imp q10 q20 (And.right (And.right q21))) q29
   let q31 := Cash.Proof.pre h 1 Cash.Proof.eps
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q31) rfl
   have q33 := Cash.Proof.preR h _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q12)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL x _ _ _ 1 q33) rfl
   have q35 := Cash.Proof.mulL _ _ _ _ _ _ q32 q34 (@Cash.Proof.ajs ℝ _ _ _)
   have q36 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q37 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 (rexp h))
   have q38 := Cash.Proof.preB (rexp h) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q41 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q40
   let q42 := Cash.Proof.pre (rexp h) 2 Cash.Proof.eps
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q42) rfl
   have q44 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q37 q39) q41 q43
   have q45 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (rexp h ^ 2 :) 2) q44
   have q46 := @Cash.Proof.cLeaf ℝ q3 q42 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q47 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q31)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
   have q49 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x) (@Cash.Proof.normAtom ℝ q3 h) q48
   let q50 := Cash.Proof.pre x 1 q31
   have q51 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q50) (Cash.Proof.leaf ⟨0, 1, 1⟩ q42)
   have q52 := Cash.Proof.normSub _ _ _ _ _ q49 (Cash.Proof.normNeg _ _ _ q45 q46) q51
   let q53 := Cash.Proof.pre (gauge g x) 1 Cash.Proof.eps
   have q54 := @Cash.Proof.cLeaf ℝ q3 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (gauge g x)) q54
   have q56 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q42) (Cash.Proof.leaf ⟨1, 0, 0⟩ q50)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q53)
   have q57 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q52 q55 q56) e
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q53) rfl
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q42) rfl
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q50) rfl
   have q61 := Cash.Proof.mulL _ _ _ _ _ _ q59 q60 (@Cash.Proof.aj ℝ _ _ _)
   have q62 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q53) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q42) (Cash.Proof.leaf ⟨0, 1, 0⟩ q50))
   have q63 := Cash.Proof.heqMul _ _ _ q57 (Cash.Proof.mulL _ _ _ _ _ _ q58 q61 q62)
   have q64 := Cash.Proof.preL (rexp h) _ _ _ 2 (@Cash.Proof.epsL ℝ q3 q12)
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q64 rfl
   have q66 := Cash.Proof.preL h _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q12)
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL x _ _ _ 1 q66) rfl
   let q68 := Cash.Proof.pre (rexp h) 2 q12
   let q69 := Cash.Proof.leaf ⟨1, 0, 1⟩ q68
   let q70 := Cash.Proof.pre x 1 (Cash.Proof.pre h 1 q12)
   let q71 := Cash.Proof.leaf ⟨0, 1, 0⟩ q70
   have q72 := Cash.Proof.mulL _ _ _ _ _ _ q65 q67 (@Cash.Proof.aj ℝ q3 q69 q71)
   have q73 := Cash.Proof.preL (gauge g x) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q12)
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
   let q75 := Cash.Proof.pre (gauge g x) 1 q12
   have q76 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q75) (Cash.Proof.node q69 q71)
   have q77 := Cash.Proof.heqMul _ _ _ q63 (Cash.Proof.mulL _ _ _ _ _ _ q74 q72 q76)
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q75) (@Eq.refl Bool true)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q68) rfl
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q70) (@Eq.refl Bool true)
   let q81 := Cash.Proof.leaf ⟨0, 1, 1⟩ q68
   let q82 := Cash.Proof.leaf ⟨1, 0, 0⟩ q70
   have q83 := Cash.Proof.mulL _ _ _ _ _ _ q79 q80 (@Cash.Proof.aj ℝ q3 q81 q82)
   let q84 := Cash.Proof.leaf ⟨0, 1, 0⟩ q75
   have q85 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q81 q82) q84
   have q86 := Cash.Proof.heqMul _ _ _ q77 (Cash.Proof.mulL _ _ _ _ _ _ q83 q78 q85)
   have q87 := @Cash.Proof.aLeaf ℝ q3 q31 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q88 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 h) (@Cash.Proof.normAtom ℝ q3 h) q87
   let q89 := Cash.Proof.pre (log x) 1 Cash.Proof.eps
   have q90 := @Cash.Proof.cLeaf ℝ q3 q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q91 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (log x)) q90
   let q92 := Cash.Proof.leaf ⟨0, 1, 0⟩ q89
   have q93 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ q31) q92
   have q94 := @Cash.Proof.ajs ℝ q3 q92 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q95 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q92) (Cash.Proof.leaf ⟨2, 0, 0⟩ q31)
   have q96 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q88 q91 q93) (@Cash.Proof.normOne ℝ q3) (Cash.Proof.left0 _ _ _ _ _ q94 q95)
   have q97 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q98 := @Cash.Proof.cLeaf ℝ q3 q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q99 := Cash.Proof.both _ _ _ _ _ _ _ q97 q98 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q100 := @Cash.Proof.cLeaf ℝ q3 q31 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q101 := Cash.Proof.both _ _ _ _ _ _ _ q99 q100 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q102 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp h)) (@Cash.Proof.normAtom ℝ q3 (rexp h)) q39
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
   have q104 := Cash.Proof.normMul _ _ _ _ _ q102 (@Cash.Proof.normAtom ℝ q3 (x⁻¹)) q103
   have q105 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (rexp h * rexp h) x) q104
   let q106 := Cash.Proof.leaf ⟨1, 0, 0⟩ q68
   have q107 := @Cash.Proof.ajs ℝ q3 q106 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   let q108 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q106
   let q109 := Cash.Proof.leaf ⟨1, 0, 0⟩ q89
   have q110 := Cash.Proof.right0 _ _ _ _ _ q107 (@Cash.Proof.aj ℝ q3 q108 q109)
   have q111 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q108 q109) (Cash.Proof.leaf ⟨0, 2, 0⟩ q31)
   have q112 := Cash.Proof.normSub _ _ _ _ _ q105 (Cash.Proof.normNeg _ _ _ q96 q101) (Cash.Proof.right0 _ _ _ _ _ q110 q111)
   have q113 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q112 han
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q31) rfl
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q89) rfl
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q68) rfl
   have q118 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q69
   let q119 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q69
   have q120 := @Cash.Proof.aj ℝ q3 q119 (Cash.Proof.leaf ⟨1, 0, 1⟩ q89)
   have q121 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q116 q117 q118) q115 q120
   let q122 := Cash.Proof.leaf ⟨0, 1, 0⟩ q31
   have q123 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q119 (Cash.Proof.leaf ⟨1, 0, 1⟩ q89)) q122
   have q124 := Cash.Proof.hmul _ _ _ _ _ q113 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q121 q114 q123)
   have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q89) rfl
   have q126 := Cash.Proof.preR (log x) _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q12)
   have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL x _ _ _ 1 q126) rfl
   let q128 := Cash.Proof.pre x 1 (Cash.Proof.pre (log x) 1 q12)
   have q129 := @Cash.Proof.aj ℝ q3 q109 (Cash.Proof.leaf ⟨0, 1, 0⟩ q128)
   have q130 := Cash.Proof.heqMul _ _ _ q30 (Cash.Proof.mulL _ _ _ _ _ _ q125 q127 q129)
   have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q89) rfl
   have q132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q128) (@Eq.refl Bool true)
   let q133 := Cash.Proof.leaf ⟨1, 0, 1⟩ q128
   have q134 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 1⟩ q89) q133
   have q135 := Cash.Proof.heqMul _ _ _ q130 (Cash.Proof.mulL _ _ _ _ _ _ q131 q132 q134)
   have q136 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q124 q135 (@Cash.Proof.both ℝ _ _ q122 _ q133 q119 _ _ (@Cash.Proof.left1 ℝ _ q119 _ _ _ q119 (@Cash.Proof.cLeaf ℝ _ q89 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q119))
     (@Cash.Proof.aj ℝ _ q122 q133) (@Cash.Proof.aj ℝ _ q119 _))
   have q137 := @Cash.Proof.cLeaf ℝ q3 q68 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q138 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps)
   have q139 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q82
   let q140 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q82
   have q141 := @Cash.Proof.left0 ℝ _ q81 q82 q119 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q140 (Cash.Proof.right1 _ _ _ _ _ q137 q138) q139
   have q142 := Cash.Proof.left0 _ _ _ _ _ q141 (@Cash.Proof.aj ℝ q3 q140 q84)
   have q143 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q140 q84) (Cash.Proof.node q122 q133)
   have q144 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q86 q136 (Cash.Proof.right0 _ _ _ _ _ q142 q143)
   have q145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q146 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q16) rfl
   have q147 := Cash.Proof.mulL _ _ _ _ _ _ q145 q146 (@Cash.Proof.aj ℝ _ _ _)
   have q148 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q89)
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q148 rfl
   have q150 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x) (@Cash.Proof.normAtom ℝ q3 (log x)) q149
   let q151 := Cash.Proof.pre x 1 q89
   have q152 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q151) q7
   have q153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q151) rfl
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
   have q155 := Cash.Proof.mulL _ _ _ _ _ _ q153 q154 (@Cash.Proof.aj ℝ _ _ _)
   have q156 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q150 q6 q152) q41 q155
   have q157 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (x * log x - x) 2) q156
   have q158 := @Cash.Proof.cLeaf ℝ q3 q151 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q159 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q160 := Cash.Proof.both _ _ _ _ _ _ _ q158 q159 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q161 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (gauge g x)) (Cash.Proof.normNeg _ _ _ q157 q160) (@Cash.Proof.aj ℝ _ _ _)
   have q164 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q165 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
   have q166 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (x⁻¹)) q164 q165
   have q168 := fun (q163 : 0 < x⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q166 q163
   have q171 := fun (q169 : x ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 q169
   have q174 := fun (q172 : Cash.Proof.Holds Cash.Proof.Kind.ge q7) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q172 q26 q27)
   have q175 := Or.resolve_right (Or.imp q168 q171 (And.left q21)) q174
   have q176 := Cash.Proof.preL (log x) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q12)
   have q177 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (Cash.Proof.preL x _ _ _ 1 q176) rfl
   have q178 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q13 rfl
   have q179 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨0, 1, 1⟩ q128) (Cash.Proof.leaf ⟨1, 0, 1⟩ q16)
   have q180 := Cash.Proof.mulL _ _ _ _ _ _ q74 (Cash.Proof.mulL _ _ _ _ _ _ q177 q178 q179) (@Cash.Proof.aj ℝ _ _ _)
   have q182 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q183 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q82 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) Cash.Proof.z q82 q182 (@Cash.Proof.azl ℝ q3 q82)
   have q184 := @Cash.Proof.cLeaf ℝ q3 q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q185 := @Cash.Proof.both ℝ _ q140 q84 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q75) q82 Cash.Proof.z q82 q183 q184 (@Cash.Proof.azr ℝ q3 q82)
   have q186 := @Cash.Proof.cLeaf ℝ q3 q128 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q187 := @Cash.Proof.left1 ℝ _ q122 q133 (Cash.Proof.leaf ⟨0, 1, 1⟩ q128) Cash.Proof.z q122 q186 (@Cash.Proof.azr ℝ q3 q122)
   have q188 := Cash.Proof.both _ _ _ _ _ _ _ q185 q187 (@Cash.Proof.aj ℝ q3 q82 q122)
   have q190 := @Cash.Proof.cLeaf ℝ q3 q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q191 := @Cash.Proof.cLeaf ℝ q3 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q192 := Cash.Proof.both _ _ _ _ _ _ _ q190 q191 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q194 := fun (q1 : ¬gauge g x ≤ free x) => have q162 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q161 (Cash.Proof.negLE _ _ _ q1) :); have q181 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q30 q147)
     (Cash.Proof.hmul _ _ _ _ _ q162 q175 q180) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q16 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.aj ℝ _ _ _)) :); have q189 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q144 q181 q188 :); have q193 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q30 q35) q189 q192 :);
     (Cash.Proof.hfalse q193 :)
   exact Classical.byContradiction q194)

lemma free_le_gauge {g x : ℝ} (hg : 0 ≤ g) (hx : 0 < x) :
    free x ≤ gauge g x + exp (-g) * (1 + x^2) / 2 := by
  let v := (x + exp (-g)) / (1 + x * exp (-g))
  have hv : 0 < v := by (set_option backward.isDefEq.respectTransparency false in
                         let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                         let q3 := 1 + x * rexp (-g)
                         have q4 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps)
                         have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (rexp (-g)) _ _ _ 1 q4) (@Eq.refl Bool true)
                         have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ x _ _ _ 1 q4) rfl
                         have q7 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp (-g)) 1 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1
                           (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps)))
                         have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ x _ _ _ _ (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ _ _)
                           (Cash.Proof.mulL _ _ _ _ _ _ q5 q6 q7)
                         have q9 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (x + rexp (-g)) q3) q8
                         have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (rexp (-g)) 1 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q12 := Cash.Proof.both _ _ _ _ _ _ _ q10 q11 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q9 q12) (@Cash.Proof.azl ℝ _ _)
                         have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q16 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                         have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q15 q16
                         have q18 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 hx
                         have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q15 (@Cash.Proof.azr ℝ _ _)) (exp_pos (-g))
                         have q20 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                         have q23 := fun (q21 : 0 < q3⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2)
                           (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q21
                         have q25 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps)
                         have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL x _ _ _ 1 q25) rfl
                         have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x) (@Cash.Proof.normAtom ℝ q2 (rexp (-g))) q26
                         have q28 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q27 (@Cash.Proof.aj ℝ _ _ _)
                         have q29 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q30 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q31 := Cash.Proof.both _ _ _ _ _ _ _ q29 q30 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q28 q31) (@Cash.Proof.azl ℝ _ _)
                         have q34 := fun (q24 : q3 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 q24
                         have q35 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q3))
                         have q37 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hmul ℝ _ _ _ _ _ _ q18 q19 q26) (@Cash.Proof.aj ℝ _ _ _)
                         have q38 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q39 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q40 := Cash.Proof.both _ _ _ _ _ _ _ q38 q39 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q42 := fun (q36 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 (Cash.Proof.pre (rexp
                           (-g)) 1 Cash.Proof.eps))))) => have q41 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q36 q37 q40 :); (Cash.Proof.hfalse q41 :)
                         have q43 := Or.resolve_right (Or.imp q23 q34 (And.left q35)) q42
                         have q44 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q19 q18 q20) q43 (Cash.Proof.mulL _ _ _ _ _ _ q5 q6 q7)
                         have q46 := fun (q1 : ¬0 < v) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (Cash.Proof.negLT _ _ _ q1) :); have q45 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q14 q44
                           (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q45 :)
                         exact Classical.byContradiction q46)
  have el : exp (-g) ≤ v := by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := rexp (-g)
                                let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                let q5 := Cash.Proof.pre x 1 Cash.Proof.eps
                                let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q4 (@Cash.Proof.azr ℝ q3 q6)
                                have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 hx
                                let q9 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                have q10 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q9)
                                have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) q4 (@Cash.Proof.azr ℝ _ _)) (exp_pos (-g))
                                have q13 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ instIsOrderedAddMonoid
                                have q14 := Iff.mpr (@exp_le_one_iff (-g)) (Iff.mpr (@neg_nonpos _ _ _ q13 g) hg)
                                have q15 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q15
                                let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                have q18 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q17
                                have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q16 q18
                                have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 q14
                                let q21 := Cash.Proof.pre x 1 q9
                                have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q21) rfl
                                have q23 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL x _ _ _ 1 q23) rfl
                                have q25 := Cash.Proof.mulR _ _ _ _ _ _ q22 q24 (@Cash.Proof.aj ℝ _ _ _)
                                have q26 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q8 q12 q11) q20 q25
                                let q27 := 1 + x * q2
                                let q28 := q27⁻¹
                                let q29 := Cash.Proof.pre q28 1 Cash.Proof.eps
                                have q30 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q29)
                                have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 (@Eq.refl Bool true)
                                have q32 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q29)
                                have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                                let q34 := Cash.Proof.pre q2 1 q29
                                let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
                                let q36 := Cash.Proof.pre x 1 q29
                                let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
                                have q38 := Cash.Proof.mulL _ _ _ _ _ _ q31 q33 (@Cash.Proof.aj ℝ q3 q35 q37)
                                have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ x q2 q6 _ _ (@Cash.Proof.normAtom ℝ q3 x) (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.ajs ℝ _ q6 _)) (@Cash.Proof.normAtom ℝ _ _) q38
                                have q40 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (x + q2) q27) q39
                                have q41 := @Cash.Proof.cLeaf ℝ q3 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q42 := @Cash.Proof.cLeaf ℝ q3 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                let q43 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
                                let q44 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
                                have q45 := @Cash.Proof.both ℝ _ q35 q37 q43 q44 Cash.Proof.z Cash.Proof.z Cash.Proof.z q41 q42 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (Cash.Proof.normNeg _ _ _ q40 q45) (@Cash.Proof.right0 ℝ _ q43 q44 _ _ _ (@Cash.Proof.ajs ℝ _ _ q43) (@Cash.Proof.aj ℝ _ _ q44))
                                have q48 := Cash.Proof.preB q28 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                let q49 := Cash.Proof.pre q28 2 Cash.Proof.eps
                                have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preB ℝ _ q2 q29 q29 q49 1 1 q48) (@Eq.refl Bool true)
                                have q51 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 q29)
                                have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
                                let q53 := Cash.Proof.pre q2 2 q49
                                let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
                                let q55 := Cash.Proof.pre q2 2 q29
                                let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
                                have q57 := Cash.Proof.mulL _ _ _ _ _ _ q50 q52 (@Cash.Proof.ajs ℝ q3 q54 q56)
                                have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preR ℝ _ x q34 q29 _ 1 (@Cash.Proof.preL ℝ _ q2 q29 q29 q49 1 q48)) rfl
                                have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR x _ _ _ 1 q30) rfl
                                let q60 := Cash.Proof.pre x 1 (Cash.Proof.pre q2 1 q49)
                                let q61 := Cash.Proof.leaf ⟨0, 1, 0⟩ q60
                                let q62 := Cash.Proof.pre x 1 q34
                                let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
                                have q64 := Cash.Proof.mulL _ _ _ _ _ _ q58 q59 (@Cash.Proof.ajs ℝ q3 q61 q63)
                                have q65 := Cash.Proof.mulR _ _ _ _ _ _ q57 q64 (@Cash.Proof.aj ℝ _ _ _)
                                have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ x q29 q34 _ 1 (@Cash.Proof.preR ℝ _ q2 q29 q29 q49 1 q48)) rfl
                                have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB x _ _ _ 1 1 q48) rfl
                                let q68 := Cash.Proof.pre x 2 q49
                                let q69 := Cash.Proof.leaf ⟨0, 1, 0⟩ q68
                                have q70 := Cash.Proof.mulR _ _ _ _ _ _ q66 q67 (@Cash.Proof.ajs ℝ q3 q61 q69)
                                let q71 := Cash.Proof.node q56 q54
                                have q72 := @Cash.Proof.aLeaf ℝ q3 q60 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                let q73 := Cash.Proof.leaf ⟨0, 2, 0⟩ q60
                                have q74 := Cash.Proof.left1 _ _ _ _ _ q72 (@Cash.Proof.aj ℝ q3 q63 q73)
                                have q75 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q71 q69) (Cash.Proof.node q63 q73)
                                have q76 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q71 q69) q74 q75
                                have q77 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ q40 q4 (@Cash.Proof.azr ℝ _ _)) hv
                                have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 q34) (@Eq.refl Bool true)
                                have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q9) rfl
                                let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                have q82 := Cash.Proof.mulR _ _ _ _ _ _ q79 q80 (@Cash.Proof.aj ℝ q3 q43 q81)
                                have q83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q51 rfl
                                have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q23 rfl
                                let q85 := Cash.Proof.pre q2 2 Cash.Proof.eps
                                let q86 := Cash.Proof.leaf ⟨0, 1, 0⟩ q85
                                have q87 := Cash.Proof.mulR _ _ _ _ _ _ q83 q84 (@Cash.Proof.aj ℝ q3 q56 q86)
                                let q88 := Cash.Proof.node q43 q81
                                let q89 := Cash.Proof.node q56 q86
                                have q90 := Cash.Proof.mulL _ _ _ _ _ _ q82 q87 (@Cash.Proof.ajs ℝ q3 q88 q89)
                                have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 q36) (@Eq.refl Bool true)
                                have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR x _ _ _ 1 q30) rfl
                                have q93 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q17 q44 q44 q63 (Cash.Proof.node q63 q44) q91 q92 (@Cash.Proof.ajs ℝ q3 q44 q63)
                                have q94 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q89 q88) (Cash.Proof.node q63 q44)
                                have q96 := @Cash.Proof.aLeaf ℝ q3 q55 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q97 := Cash.Proof.leaf ⟨2, 0, 0⟩ q55
                                let q98 := Cash.Proof.node q54 q86
                                have q99 := Cash.Proof.both _ _ _ _ _ _ _ q96 (@Cash.Proof.aj ℝ q3 q54 q86) (@Cash.Proof.aj ℝ q3 q97 q98)
                                let q100 := Cash.Proof.node q69 q81
                                have q101 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q69 q81) (@Cash.Proof.aj ℝ q3 q43 q100)
                                let q102 := Cash.Proof.node q97 q98
                                let q103 := Cash.Proof.node q43 q100
                                have q104 := Cash.Proof.both _ _ _ _ _ _ _ q99 q101 (@Cash.Proof.aj ℝ q3 q102 q103)
                                have q105 := @Cash.Proof.aLeaf ℝ q3 q62 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q106 := Cash.Proof.leaf ⟨2, 0, 0⟩ q62
                                have q107 := Cash.Proof.left0 _ _ _ _ _ q105 (@Cash.Proof.aj ℝ q3 q106 q73)
                                let q108 := Cash.Proof.node q106 q73
                                have q109 := Cash.Proof.right0 _ _ _ _ _ q107 (@Cash.Proof.aj ℝ q3 q108 q44)
                                have q110 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q102 q103) (Cash.Proof.node q108 q44)
                                have q112 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preB ℝ _ q2 q29 q29 q49 1 1 q48) rfl
                                have q113 := @Cash.Proof.preB ℝ _ q2 q29 Cash.Proof.eps q29 1 1 (@Cash.Proof.epsR ℝ q3 q29)
                                have q114 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q113 (@Eq.refl Bool true)
                                let q115 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
                                let q116 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
                                have q117 := Cash.Proof.mulR _ _ _ _ _ _ q112 q114 (@Cash.Proof.ajs ℝ q3 q115 q116)
                                have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q51 rfl
                                have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                                let q120 := Cash.Proof.leaf ⟨1, 0, 0⟩ q85
                                have q121 := Cash.Proof.mulR _ _ _ _ _ _ q118 q119 (@Cash.Proof.aj ℝ q3 q116 q120)
                                have q122 := @Cash.Proof.aLeaf ℝ q3 q55 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                let q123 := Cash.Proof.leaf ⟨0, 2, 0⟩ q55
                                let q124 := Cash.Proof.node q115 q120
                                have q125 := Cash.Proof.both _ _ _ _ _ _ _ q122 (@Cash.Proof.aj ℝ q3 q115 q120) (@Cash.Proof.aj ℝ q3 q123 q124)
                                have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ x q34 q29 _ 1 (@Cash.Proof.preL ℝ _ q2 q29 q29 q49 1 q48)) rfl
                                have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR x _ _ _ 1 q30) rfl
                                let q128 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
                                let q129 := Cash.Proof.leaf ⟨0, 1, 0⟩ q62
                                have q130 := Cash.Proof.mulL _ _ _ _ _ _ q126 q127 (@Cash.Proof.ajs ℝ q3 q128 q129)
                                have q131 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q117 q121 q125) q130 (@Cash.Proof.aj ℝ _ _ _)
                                have q132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ x q29 q34 _ 1 (@Cash.Proof.preR ℝ _ q2 q29 q29 q49 1 q48)) rfl
                                have q133 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q29)
                                have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL x _ _ _ 1 q133) rfl
                                have q135 := @Cash.Proof.mulR ℝ _ q43 q81 q44 q128 q129 (Cash.Proof.node q129 q128) q132 q134 (@Cash.Proof.ajs ℝ q3 q128 q129)
                                have q136 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB x _ _ _ 1 1 q48) rfl
                                let q137 := Cash.Proof.leaf ⟨1, 0, 0⟩ q68
                                have q138 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.node q129 q128) q137
                                let q139 := Cash.Proof.node q123 q124
                                have q140 := @Cash.Proof.aLeaf ℝ q3 q62 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                have q141 := @Cash.Proof.aLeaf ℝ q3 q60 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q142 := Cash.Proof.leaf ⟨0, 2, 0⟩ q62
                                let q143 := Cash.Proof.leaf ⟨2, 0, 0⟩ q60
                                have q144 := Cash.Proof.both _ _ _ _ _ _ _ q140 q141 (@Cash.Proof.aj ℝ q3 q142 q143)
                                have q145 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q139 q137) (Cash.Proof.node q142 q143)
                                have q146 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q139 q137) q144 q145
                                have q147 := Cash.Proof.mulL _ _ _ _ _ _ q131 (Cash.Proof.mulR _ _ _ _ _ _ q135 q136 q138) q146
                                have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL x _ _ _ 1 q23) rfl
                                have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL x _ _ _ 1 q51) rfl
                                let q150 := Cash.Proof.pre x 1 q55
                                let q151 := Cash.Proof.leaf ⟨0, 1, 0⟩ q150
                                let q152 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 q85)
                                have q153 := Cash.Proof.mulR _ _ _ _ _ _ q149 q148 (@Cash.Proof.ajs ℝ q3 q151 q152)
                                have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB x _ _ _ 1 1 q30) rfl
                                let q155 := Cash.Proof.pre x 2 q34
                                let q156 := Cash.Proof.leaf ⟨0, 1, 0⟩ q155
                                have q157 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.node q152 q151) q156
                                have q159 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                                have q160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q10 rfl
                                have q161 := Cash.Proof.mulR _ _ _ _ _ _ q159 q160 (@Cash.Proof.ajs ℝ _ q6 _)
                                have q163 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (@Cash.Proof.normMul ℝ _ x q2 q6 q81 _ (@Cash.Proof.normAtom ℝ q3 x) (@Cash.Proof.normAtom ℝ q3 q2) q11) (@Cash.Proof.aj ℝ _ _ _)
                                have q164 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q165 := @Cash.Proof.cLeaf ℝ q3 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q166 := Cash.Proof.both _ _ _ _ _ _ _ q164 q165 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                let q167 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
                                let q168 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q167
                                have q169 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q163 q166) (@Cash.Proof.azl ℝ q3 q168)
                                have q171 := fun (q162 : q27 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q169 q162
                                have q173 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q29) rfl
                                have q174 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL x _ _ _ 1 q30) rfl
                                have q175 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) q63
                                have q176 := Cash.Proof.normMul _ _ _ _ _ q163 (@Cash.Proof.normAtom ℝ q3 q28) (Cash.Proof.mulL _ _ _ _ _ _ q173 q174 q175)
                                have q177 := @Cash.Proof.cLeaf ℝ q3 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q178 := @Cash.Proof.cLeaf ℝ q3 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q179 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) q63 (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) q129 Cash.Proof.z Cash.Proof.z Cash.Proof.z q177 q178 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q180 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q176 q179) (@Cash.Proof.right0 ℝ _ _ q129 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q129))
                                have q182 := fun (q172 : q27 * q28 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q180 q172
                                have q183 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 q27))
                                have q185 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q186 := @Cash.Proof.right1 ℝ _ q43 q81 q17 Cash.Proof.z q43 q185 (@Cash.Proof.azr ℝ q3 q43)
                                have q187 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q43
                                have q188 := @Cash.Proof.left1 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q17 q88 q43 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q43) q186 q187
                                have q189 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q43) q44
                                have q195 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q133 rfl
                                have q196 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) q81 q81 q43 q88 q80 q195 (@Cash.Proof.ajs ℝ q3 q81 q43)
                                have q197 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q5) rfl
                                have q198 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q29)
                                have q199 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q198 rfl
                                have q200 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) q6 q6 q44 (Cash.Proof.node q44 q6) q197 q199 (@Cash.Proof.ajs ℝ q3 q6 q44)
                                have q201 := Cash.Proof.mulR _ _ _ _ _ _ q196 q200 (@Cash.Proof.aj ℝ q3 q88 (Cash.Proof.node q44 q6))
                                have q202 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL x _ _ _ 1 q113) rfl
                                have q203 := @Cash.Proof.preB ℝ _ x q34 Cash.Proof.eps q34 1 1 (@Cash.Proof.epsR ℝ q3 q34)
                                have q204 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q203 (@Eq.refl Bool true)
                                have q205 := @Cash.Proof.mulR ℝ _ q81 q6 q129 q151 q156 (Cash.Proof.node q156 q151) q202 q204 (@Cash.Proof.ajs ℝ q3 q151 q156)
                                have q206 := Cash.Proof.mulL _ _ _ _ _ _ q201 q205 (@Cash.Proof.both ℝ _ q88 _ q156 q151 _ _ _ (@Cash.Proof.ajs ℝ _ q88 q156) (@Cash.Proof.left1 ℝ _ q44 q6 q151 _ _ (@Cash.Proof.aj ℝ _ q6 q151)
                                  (@Cash.Proof.aj ℝ _ q44 _)) (@Cash.Proof.aj ℝ _ _ _))
                                have q207 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q155) (@Eq.refl Bool true)
                                have q208 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q34) rfl
                                have q209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q9) rfl
                                let q210 := Cash.Proof.node q35 q17
                                have q211 := @Cash.Proof.mulL ℝ _ q43 q81 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q35 q17 q210 q208 q209 (@Cash.Proof.aj ℝ q3 q35 q17)
                                let q212 := Cash.Proof.leaf ⟨1, 0, 0⟩ q155
                                have q213 := Cash.Proof.mulL _ _ _ _ _ _ q207 q211 (@Cash.Proof.aj ℝ q3 q212 q210)
                                have q214 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q36) (@Eq.refl Bool true)
                                have q215 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                                have q216 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q150) (@Eq.refl Bool true)
                                let q217 := Cash.Proof.leaf ⟨1, 0, 0⟩ q150
                                have q218 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) q217
                                have q219 := @Cash.Proof.aj ℝ q3 q37 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) q217)
                                have q220 := Cash.Proof.mulL _ _ _ _ _ _ q214 (Cash.Proof.mulL _ _ _ _ _ _ q215 q216 q218) q219
                                have q221 := Cash.Proof.mulL _ _ _ _ _ _ q213 q220 (@Cash.Proof.aj ℝ _ _ _)
                                have q223 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q224 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) q217 q6 Cash.Proof.z q217 q223 (@Cash.Proof.azl ℝ q3 q217)
                                let q225 := Cash.Proof.node q37 q217
                                have q226 := @Cash.Proof.right1 ℝ _ q37 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) q217) q6 q217 q225 q224 (@Cash.Proof.aj ℝ q3 q37 q217)
                                have q227 := Cash.Proof.left1 _ _ _ _ _ q226 (@Cash.Proof.aj ℝ q3 q167 q225)
                                have q228 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q212 q210) (Cash.Proof.node q167 q225)
                                have q230 := @Cash.Proof.cLeaf ℝ q3 q155 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q231 := @Cash.Proof.right0 ℝ _ q212 q210 q156 Cash.Proof.z q210 q230 (@Cash.Proof.azl ℝ q3 q210)
                                have q232 := @Cash.Proof.cLeaf ℝ q3 q150 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q233 := Cash.Proof.node q37 q152
                                have q234 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q152 q37) q232 (@Cash.Proof.azr ℝ q3 q233)
                                have q235 := Cash.Proof.right1 _ _ _ _ _ q234 (@Cash.Proof.aj ℝ q3 q167 q233)
                                have q236 := @Cash.Proof.aj ℝ q3 q210 (Cash.Proof.node q167 q233)
                                let q238 := Cash.Proof.node q137 q17
                                have q239 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q137 q17) (@Cash.Proof.aj ℝ q3 q35 q238)
                                let q240 := Cash.Proof.node q35 q238
                                have q241 := Cash.Proof.left1 _ _ _ _ _ q239 (@Cash.Proof.aj ℝ q3 q139 q240)
                                let q242 := Cash.Proof.node q143 q167
                                have q243 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q143 q167) (@Cash.Proof.aj ℝ q3 q142 q242)
                                let q244 := Cash.Proof.node q142 q242
                                have q245 := Cash.Proof.right0 _ _ _ _ _ q243 (@Cash.Proof.aj ℝ q3 q244 q233)
                                have q246 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q139 q240) (Cash.Proof.node q244 q233)
                                have q248 := @Cash.Proof.cLeaf ℝ q3 q55 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                have q249 := @Cash.Proof.cLeaf ℝ q3 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q250 := @Cash.Proof.cLeaf ℝ q3 q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q251 := @Cash.Proof.both ℝ _ q54 q86 q115 q120 Cash.Proof.z Cash.Proof.z Cash.Proof.z q249 q250 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q252 := @Cash.Proof.both ℝ _ q97 q98 q123 q124 Cash.Proof.z Cash.Proof.z Cash.Proof.z q248 q251 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q253 := @Cash.Proof.cLeaf ℝ q3 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q254 := @Cash.Proof.cLeaf ℝ q3 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q255 := @Cash.Proof.both ℝ _ q69 q81 q137 q17 Cash.Proof.z Cash.Proof.z Cash.Proof.z q254 q15 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q256 := @Cash.Proof.both ℝ _ q43 q100 q35 q238 Cash.Proof.z Cash.Proof.z Cash.Proof.z q253 q255 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q257 := @Cash.Proof.both ℝ _ q102 q103 q139 q240 Cash.Proof.z Cash.Proof.z Cash.Proof.z q252 q256 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q258 := @Cash.Proof.cLeaf ℝ q3 q62 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                have q259 := @Cash.Proof.cLeaf ℝ q3 q60 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q260 := @Cash.Proof.right0 ℝ _ q143 q167 q73 Cash.Proof.z q167 q259 (@Cash.Proof.azl ℝ q3 q167)
                                have q261 := @Cash.Proof.both ℝ _ q106 q73 q142 q242 Cash.Proof.z q167 q167 q258 q260 (@Cash.Proof.azl ℝ q3 q167)
                                have q262 := @Cash.Proof.cLeaf ℝ q3 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q263 := @Cash.Proof.right0 ℝ _ q37 q152 q44 Cash.Proof.z q152 q262 (@Cash.Proof.azl ℝ q3 q152)
                                have q264 := @Cash.Proof.both ℝ _ q108 q44 q244 q233 q167 q152 (Cash.Proof.node q167 q152) q261 q263 (@Cash.Proof.aj ℝ q3 q167 q152)
                                have q265 := Cash.Proof.both _ _ _ _ _ _ _ q257 q264 (@Cash.Proof.azl ℝ _ _)
                                have q268 := fun (q1 : ¬q2 ≤ v) => have q47 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q46 (Cash.Proof.negLE _ _ _ q1) :); have q78 := (Cash.Proof.hmul _ _ _ _ _ q47 q77
                                  (Cash.Proof.mulL _ _ _ _ _ _ q65 q70 q76) :); have q95 := (Cash.Proof.hmul _ _ _ _ _ q20 q47 (Cash.Proof.mulR _ _ _ _ _ _ q90 q93 q94) :);
                                  have q111 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q78 q95 (Cash.Proof.both _ _ _ _ _ _ _ q104 q109 q110) :); have q158 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _
                                  (Cash.Proof.hmul _ _ _ _ _ q8 q12 q11) q47 (Cash.Proof.mulR _ _ _ _ _ _ q153 q154 q157) :); have q190 := (Cash.Proof.hadd _ _ _ _ _ q20 q47 (Cash.Proof.right0 _ _ _ _ _ q188 q189) :);
                                  have q191 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q190 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q8 q12 q11) q77 (@Cash.Proof.right1 ℝ _ q35 q37 _ _ _
                                  (@Cash.Proof.aj ℝ _ _ q37) (@Cash.Proof.aj ℝ _ q35 _))) (@Cash.Proof.both ℝ _ _ q44 q35 _ _ _ _ (@Cash.Proof.left1 ℝ _ _ q43 q35 _ _ (@Cash.Proof.cLeaf ℝ _ q34 _ _ (@Eq.refl Bool true))
                                  (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.right1 ℝ _ _ q37 q44 _ _ (@Cash.Proof.cLeaf ℝ _ q36 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q193 := (fun
                                  (q184 : Cash.Proof.Holds Cash.Proof.Kind.eq q168) => have q192 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q184 q191 (@Cash.Proof.both ℝ _ _ q167 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                                  (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q21 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q192 :) :); have q194 := (Or.resolve_left (Or.imp q171 q182 (And.right
                                  (And.right q183))) q193 :); have q222 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q194 q206) q221 :); have q229 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
                                  (Cash.Proof.hmul _ _ _ _ _ q8 q20 q161) q222 (Cash.Proof.right1 _ _ _ _ _ q227 q228) :); have q237 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q158 q229
                                  (Cash.Proof.both _ _ _ _ _ _ _ q231 q235 q236) :); have q247 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q47 q47 q147) q237
                                  (Cash.Proof.both _ _ _ _ _ _ _ q241 q245 q246) :); have q266 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q111 q247 q265 :);
                                  have q267 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q26 q266 (@Cash.Proof.both ℝ _ _ _ q167 q152 _ _ _ q165 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                  (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q267 :)
                                exact Classical.byContradiction q268)
  have eh : v ≤ exp g := by (set_option backward.isDefEq.respectTransparency false in
                             let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                             have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             let q4 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)
                             have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q3 (@Cash.Proof.azr ℝ q2 q4)
                             have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 hx
                             let q7 := rexp (-g)
                             let q8 := Cash.Proof.pre q7 1 Cash.Proof.eps
                             have q9 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q8)
                             have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
                             have q11 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q7 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q7) q3 (@Cash.Proof.azr ℝ _ _)) (exp_pos (-g))
                             have q12 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.hmul _ _ _ _ _ q6 q11 q10) (@Cash.Proof.aj ℝ _ _ _)
                             let q13 := 1 + x * q7
                             let q14 := q13⁻¹
                             let q15 := Cash.Proof.pre q14 1 Cash.Proof.eps
                             have q16 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q15)
                             have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 (@Eq.refl Bool true)
                             have q18 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q15)
                             have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                             let q20 := Cash.Proof.pre q7 1 q15
                             let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                             let q22 := Cash.Proof.pre x 1 q15
                             let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                             have q24 := Cash.Proof.mulL _ _ _ _ _ _ q17 q19 (@Cash.Proof.ajs ℝ q2 q21 q23)
                             have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ x q7 q4 _ _ (@Cash.Proof.normAtom ℝ q2 x) (@Cash.Proof.normAtom ℝ _ q7) (@Cash.Proof.ajs ℝ _ q4 _)) (@Cash.Proof.normAtom ℝ _ _) q24
                             have q26 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (x + q7) q13) q25
                             let q27 := Cash.Proof.pre (rexp g) 1 Cash.Proof.eps
                             have q28 := @Cash.Proof.cLeaf ℝ q2 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp g)) q28
                             have q30 := Cash.Proof.normSub _ _ _ _ _ q26 q29 (@Cash.Proof.left1 ℝ _ q23 q21 _ _ _ (@Cash.Proof.aj ℝ _ q21 _) (@Cash.Proof.aj ℝ _ q23 _))
                             have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q22) (@Eq.refl Bool true)
                             have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q20) (@Eq.refl Bool true)
                             have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 q27) rfl
                             have q35 := @Cash.Proof.aj ℝ q2 q21 (Cash.Proof.leaf ⟨0, 1, 0⟩ q27)
                             have q36 := @Cash.Proof.mulR ℝ _ q21 (Cash.Proof.leaf ⟨0, 1, 0⟩ q27) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q21 (Cash.Proof.leaf ⟨0, 1, 0⟩ q27) (Cash.Proof.node q21 (Cash.Proof.leaf
                               ⟨0, 1, 0⟩ q27)) q33 q34 q35
                             have q37 := @Cash.Proof.aj ℝ q2 q23 (Cash.Proof.node q21 (Cash.Proof.leaf ⟨0, 1, 0⟩ q27))
                             have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ x q8 q20 _ 1 (@Cash.Proof.preB ℝ _ q7 _ q15 q15 1 1 (@Cash.Proof.epsL ℝ q2 q15))) rfl
                             let q39 := Cash.Proof.pre x 1 q8
                             have q40 := Cash.Proof.preR (rexp g) _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q39)
                             have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q40 rfl
                             let q42 := Cash.Proof.pre x 1 (Cash.Proof.pre q7 2 q15)
                             let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
                             let q44 := Cash.Proof.pre (rexp g) 1 q39
                             let q45 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
                             have q46 := Cash.Proof.mulR _ _ _ _ _ _ q38 q41 (@Cash.Proof.ajs ℝ q2 q43 q45)
                             have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB x _ _ _ 1 1 q16) rfl
                             let q48 := Cash.Proof.pre x 2 q20
                             have q49 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q48) (Cash.Proof.node q45 q43)
                             have q50 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q32 q36 q37) (Cash.Proof.mulR _ _ _ _ _ _ q47 q46 q49) (@Cash.Proof.both ℝ _ q23 _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q45 q43 q23 _ _
                               (@Cash.Proof.ajs ℝ _ q23 q43) (@Cash.Proof.aj ℝ _ q45 _)) (@Cash.Proof.left1 ℝ _ q21 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q21 _)) (@Cash.Proof.aj ℝ _ _ _))
                             let q52 := Cash.Proof.pre g 1 Cash.Proof.eps
                             have q53 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q52)
                             have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 g) q3 q53
                             have q55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q54 hg
                             have q56 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q52)
                             have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                             have q58 := Cash.Proof.preL (rexp g) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q8)
                             have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
                             have q60 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp g)) (@Cash.Proof.normAtom ℝ q2 q7) q59
                             have q61 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (rexp g) 1 q8) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q60 q61) (@Cash.Proof.aj ℝ _ _ _)
                             have q63 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q62 (exp_pair g)
                             have q64 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps)
                             have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
                             have q66 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q8)
                             have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (rexp g) _ _ _ 1 q66) rfl
                             have q68 := Cash.Proof.mulL _ _ _ _ _ _ q65 q67 (@Cash.Proof.aj ℝ q2 q4 q45)
                             have q69 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps)
                             have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q69 rfl
                             have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q44) (@Eq.refl Bool true)
                             let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                             have q73 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) q72
                             have q74 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q63 q68) (Cash.Proof.mulL _ _ _ _ _ _ q70 q71 q73)
                             have q75 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q76 := @Cash.Proof.cLeaf ℝ q2 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q77 := Cash.Proof.both _ _ _ _ _ _ _ q75 q76 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q78 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ q2 g) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ _ _)) q77
                             let q79 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                             have q80 := @Cash.Proof.aj ℝ q2 q79 (Cash.Proof.leaf ⟨0, 1, 0⟩ q52)
                             have q81 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q79 (Cash.Proof.leaf ⟨0, 1, 0⟩ q52))
                             have q82 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp g)) q78 (Cash.Proof.right1 _ _ _ _ _ q80 q81)
                             have q83 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q82 (add_one_le_exp g)
                             have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 q8) rfl
                             have q85 := Cash.Proof.preR q7 _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q52)
                             have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q85 rfl
                             have q87 := Cash.Proof.mulL _ _ _ _ _ _ q59 q86 (@Cash.Proof.ajs ℝ _ _ _)
                             have q88 := Cash.Proof.mulL _ _ _ _ _ _ q84 q87 (@Cash.Proof.aj ℝ _ _ _)
                             have q89 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q83 q11 q88) q63 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q61
                               (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                             have q90 := Cash.Proof.hadd _ _ _ _ _ q55 q83 (@Cash.Proof.right1 ℝ _ _ _ _ q79 _ (@Cash.Proof.right1 ℝ _ q79 _ _ _ q79 q76 (@Cash.Proof.azr ℝ _ q79)) (@Cash.Proof.aj ℝ _ _ q79))
                             have q92 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normMul ℝ _ x q7 q4 _ _ (@Cash.Proof.normAtom ℝ q2 x) (@Cash.Proof.normAtom ℝ q2 q7) q10) (@Cash.Proof.aj ℝ _ _ _)
                             have q93 := @Cash.Proof.cLeaf ℝ q2 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q94 := Cash.Proof.both _ _ _ _ _ _ _ q75 q93 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             let q95 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
                             have q96 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q92 q94) (@Cash.Proof.azl ℝ q2 q95)
                             have q98 := fun (q91 : q13 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q96 q91
                             have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q15) rfl
                             have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL x _ _ _ 1 q16) rfl
                             let q102 := Cash.Proof.pre x 1 q20
                             have q103 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨1, 0, 0⟩ q102)
                             have q104 := Cash.Proof.normMul _ _ _ _ _ q92 (@Cash.Proof.normAtom ℝ q2 q14) (Cash.Proof.mulL _ _ _ _ _ _ q100 q101 q103)
                             have q105 := @Cash.Proof.cLeaf ℝ q2 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q106 := @Cash.Proof.cLeaf ℝ q2 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q107 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q102) (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨0, 1, 0⟩ q102) (Cash.Proof.leaf
                               ⟨0, 1, 0⟩ q15) Cash.Proof.z Cash.Proof.z Cash.Proof.z q105 q106 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q108 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q104 q107) (@Cash.Proof.aj ℝ _ _ _)
                             have q110 := fun (q99 : q13 * q14 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q108 q99
                             have q111 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q13))
                             have q114 := fun (q112 : Cash.Proof.Holds Cash.Proof.Kind.eq q95) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q95 _ _ q112 q12 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                               (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q39 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)))
                             have q115 := Or.resolve_left (Or.imp q98 q110 (And.right (And.right q111))) q114
                             have q116 := @Cash.Proof.preB ℝ _ q7 q15 Cash.Proof.eps q15 1 1 (@Cash.Proof.epsR ℝ q2 q15)
                             have q117 := @Cash.Proof.preL ℝ _ x q20 q8 (Cash.Proof.pre q7 2 q15) 1 q116
                             have q118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q117 (@Eq.refl Bool true)
                             have q119 := @Cash.Proof.preB ℝ _ x q20 Cash.Proof.eps q20 1 1 (@Cash.Proof.epsR ℝ q2 q20)
                             have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q119 (@Eq.refl Bool true)
                             let q121 := Cash.Proof.leaf ⟨0, 1, 0⟩ q42
                             let q122 := Cash.Proof.leaf ⟨0, 1, 0⟩ q48
                             have q123 := Cash.Proof.mulR _ _ _ _ _ _ q118 q120 (@Cash.Proof.aj ℝ q2 q121 q122)
                             have q124 := Cash.Proof.preR q7 _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q15)
                             have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q124 (@Eq.refl Bool true)
                             have q126 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q15)
                             have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q126 rfl
                             let q128 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
                             let q129 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
                             have q130 := Cash.Proof.mulR _ _ _ _ _ _ q125 q127 (@Cash.Proof.ajs ℝ q2 q128 q129)
                             let q131 := Cash.Proof.node q121 q129
                             let q132 := Cash.Proof.node q128 q122
                             have q133 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q121 q129) (@Cash.Proof.ajs ℝ q2 q122 q128) (@Cash.Proof.aj ℝ q2 q131 q132)
                             have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q8) rfl
                             have q135 := Cash.Proof.mulR _ _ _ _ _ _ q134 q65 (@Cash.Proof.aj ℝ _ _ q4)
                             let q136 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                             have q137 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q136 q4) (Cash.Proof.node q131 q132)
                             have q138 := Cash.Proof.mulL _ _ _ _ _ _ q135 (Cash.Proof.mulL _ _ _ _ _ _ q123 q130 q133) q137
                             have q139 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q136
                             let q140 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q136
                             have q141 := Cash.Proof.right0 _ _ _ _ _ q139 (@Cash.Proof.aj ℝ q2 q140 q4)
                             let q142 := Cash.Proof.node q79 q122
                             have q143 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q79 q122) (@Cash.Proof.aj ℝ q2 q128 q142)
                             let q144 := Cash.Proof.node q128 q142
                             have q145 := Cash.Proof.right1 _ _ _ _ _ q143 (@Cash.Proof.aj ℝ q2 q131 q144)
                             have q146 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q140 q4) (Cash.Proof.node q131 q144)
                             have q147 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q90 (Cash.Proof.heqMul _ _ _ q115 q138) (Cash.Proof.both _ _ _ _ _ _ _ q141 q145 q146)
                             have q148 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q149 := Cash.Proof.both _ _ _ _ _ _ _ q75 q148 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q150 := Cash.Proof.right0 _ _ _ _ _ q149 (@Cash.Proof.azl ℝ q2 q4)
                             let q151 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q7 1 q52)
                             let q152 := Cash.Proof.node q128 q151
                             have q153 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q151 q128) (@Cash.Proof.aj ℝ q2 q152 q142)
                             let q154 := Cash.Proof.node q152 q142
                             have q155 := Cash.Proof.right1 _ _ _ _ _ q153 (@Cash.Proof.aj ℝ q2 q131 q154)
                             have q156 := @Cash.Proof.aj ℝ q2 q4 (Cash.Proof.node q131 q154)
                             have q157 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q89 q147 (Cash.Proof.both _ _ _ _ _ _ _ q150 q155 q156)
                             have q158 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q74 q157 (@Cash.Proof.both ℝ _ _ q72 q4 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.right0 ℝ _ q131 q154 q72 _ _
                               (@Cash.Proof.aj ℝ _ q72 q131) (@Cash.Proof.aj ℝ _ _ q154)) (@Cash.Proof.azl ℝ _ _))
                             have q159 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre q7 1 q52) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q160 := @Cash.Proof.right1 ℝ _ q128 q151 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 1 q52)) Cash.Proof.z q128 q159 (@Cash.Proof.azr ℝ q2 q128)
                             have q161 := Cash.Proof.right0 _ _ _ _ _ q160 (@Cash.Proof.aj ℝ q2 q128 q142)
                             have q162 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q72 q131) q144
                             have q163 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q11 q55 q57) q158 (Cash.Proof.right1 _ _ _ _ _ q161 q162)
                             have q164 := @Cash.Proof.cLeaf ℝ q2 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q165 := @Cash.Proof.cLeaf ℝ q2 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q166 := @Cash.Proof.cLeaf ℝ q2 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q167 := @Cash.Proof.both ℝ _ q43 q23 q121 q129 Cash.Proof.z Cash.Proof.z Cash.Proof.z q165 q166 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q168 := @Cash.Proof.both ℝ _ q45 (Cash.Proof.node q43 q23) q72 q131 Cash.Proof.z Cash.Proof.z Cash.Proof.z q164 q167 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q169 := @Cash.Proof.cLeaf ℝ q2 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q170 := @Cash.Proof.cLeaf ℝ q2 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q171 := @Cash.Proof.cLeaf ℝ q2 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q172 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q27) (Cash.Proof.leaf ⟨1, 0, 0⟩ q48) q79 q122 Cash.Proof.z Cash.Proof.z Cash.Proof.z q170 q171 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q173 := Cash.Proof.both _ _ _ _ _ _ _ q169 q172 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q174 := Cash.Proof.both _ _ _ _ _ _ _ q168 q173 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q176 := fun (q1 : ¬v ≤ rexp g) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 (Cash.Proof.negLE _ _ _ q1) :); have q51 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q12 q31 q50 :);
                               have q175 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q51 q163 q174 :); (Cash.Proof.hfalse q175 :)
                             exact Classical.byContradiction q176)
  have e : |log v / 2| ≤ g := by
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := log v / 2
     let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q6 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q7 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q6
     let q8 := Cash.Proof.pre (log v) 1 Cash.Proof.eps
     have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
     have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (log v)) q7 q9
     have q11 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (log v) 2) q10
     have q12 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre |q3| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (|q3|)) q12
     let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |q3| 1 Cash.Proof.eps)
     have q15 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ q8) q14
     have q17 := fun (q4 : |q3| = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q11 q13 q15) q4
     have q19 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q20 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 1⟩ q8) q14
     have q21 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q11 q19) q13 q20
     have q23 := fun (q18 : |q3| = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q21 q18
     have q24 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q3))
     have q26 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 g) q26
     have q28 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q29 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps))
     have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (log v)) (Cash.Proof.normNeg _ _ _ q27 q28) q29
     have q31 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q30 (Iff.mpr (@le_log_iff_exp_le (-g) _ hv) el)
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
     have q33 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre |q3| 1 Cash.Proof.eps)
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) q33 (@Eq.refl Bool true)
     have q35 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre |q3| 1 Cash.Proof.eps))
     have q38 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre g 1 Cash.Proof.eps)
     have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) q38 rfl
     have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q33 rfl
     have q41 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre |q3| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps))
     have q44 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log v)) q44
     have q46 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
     have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 g) q45 q46
     have q48 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q47 (Iff.mpr (@log_le_iff_le_exp _ g hv) eh)
     have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
     have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q38 rfl
     have q51 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 3, 0⟩ q8) (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps))
     have q52 := Cash.Proof.hmul _ _ _ _ _ q48 (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q49 q50 q51)
     have q53 := @Cash.Proof.aLeaf ℝ q5 q8 (⟨2, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) rfl
     have q54 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q55 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps))
     have q57 := Cash.Proof.both _ _ _ _ _ _ _ q44 q26 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
     have q62 := Cash.Proof.mulL _ _ _ _ _ _ q61 q34 (@Cash.Proof.aj ℝ _ _ _)
     have q63 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ q8) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps))
     have q64 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ q8)
     have q65 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre |q3| 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have q66 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q65 q64) q63
     have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
     have q69 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨3, 0, 0⟩ q8) (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps))
     have q70 := Cash.Proof.hmul _ _ _ _ _ q31 (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q68 q50 q69)
     have q71 := @Cash.Proof.aLeaf ℝ q5 q8 (⟨0, 2, 0⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) rfl
     have q72 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps))
     have q74 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q75 := Cash.Proof.both _ _ _ _ _ _ _ q74 q26 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q78 := fun (q1 : ¬|q3| ≤ g) => have q37 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ g _ _ _ (@Cash.Proof.normAtom ℝ q5 (|q3|)) q27 (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.negLE _ _ _ q1) :);
       have q42 := (Cash.Proof.hmul _ _ _ _ _ q37 (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q40 q39 q41) :); have q59 := (fun (q25 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf
       ⟨1, 0, 1⟩ q8) q14)) => have q36 := (Cash.Proof.heqMul _ _ _ q25 (Cash.Proof.mulL _ _ _ _ _ _ q32 q34 q35) :); have q43 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q36 q42 (@Cash.Proof.right0 ℝ _ _ _ _ _ _
       (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q56 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q43 q52
       (Cash.Proof.both _ _ _ _ _ _ _ q53 q54 q55) :); have q58 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q31 q56 q57 :); (Cash.Proof.hfalse q58 :) :); have q77 := (fun (q60 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node
       (Cash.Proof.leaf ⟨0, 1, 1⟩ q8) q14)) => have q67 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q60 q62) q42 q66 :); have q73 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q67 q70
       (Cash.Proof.both _ _ _ _ _ _ _ q71 q54 q72) :); have q76 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q48 q73 q75 :); (Cash.Proof.hfalse q76 :) :); (Or.elim (Or.imp q17 q23 (And.right q24)) q59 q77 :)
     exact Classical.byContradiction q78)
  have ha := le_gauge x e
  rw [plane, pow_two, ← exp_add, add_halves, exp_log hv] at ha
  have iv : v ≤ x + exp (-g) := by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := rexp (-g)
                                    let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                    have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    let q5 := Cash.Proof.pre x 1 Cash.Proof.eps
                                    let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                    have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q4 (@Cash.Proof.azr ℝ q3 q6)
                                    have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 hx
                                    let q9 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                    have q10 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q9)
                                    have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                    have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) q4 (@Cash.Proof.azr ℝ _ _)) (exp_pos (-g))
                                    let q13 := 1 + x * q2
                                    let q14 := q13⁻¹
                                    let q15 := Cash.Proof.pre q14 1 Cash.Proof.eps
                                    have q16 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q15)
                                    have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 (@Eq.refl Bool true)
                                    have q18 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q15)
                                    have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                                    let q20 := Cash.Proof.pre q2 1 q15
                                    let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                                    let q22 := Cash.Proof.pre x 1 q15
                                    let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                                    have q24 := Cash.Proof.mulL _ _ _ _ _ _ q17 q19 (@Cash.Proof.aj ℝ q3 q21 q23)
                                    have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ x q2 q6 _ _ (@Cash.Proof.normAtom ℝ q3 x) (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.ajs ℝ _ q6 _)) (@Cash.Proof.normAtom ℝ _ _) q24
                                    have q26 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (x + q2) q13) q25
                                    have q27 := Cash.Proof.normSub _ _ _ _ _ q26 q4 (@Cash.Proof.azr ℝ _ _)
                                    have q28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 hv
                                    have q29 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 q15)
                                    have q30 := @Cash.Proof.preL ℝ _ x q9 q20 (Cash.Proof.pre q2 2 q15) 1 q29
                                    have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 (@Eq.refl Bool true)
                                    have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB x _ _ _ 1 1 q16) rfl
                                    let q33 := Cash.Proof.pre x 1 (Cash.Proof.pre q2 2 q15)
                                    let q34 := Cash.Proof.pre x 2 q20
                                    have q35 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q33) (Cash.Proof.leaf ⟨1, 0, 0⟩ q34)
                                    have q36 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q8 q12 q11) q28 (Cash.Proof.mulR _ _ _ _ _ _ q31 q32 q35)
                                    have q37 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x) (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.ajs ℝ _ q6 _)
                                    have q38 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q39 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q40 := Cash.Proof.both _ _ _ _ _ _ _ q38 q39 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q41 := @Cash.Proof.aj ℝ q3 q23 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                    have q42 := @Cash.Proof.aj ℝ q3 q21 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                    have q43 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q21 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)) (Cash.Proof.node q23 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5))
                                    have q44 := Cash.Proof.normSub _ _ _ _ _ q26 (Cash.Proof.normNeg _ _ _ q37 q40) (Cash.Proof.both _ _ _ _ _ _ _ q42 q41 q43)
                                    have q47 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (@Cash.Proof.normMul ℝ _ x q2 q6 _ _ (@Cash.Proof.normAtom ℝ q3 x) (@Cash.Proof.normAtom ℝ q3 q2) q11) (@Cash.Proof.aj ℝ _ _ _)
                                    have q48 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    let q49 := Cash.Proof.pre x 1 q9
                                    have q50 := @Cash.Proof.cLeaf ℝ q3 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q51 := Cash.Proof.both _ _ _ _ _ _ _ q48 q50 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    let q52 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q49)
                                    have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q47 q51) (@Cash.Proof.azl ℝ q3 q52)
                                    have q55 := fun (q46 : q13 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q53 q46
                                    have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q15) rfl
                                    have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL x _ _ _ 1 q16) rfl
                                    let q59 := Cash.Proof.pre x 1 q20
                                    have q60 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨1, 0, 0⟩ q59)
                                    have q61 := Cash.Proof.normMul _ _ _ _ _ q47 (@Cash.Proof.normAtom ℝ q3 q14) (Cash.Proof.mulL _ _ _ _ _ _ q57 q58 q60)
                                    have q62 := @Cash.Proof.cLeaf ℝ q3 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q63 := @Cash.Proof.cLeaf ℝ q3 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q64 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) (Cash.Proof.leaf
                                      ⟨0, 1, 0⟩ q59) Cash.Proof.z Cash.Proof.z Cash.Proof.z q62 q63 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q61 q64) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                    have q67 := fun (q56 : q13 * q14 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q65 q56
                                    have q68 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 q13))
                                    have q70 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (Cash.Proof.hmul _ _ _ _ _ q8 q12 q11) (@Cash.Proof.aj ℝ _ _ _)
                                    have q71 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q72 := @Cash.Proof.cLeaf ℝ q3 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q73 := Cash.Proof.both _ _ _ _ _ _ _ q71 q72 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q75 := fun (q69 : Cash.Proof.Holds Cash.Proof.Kind.eq q52) => have q74 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q69 q70 q73 :); (Cash.Proof.hfalse q74 :)
                                    have q76 := Or.resolve_left (Or.imp q55 q67 (And.right (And.right q68))) q75
                                    have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q9) rfl
                                    have q78 := @Cash.Proof.preR ℝ _ q2 q15 Cash.Proof.eps q15 1 (@Cash.Proof.epsR ℝ q3 q15)
                                    have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q78 (@Eq.refl Bool true)
                                    let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
                                    have q81 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) q80
                                    have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q5) rfl
                                    have q83 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q15)
                                    have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q83 rfl
                                    let q85 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
                                    have q86 := Cash.Proof.mulL _ _ _ _ _ _ q82 q84 (@Cash.Proof.ajs ℝ q3 q6 q85)
                                    have q87 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q80 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)) (Cash.Proof.node q85 q6)
                                    have q88 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q77 q79 q81) q86 q87
                                    have q89 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsR ℝ q3 q15)
                                    have q90 := @Cash.Proof.preL ℝ _ x q20 q9 (Cash.Proof.pre q2 2 q15) 1 q89
                                    have q91 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q90 (@Eq.refl Bool true)
                                    have q92 := @Cash.Proof.preB ℝ _ x q20 Cash.Proof.eps q20 1 1 (@Cash.Proof.epsR ℝ q3 q20)
                                    have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q92 (@Eq.refl Bool true)
                                    let q94 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
                                    let q95 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
                                    have q96 := Cash.Proof.mulR _ _ _ _ _ _ q91 q93 (@Cash.Proof.ajs ℝ q3 q94 q95)
                                    have q97 := Cash.Proof.mulL _ _ _ _ _ _ q88 q96 (@Cash.Proof.both ℝ _ _ _ q95 q94 _ _ _ (@Cash.Proof.ajs ℝ _ _ q95) (@Cash.Proof.left1 ℝ _ q85 q6 q94 _ _ (@Cash.Proof.aj ℝ _ q6 q94)
                                      (@Cash.Proof.aj ℝ _ q85 _)) (@Cash.Proof.aj ℝ _ _ _))
                                    have q98 := @Cash.Proof.cLeaf ℝ q3 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q99 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q100 := @Cash.Proof.both ℝ _ q21 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) q80 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) Cash.Proof.z Cash.Proof.z Cash.Proof.z q98 q99 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q101 := Cash.Proof.right1 _ _ _ _ _ q100 (@Cash.Proof.azr ℝ q3 q95)
                                    have q102 := @Cash.Proof.cLeaf ℝ q3 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q103 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q104 := @Cash.Proof.right0 ℝ _ q6 q94 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) Cash.Proof.z q94 q103 (@Cash.Proof.azl ℝ q3 q94)
                                    have q105 := @Cash.Proof.both ℝ _ q23 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) q85 (Cash.Proof.node q6 q94) Cash.Proof.z q94 q94 q102 q104 (@Cash.Proof.azl ℝ q3 q94)
                                    have q106 := Cash.Proof.both _ _ _ _ _ _ _ q101 q105 (@Cash.Proof.aj ℝ q3 q95 q94)
                                    have q109 := fun (q1 : ¬v ≤ x + q2) => have q45 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q44 (Cash.Proof.negLE _ _ _ q1) :); have q107 := (Cash.Proof.hadd _ _ _ _ _ q45
                                      (Cash.Proof.heqMul _ _ _ q76 q97) q106 :); have q108 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q36 q107 (@Cash.Proof.both ℝ _ _ _ q95 q94 _ _ _ (@Cash.Proof.cLeaf ℝ _ q34 _ _
                                      (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q33 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q108 :)
                                    exact Classical.byContradiction q109)
  (suffices q0 : log x - x * rexp (-g) ≤ log v → free x ≤ gauge g x + rexp (-g) * (1 + x ^ 2) / 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q6 := fun (q1 : ¬x + rexp (-g) ≠ 0) => have q2 : ((x + rexp (-g)) : ℝ) = 0 := ((Classical.byContradiction q1) :); have q3 : (0 : ℝ) < ((x + rexp (-g)) / (1 + x * rexp (-g))) := (hv :);
        have q4 : (((x + rexp (-g)) / (1 + x * rexp (-g))) : ℝ) ≤ (x + rexp (-g)) := (iv :); (lt_irrefl _ (by linear_combination q2 + q3 + q4 : (0 : ℝ) < 0) :)
      have q11 := fun (q7 : ¬1 + x * rexp (-g) ≠ 0) => have q8 : (0 : ℝ) < (rexp (-g)) := ((exp_pos (-g)) :); have q9 : ((1 + x * rexp (-g)) : ℝ) = 0 := ((Classical.byContradiction q7) :);
        (lt_irrefl _ (by linear_combination (mul_pos (sub_pos.mpr hx) (sub_pos.mpr q8)) + q9 : (0 : ℝ) < 0) :)
      have q12 := log_div (Classical.byContradiction q6) (Classical.byContradiction q11)
      have q13 := @congrArg _ Prop _ _ (fun _a => log x - x * rexp (-g) ≤ _a) q12
      have q19 := fun (q15 : ¬x ≤ x + rexp (-g)) => have q16 : (0 : ℝ) < (rexp (-g)) := ((exp_pos (-g)) :); have q17 : ((x + rexp (-g)) : ℝ) < x := ((not_le.mp q15) :); (lt_irrefl _ (by linear_combination q16 + q17 : (0 : ℝ) < 0) :)
      have q25 := fun (q21 : ¬0 < 1 + x * rexp (-g)) => have q22 : (0 : ℝ) < (rexp (-g)) := ((exp_pos (-g)) :); have q23 : ((1 + x * rexp (-g)) : ℝ) ≤ 0 := ((not_lt.mp q21) :);
        (lt_irrefl _ (by linear_combination (mul_pos (sub_pos.mpr hx) (sub_pos.mpr q22)) + q23 : (0 : ℝ) < 0) :)
      have q26 := log_le_sub_one_of_pos (Classical.byContradiction q25)
      have q30 := fun (q14 : ¬log x - x * rexp (-g) ≤ log (x + rexp (-g)) - log (1 + x * rexp (-g))) => have q20 : ((log x) : ℝ) ≤ (log (x + rexp (-g))) := ((log_le_log hx (Classical.byContradiction q19)) :);
        have q27 : ((log (1 + x * rexp (-g))) : ℝ) ≤ (1 + x * rexp (-g) - 1) := (q26 :); have q28 : ((log (x + rexp (-g)) - log (1 + x * rexp (-g))) : ℝ) < (log x - x * rexp (-g)) := ((not_le.mp q14) :);
        (lt_irrefl _ (by linear_combination q20 + q27 + q28 : (0 : ℝ) < 0) :)
      exact q0 (Eq.mpr (id q13) (Classical.byContradiction q30))); intro hv')
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q6 := fun (q1 : (¬free x ≤ gauge g x + rexp (-g) * (1 + x ^ 2) / 2 :)) => have q3 : ((gauge g x + rexp (-g) * (1 + x ^ 2) / 2 :) : ℝ) < ((x * log x - x) / 2) := ((not_le.mp q1) :);
     have q4 : ((x * (log v / 2) - v / 2) : ℝ) ≤ (gauge g x) := (ha :); (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (sub_pos.mpr hx)) (sub_nonneg.mpr hv')) + iv + 2 * q3 + 2 * q4 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q6)

variable {t g : ℝ}

/-- Gauge on an integer occupation number n with scaling parameter t. -/
def G (t g : ℝ) (n : ℕ) := t * gauge g (n / t)

lemma G_lip (ht : 0 < t) (hg : 0 ≤ g) {m n : ℕ} (h : m ≤ n) :
    |G t g m - G t g n| ≤ g * (n - (m : ℝ)) := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := G t g m - G t g n
   let q3 := |q2|
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q6 := Nat.cast m / t
   let q7 := q6 - Nat.cast n / t
   let q8 := |q7|
   let q9 := Cash.Proof.pre q8 1 Cash.Proof.eps
   let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   let q12 := Cash.Proof.pre t 1 Cash.Proof.eps
   have q13 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
   have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q11 q13
   have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 ht
   have q16 := Cash.Proof.preL g _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q9)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
   have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 g) (@Cash.Proof.normAtom ℝ q5 q8) q17
   let q19 := gauge g q6
   let q20 := gauge g (Nat.cast n / t)
   let q21 := q19 - q20
   let q22 := |q21|
   let q23 := Cash.Proof.pre q22 1 Cash.Proof.eps
   have q24 := @Cash.Proof.cLeaf ℝ q5 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q22) q24
   let q26 := Cash.Proof.pre g 1 q9
   let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
   have q28 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) q27
   have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q18 q25 q28) (gauge_lip hg q6 (Nat.cast n / t))
   have q30 := Cash.Proof.preR q8 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q12)
   have q31 := @Cash.Proof.preR ℝ _ g q12 q9 (Cash.Proof.pre q8 1 q12) 1 q30
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 (@Eq.refl Bool true)
   have q33 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q12)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q33 (@Eq.refl Bool true)
   let q35 := Cash.Proof.pre g 1 (Cash.Proof.pre q8 1 q12)
   let q36 := Cash.Proof.pre q22 1 q12
   have q37 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) (Cash.Proof.leaf ⟨0, 1, 0⟩ q36)
   have q38 := Cash.Proof.hmul _ _ _ _ _ q15 q29 (Cash.Proof.mulR _ _ _ _ _ _ q32 q34 q37)
   have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q8) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left (@Cash.Rules.abs_rule ℝ q5 q7))
   have q40 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q41 := Cash.Proof.preR g _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q9)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
   have q44 := Cash.Proof.preL q8 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q12)
   have q45 := @Cash.Proof.preL ℝ _ g q9 q12 (Cash.Proof.pre q8 1 q12) 1 q44
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 (@Eq.refl Bool true)
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q35) (@Eq.refl Bool true)
   let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
   let q51 := Cash.Proof.pre q19 1 Cash.Proof.eps
   have q52 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q51)
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 (@Eq.refl Bool true)
   have q54 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) (@Cash.Proof.normAtom ℝ q5 q19) q53
   let q55 := Cash.Proof.pre q20 1 Cash.Proof.eps
   have q56 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q55)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 (@Eq.refl Bool true)
   have q58 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) (@Cash.Proof.normAtom ℝ q5 q20) q57
   let q59 := Cash.Proof.pre t 1 q55
   have q60 := @Cash.Proof.cLeaf ℝ q5 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q61 := Cash.Proof.normSub _ _ _ _ _ q54 (Cash.Proof.normNeg _ _ _ q58 q60) (@Cash.Proof.ajs ℝ _ _ _)
   let q62 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q63 := @Cash.Proof.cLeaf ℝ q5 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q63
   let q65 := Cash.Proof.pre t 1 q51
   let q66 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q59) (Cash.Proof.leaf ⟨1, 0, 0⟩ q65)
   let q67 := Cash.Proof.leaf ⟨0, 1, 0⟩ q62
   let q68 := G t g m - t * q20
   have q69 := Cash.Proof.normSub q68 _ _ _ _ q61 q64 (@Cash.Proof.aj ℝ q5 q66 q67)
   have q71 := fun (q50 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q69 q50
   have q73 := @Cash.Proof.cLeaf ℝ q5 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q74 := @Cash.Proof.cLeaf ℝ q5 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q75 := Cash.Proof.both _ _ _ _ _ _ _ q73 q74 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   let q76 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) (Cash.Proof.leaf ⟨0, 1, 0⟩ q65)
   have q77 := Cash.Proof.normSub (-q2) _ _ _ _ (Cash.Proof.normNeg q68 _ _ q61 q75) q64 (@Cash.Proof.aj ℝ q5 q76 q67)
   have q79 := fun (q72 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q77 q72
   have q80 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q2))
   let q82 := Cash.Proof.node q76 q67
   have q83 := @Cash.Proof.cLeaf ℝ q5 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q84 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q20) q83
   let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
   let q86 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
   have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q19) q84 (@Cash.Proof.aj ℝ q5 q85 q86)
   have q88 := @Cash.Proof.cLeaf ℝ q5 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q89 := @Cash.Proof.cLeaf ℝ q5 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q90 := Cash.Proof.both _ _ _ _ _ _ _ q88 q89 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q91 := @Cash.Proof.cLeaf ℝ q5 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q92 := Cash.Proof.both _ _ _ _ _ _ _ q91 q83 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q93 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q87 q90) q92
   have q94 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q22) q93 (@Cash.Proof.ajs ℝ _ _ _)
   have q95 := @And.right (0 ≤ |q21|) (q21 ≤ |q21| ∧ -q21 ≤ |q21| ∧ (|q21| = q21 ∨ |q21| = -q21)) (@Cash.Rules.abs_rule ℝ q5 q21)
   have q96 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q94 (And.left (And.right q95))
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q56 rfl
   have q99 := Cash.Proof.mulR _ _ _ _ _ _ q53 q98 (@Cash.Proof.ajs ℝ _ _ _)
   let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
   have q101 := Cash.Proof.mulR _ _ _ _ _ _ q99 q97 (@Cash.Proof.aj ℝ q5 q66 q100)
   let q103 : ℝ := Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps
   have q104 := Cash.Proof.preL g _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q103)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q104 rfl
   have q106 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL g _ _ _ 1 q106) rfl
   have q108 := Cash.Proof.mulR _ _ _ _ _ _ q105 q107 (@Cash.Proof.ajs ℝ _ _ _)
   have q109 := @Cash.Proof.cLeaf ℝ q5 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q110 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast m)) q109
   have q111 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q103)
   have q112 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast n)) q110 q111
   have q113 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 g) q112 q108
   have q114 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre g 1 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q115 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre g 1 q103) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q116 := Cash.Proof.both _ _ _ _ _ _ _ q114 q115 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q117 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (Cash.Proof.normNeg _ _ _ q113 q116) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q119 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps))
   have q120 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 g) q11 q119
   have q121 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q120 hg
   have q122 := @Cash.Proof.sendCmp ℝ q5 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge m n h
   have q123 := Cash.Proof.hmul _ _ _ _ _ q121 (Cash.Proof.certify _ _ _ _ q112 q122) q108
   have q130 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q22 q21 _ _ _ (@Cash.Proof.normAtom ℝ q5 q22) (Cash.Proof.normNeg _ _ _ q87 q90) (@Cash.Proof.ajs ℝ _ _ _)) (And.left q95)
   have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q52 rfl
   have q132 := Cash.Proof.mulR _ _ _ _ _ _ q131 q57 (@Cash.Proof.ajs ℝ _ _ _)
   have q133 := Cash.Proof.mulR _ _ _ _ _ _ q132 q97 (@Cash.Proof.aj ℝ q5 q76 q100)
   have q134 := @Cash.Proof.left0 ℝ _ q66 q48 q76 Cash.Proof.z q48 q75 (@Cash.Proof.azl ℝ q5 q48)
   have q135 := @Cash.Proof.right0 ℝ _ q76 q100 (Cash.Proof.node q66 q48) q48 (Cash.Proof.node q48 q100) q134 (@Cash.Proof.aj ℝ q5 q48 q100)
   have q136 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q48 q100) q67
   let q143 := Cash.Proof.node q85 q86
   have q148 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q62) (@Eq.refl Bool true)
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q59) rfl
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q65) rfl
   have q151 := Cash.Proof.mulL _ _ _ _ _ _ q149 q150 (@Cash.Proof.aj ℝ _ _ _)
   have q152 := @Cash.Proof.aj ℝ q5 q76 (Cash.Proof.leaf ⟨1, 0, 0⟩ q62)
   let q154 := Cash.Proof.pre t⁻¹ 1 Cash.Proof.eps
   have q155 := Cash.Proof.preL q20 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q154)
   have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q155) (@Eq.refl Bool true)
   have q157 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ t q51 q154 _ 1 (@Cash.Proof.preL ℝ _ q19 _ q154 q154 1 (@Cash.Proof.epsL ℝ q5 q154))) rfl
   let q158 := Cash.Proof.pre t 1 (Cash.Proof.pre q20 1 q154)
   let q159 := Cash.Proof.leaf ⟨1, 0, 0⟩ q158
   let q160 := Cash.Proof.pre t 1 (Cash.Proof.pre q19 1 q154)
   let q161 := Cash.Proof.leaf ⟨0, 1, 0⟩ q160
   have q162 := Cash.Proof.mulL _ _ _ _ _ _ q156 q157 (@Cash.Proof.aj ℝ q5 q159 q161)
   have q163 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q154)
   have q164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q163 rfl
   let q165 := Cash.Proof.node q159 q161
   let q166 := Cash.Proof.pre q3 1 q154
   let q167 := Cash.Proof.leaf ⟨1, 0, 0⟩ q166
   have q168 := Cash.Proof.mulL _ _ _ _ _ _ q162 q164 (@Cash.Proof.aj ℝ q5 q165 q167)
   have q169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q166) (@Eq.refl Bool true)
   have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q158) (@Eq.refl Bool true)
   have q171 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q160) (@Eq.refl Bool true)
   let q172 := Cash.Proof.leaf ⟨0, 1, 0⟩ q158
   let q173 := Cash.Proof.leaf ⟨1, 0, 0⟩ q160
   have q174 := Cash.Proof.mulL _ _ _ _ _ _ q170 q171 (@Cash.Proof.aj ℝ q5 q172 q173)
   let q175 := Cash.Proof.node q172 q173
   let q176 := Cash.Proof.leaf ⟨0, 1, 0⟩ q166
   have q177 := Cash.Proof.mulL _ _ _ _ _ _ q174 q169 (@Cash.Proof.aj ℝ q5 q175 q176)
   let q180 := |q7|
   have q181 := Cash.Proof.preL (Nat.cast m) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q154)
   have q182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q181 rfl
   have q183 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast m)) (@Cash.Proof.normAtom ℝ q5 (t⁻¹)) q182
   have q184 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (Nat.cast m) t) q183
   have q185 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q154)
   have q186 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q185 rfl
   have q187 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast n)) (@Cash.Proof.normAtom ℝ q5 (t⁻¹)) q186
   have q188 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (Nat.cast n) t) q187
   let q189 := Cash.Proof.pre (Nat.cast n) 1 q154
   have q190 := @Cash.Proof.cLeaf ℝ q5 q189 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q191 := Cash.Proof.normSub _ _ _ _ _ q184 (Cash.Proof.normNeg _ _ _ q188 q190) (@Cash.Proof.ajs ℝ _ _ _)
   have q192 := Cash.Proof.normSub _ _ _ _ _ q191 (@Cash.Proof.normNeg ℝ _ q8 _ q10 (@Cash.Proof.normAtom ℝ q5 q8) q40) (@Cash.Proof.left1 ℝ _ _ _ q10 _ _ (@Cash.Proof.ajs ℝ _ _ q10) (@Cash.Proof.aj ℝ _ _ _))
   have q194 := fun (q179 : q180 = q7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q192 q179
   have q196 := @Cash.Proof.cLeaf ℝ q5 q189 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q197 := Cash.Proof.pre (Nat.cast m) 1 q154
   have q198 := @Cash.Proof.cLeaf ℝ q5 q197 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q199 := Cash.Proof.both _ _ _ _ _ _ _ q196 q198 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q200 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q8) q40
   let q201 := Cash.Proof.leaf ⟨0, 1, 0⟩ q197
   have q202 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q189) (Cash.Proof.node q10 q201)
   have q203 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q201 q10) q202
   have q204 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q191 q199) q200 q203
   have q206 := fun (q195 : q180 = -q7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q204 q195
   have q207 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q7))
   have q210 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q211 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q154)
   have q212 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (t⁻¹)) q210 q211
   have q214 := fun (q209 : 0 < t⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q212 q209
   have q216 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q217 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q216
   let q218 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
   have q219 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q217 (@Cash.Proof.azl ℝ q5 q218)
   have q221 := fun (q215 : t ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q219 q215
   have q222 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 t))
   have q224 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q226 := fun (q223 : Cash.Proof.Holds Cash.Proof.Kind.ge q218) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q223 q15 q224)
   have q227 := Or.resolve_right (Or.imp q214 q221 (And.left q222)) q226
   have q228 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q181 rfl
   have q229 := Cash.Proof.mulL _ _ _ _ _ _ q228 q186 (@Cash.Proof.ajs ℝ _ q201 _)
   have q230 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify _ _ _ _ q112 q122) q227 q229
   have q235 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q41 rfl
   have q236 := Cash.Proof.preR g _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q197)
   have q237 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q236 rfl
   let q238 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
   let q239 := Cash.Proof.pre g 1 q197
   let q240 := Cash.Proof.leaf ⟨0, 1, 0⟩ q239
   have q241 := Cash.Proof.mulL _ _ _ _ _ _ q235 q237 (@Cash.Proof.aj ℝ q5 q238 q240)
   have q242 := Cash.Proof.preR g _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q189)
   have q243 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q242 rfl
   let q244 := Cash.Proof.pre g 1 q189
   let q245 := Cash.Proof.leaf ⟨1, 0, 0⟩ q244
   have q246 := @Cash.Proof.ajs ℝ q5 q245 (Cash.Proof.node q238 q240)
   have q250 := fun (q248 : t = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q219 q248
   let q252 := Cash.Proof.pre t 1 q154
   have q253 := @Cash.Proof.cLeaf ℝ q5 q252 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q254 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q154)
   have q255 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q254 rfl
   have q256 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) (@Cash.Proof.normAtom ℝ q5 (t⁻¹)) q255
   have q257 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q256 q253) (@Cash.Proof.aj ℝ _ _ _)
   have q259 := fun (q251 : t * t⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q257 q251
   have q262 := fun (q260 : Cash.Proof.Holds Cash.Proof.Kind.eq q218) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q260 q15 q224)
   have q263 := Or.resolve_left (Or.imp q250 q259 (And.right (And.right q222))) q262
   have q264 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ t q154 q51 _ 1 (@Cash.Proof.preR ℝ _ q19 q154 _ q154 1 (@Cash.Proof.epsR ℝ _ q154))) rfl
   have q265 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ t q154 q55 _ 1 (@Cash.Proof.preR ℝ _ q20 q154 _ q154 1 (@Cash.Proof.epsR ℝ _ q154))) rfl
   have q266 := Cash.Proof.mulR _ _ _ _ _ _ q264 q265 (@Cash.Proof.ajs ℝ q5 q161 q159)
   have q267 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q252)
   have q268 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q267 (@Eq.refl Bool true)
   let q269 := Cash.Proof.pre q22 1 q252
   let q270 := Cash.Proof.leaf ⟨1, 0, 0⟩ q269
   have q271 := Cash.Proof.mulR _ _ _ _ _ _ q266 q268 (@Cash.Proof.ajs ℝ q5 q165 q270)
   have q272 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q51) rfl
   have q273 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q55) rfl
   have q274 := Cash.Proof.mulR _ _ _ _ _ _ q272 q273 (@Cash.Proof.aj ℝ q5 q85 q86)
   have q275 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q23) (@Eq.refl Bool true)
   have q276 := @Cash.Proof.mulR ℝ _ q143 q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q143 q27 (Cash.Proof.node q143 q27) q274 q275 (@Cash.Proof.aj ℝ q5 q143 q27)
   let q277 := Cash.Proof.node q270 q165
   have q278 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node q143 q27) q277
   have q279 := Cash.Proof.heqMul _ _ _ q263 (Cash.Proof.mulL _ _ _ _ _ _ q276 q271 q278)
   let q280 := Cash.Proof.node q240 q85
   have q281 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q240 q85) (@Cash.Proof.aj ℝ q5 q280 q86)
   let q282 := Cash.Proof.node q280 q86
   have q283 := Cash.Proof.left1 _ _ _ _ _ q281 (@Cash.Proof.aj ℝ q5 q238 q282)
   let q284 := Cash.Proof.node q238 q282
   let q285 := Cash.Proof.node q27 q245
   have q286 := Cash.Proof.both _ _ _ _ _ _ _ q283 (@Cash.Proof.ajs ℝ q5 q245 q27) (@Cash.Proof.aj ℝ q5 q284 q285)
   have q287 := @Cash.Proof.aj ℝ q5 q277 (Cash.Proof.node q284 q285)
   have q289 := @Cash.Proof.cLeaf ℝ q5 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q290 := @Cash.Proof.right0 ℝ _ q238 q282 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) Cash.Proof.z q282 q289 (@Cash.Proof.azl ℝ q5 q282)
   have q291 := @Cash.Proof.aLeaf ℝ q5 q23 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q292 := Cash.Proof.leaf ⟨0, 2, 0⟩ q23
   have q293 := Cash.Proof.right0 _ _ _ _ _ q291 (@Cash.Proof.aj ℝ q5 q292 q245)
   let q294 := Cash.Proof.node q292 q245
   have q295 := Cash.Proof.both _ _ _ _ _ _ _ q290 q293 (@Cash.Proof.aj ℝ q5 q282 q294)
   have q296 := @Cash.Proof.aj ℝ q5 q277 (Cash.Proof.node q282 q294)
   have q298 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q23) rfl
   have q299 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q267 rfl
   let q300 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   let q301 := Cash.Proof.leaf ⟨0, 1, 0⟩ q269
   have q302 := Cash.Proof.mulL _ _ _ _ _ _ q298 q299 (@Cash.Proof.ajs ℝ q5 q300 q301)
   have q303 := @Cash.Proof.aLeaf ℝ q5 q23 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q304 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
   let q305 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   let q306 := Cash.Proof.node q304 q305
   let q307 := Cash.Proof.leaf ⟨2, 0, 0⟩ q23
   have q308 := Cash.Proof.right1 _ _ _ _ _ q303 (@Cash.Proof.aj ℝ q5 q306 q307)
   have q309 := @Cash.Proof.aj ℝ q5 q301 (Cash.Proof.node q306 q307)
   have q310 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q263 q302) q130 (Cash.Proof.left1 _ _ _ _ _ q308 q309)
   have q311 := Cash.Proof.preR (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q154)
   have q312 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR g _ _ _ 1 q311) rfl
   have q313 := Cash.Proof.preR (Nat.cast m) _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q154)
   have q314 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR g _ _ _ 1 q313) rfl
   have q315 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q154)
   have q316 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q315 rfl
   let q317 := Cash.Proof.leaf ⟨1, 0, 0⟩ q239
   have q318 := Cash.Proof.mulR _ _ _ _ _ _ q314 q316 (@Cash.Proof.ajs ℝ q5 q317 q167)
   have q319 := Cash.Proof.mulR _ _ _ _ _ _ q312 q318 (@Cash.Proof.ajs ℝ _ _ _)
   let q320 := Cash.Proof.node q317 q304
   have q321 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q304 q317) (@Cash.Proof.aj ℝ q5 q320 q305)
   let q322 := Cash.Proof.node q320 q305
   have q323 := Cash.Proof.right1 _ _ _ _ _ q321 (@Cash.Proof.aj ℝ q5 q167 q322)
   let q324 := Cash.Proof.leaf ⟨0, 1, 0⟩ q244
   let q325 := Cash.Proof.node q167 q322
   let q326 := Cash.Proof.node q307 q324
   have q327 := Cash.Proof.both _ _ _ _ _ _ _ q323 (@Cash.Proof.aj ℝ q5 q307 q324) (@Cash.Proof.aj ℝ q5 q325 q326)
   have q328 := @Cash.Proof.aj ℝ q5 q301 (Cash.Proof.node q325 q326)
   have q330 := @Cash.Proof.cLeaf ℝ q5 q269 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q331 := @Cash.Proof.left0 ℝ _ q270 q165 q301 Cash.Proof.z q165 q330 (@Cash.Proof.azl ℝ q5 q165)
   have q332 := @Cash.Proof.cLeaf ℝ q5 q239 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q333 := @Cash.Proof.both ℝ _ q240 q85 q317 q304 Cash.Proof.z Cash.Proof.z Cash.Proof.z q332 q88 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q334 := @Cash.Proof.both ℝ _ q280 q86 q320 q305 Cash.Proof.z Cash.Proof.z Cash.Proof.z q333 q89 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q335 := @Cash.Proof.right1 ℝ _ q167 q322 q282 Cash.Proof.z q167 q334 (@Cash.Proof.azr ℝ q5 q167)
   have q336 := @Cash.Proof.cLeaf ℝ q5 q23 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q337 := @Cash.Proof.cLeaf ℝ q5 q244 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q338 := @Cash.Proof.both ℝ _ q292 q245 q307 q324 Cash.Proof.z Cash.Proof.z Cash.Proof.z q336 q337 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q339 := @Cash.Proof.both ℝ _ q282 q294 q325 q326 q167 Cash.Proof.z q167 q335 q338 (@Cash.Proof.azr ℝ q5 q167)
   have q340 := @Cash.Proof.both ℝ _ q277 (Cash.Proof.node q282 q294) q301 (Cash.Proof.node q325 q326) q165 q167 (Cash.Proof.node q165 q167) q331 q339 (@Cash.Proof.aj ℝ q5 q165 q167)
   have q342 := @Cash.Proof.cLeaf ℝ q5 q158 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q343 := @Cash.Proof.cLeaf ℝ q5 q160 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q344 := Cash.Proof.both _ _ _ _ _ _ _ q342 q343 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q345 := @Cash.Proof.cLeaf ℝ q5 q166 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q346 := Cash.Proof.both _ _ _ _ _ _ _ q344 q345 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q354 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q163 rfl
   have q355 := @Cash.Proof.mulL ℝ _ q76 q67 (Cash.Proof.leaf ⟨1, 0, 0⟩ q154) q165 q176 (Cash.Proof.node q165 q176) q162 q354 (@Cash.Proof.aj ℝ q5 q165 q176)
   have q356 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q51) rfl
   have q357 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q55) rfl
   have q358 := Cash.Proof.mulL _ _ _ _ _ _ q356 q357 (@Cash.Proof.aj ℝ q5 q304 q305)
   have q359 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q23) (@Eq.refl Bool true)
   have q360 := @Cash.Proof.mulL ℝ _ q143 q27 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q306 q300 (Cash.Proof.node q306 q300) q358 q359 (@Cash.Proof.aj ℝ q5 q306 q300)
   have q361 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q269) (@Eq.refl Bool true)
   let q362 := Cash.Proof.node q301 q175
   have q363 := @Cash.Proof.mulL ℝ _ q270 q165 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q301 q175 q362 q361 q174 (@Cash.Proof.aj ℝ q5 q301 q175)
   have q364 := @Cash.Proof.aj ℝ q5 q362 (Cash.Proof.node q306 q300)
   have q365 := Cash.Proof.heqMul _ _ _ q279 (Cash.Proof.mulL _ _ _ _ _ _ q363 q360 q364)
   let q366 := Cash.Proof.node q240 q304
   have q367 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q240 q304) (@Cash.Proof.aj ℝ q5 q366 q305)
   let q368 := Cash.Proof.node q366 q305
   have q369 := Cash.Proof.left1 _ _ _ _ _ q367 (@Cash.Proof.aj ℝ q5 q238 q368)
   let q370 := Cash.Proof.node q238 q368
   let q371 := Cash.Proof.node q300 q245
   have q372 := Cash.Proof.both _ _ _ _ _ _ _ q369 (@Cash.Proof.ajs ℝ q5 q245 q300) (@Cash.Proof.aj ℝ q5 q370 q371)
   have q373 := @Cash.Proof.aj ℝ q5 q362 (Cash.Proof.node q370 q371)
   have q375 := @Cash.Proof.cLeaf ℝ q5 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q376 := @Cash.Proof.right0 ℝ _ q300 q245 q27 Cash.Proof.z q245 q375 (@Cash.Proof.azl ℝ q5 q245)
   have q377 := @Cash.Proof.right0 ℝ _ q238 q368 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) Cash.Proof.z q368 q289 (@Cash.Proof.azl ℝ q5 q368)
   have q378 := Cash.Proof.both _ _ _ _ _ _ _ q377 q376 (@Cash.Proof.aj ℝ q5 q368 q245)
   have q379 := @Cash.Proof.aj ℝ q5 q362 (Cash.Proof.node q368 q245)
   let q381 := Cash.Proof.node q317 q85
   have q382 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q85 q317) (@Cash.Proof.aj ℝ q5 q381 q86)
   let q383 := Cash.Proof.node q381 q86
   have q384 := Cash.Proof.right1 _ _ _ _ _ q382 (@Cash.Proof.aj ℝ q5 q167 q383)
   let q385 := Cash.Proof.node q167 q383
   have q386 := @Cash.Proof.aj ℝ q5 q385 (Cash.Proof.node q300 q324)
   have q387 := Cash.Proof.both _ _ _ _ _ _ _ q384 (@Cash.Proof.aj ℝ q5 q300 q324) q386
   have q389 := @Cash.Proof.right0 ℝ _ q300 q324 q27 Cash.Proof.z q324 q375 (@Cash.Proof.azl ℝ q5 q324)
   have q390 := @Cash.Proof.right1 ℝ _ q385 (Cash.Proof.node q300 q324) q27 q324 (Cash.Proof.node q385 q324) q389 (@Cash.Proof.aj ℝ q5 q385 q324)
   have q391 := @Cash.Proof.aj ℝ q5 q270 (Cash.Proof.node q385 q324)
   have q392 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q269) rfl
   have q393 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q23) rfl
   have q394 := @Cash.Proof.mulL ℝ _ q301 q300 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q270 q27 (Cash.Proof.node q270 q27) q392 q393 (@Cash.Proof.aj ℝ q5 q270 q27)
   have q395 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q263 q302) q394
   have q397 := @Cash.Proof.cLeaf ℝ q5 q269 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q398 := @Cash.Proof.left0 ℝ _ q301 q175 q270 Cash.Proof.z q175 q397 (@Cash.Proof.azl ℝ q5 q175)
   have q399 := Cash.Proof.both _ _ _ _ _ _ _ q332 q91 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q400 := Cash.Proof.both _ _ _ _ _ _ _ q399 q83 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q401 := Cash.Proof.right1 _ _ _ _ _ q400 (@Cash.Proof.azr ℝ q5 q167)
   have q402 := Cash.Proof.both _ _ _ _ _ _ _ q401 q337 (@Cash.Proof.azr ℝ q5 q167)
   have q403 := @Cash.Proof.both ℝ _ q362 (Cash.Proof.node q368 q245) q270 (Cash.Proof.node q385 q324) q175 q167 (Cash.Proof.node q175 q167) q398 q402 (@Cash.Proof.aj ℝ q5 q175 q167)
   have q405 := @Cash.Proof.cLeaf ℝ q5 q158 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q406 := @Cash.Proof.cLeaf ℝ q5 q160 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q407 := Cash.Proof.both _ _ _ _ _ _ _ q405 q406 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q408 := Cash.Proof.both _ _ _ _ _ _ _ q407 q345 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q414 := fun (q1 : ¬q3 ≤ g * (Nat.cast n - Nat.cast m)) => have q118 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q117 (Cash.Proof.negLE _ _ _ q1) :); have q124 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q118 q123
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :);
     have q140 := (fun (q4 : Cash.Proof.Holds Cash.Proof.Kind.ge q10) => have q43 := (@Cash.Proof.heqMul ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q26)
     (Cash.Proof.heq _ _ q39 q4 q40) q42 :); have q49 := (@Cash.Proof.heqMul ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q48 (Cash.Proof.heqMul _ _ _ q43 q46) q47 :);
     have q102 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hadd ℝ _ _ _ q48 _ _ q49 q38 (@Cash.Proof.right0 ℝ _ _ _ q48 _ _ (@Cash.Proof.cLeaf ℝ _ q35 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)))
     (Cash.Proof.hmul _ _ _ _ _ q15 q96 q101) (@Cash.Proof.right1 ℝ _ q66 q100 _ _ q66 (@Cash.Proof.cLeaf ℝ _ q36 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q66)) :);
     have q125 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q102 q124 (@Cash.Proof.aj ℝ _ q66 _) :); have q127 := (fun (q81 : Cash.Proof.Holds Cash.Proof.Kind.eq q82) =>
     have q126 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q81 q125 (@Cash.Proof.both ℝ _ q76 q67 q66 _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q60 (@Cash.Proof.cLeaf ℝ _ q65 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q62 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q126 :) :); have q128 := (Or.resolve_right (Or.imp q71 q79 (And.right q80)) q127 :);
     have q129 := (Cash.Proof.hadd _ _ _ _ _ q49 q128 (@Cash.Proof.right0 ℝ _ q66 q67 q48 _ _ (@Cash.Proof.ajs ℝ _ q48 q66) (@Cash.Proof.aj ℝ _ _ q67)) :); have q137 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q129
     (Cash.Proof.hmul _ _ _ _ _ q15 q130 q133) (Cash.Proof.left0 _ _ _ _ _ q135 q136) :); have q138 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q137 q124 (@Cash.Proof.left1 ℝ _ _ q67 _ _ _ (@Cash.Proof.cLeaf ℝ _ q62 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :); have q139 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q38 q138 (@Cash.Proof.both ℝ _ _ _ q48 q100 _ _ _ (@Cash.Proof.cLeaf ℝ _ q35 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.cLeaf ℝ _ q36 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q139 :) :); have q329 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q310
     (Cash.Proof.hmul _ _ _ _ _ q227 q118 q319) (Cash.Proof.left1 _ _ _ _ _ q327 q328) :); have q388 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q96 (Cash.Proof.hmul _ _ _ _ _ q227 q118 q319) q387 :);
     have q396 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q395 q388 (Cash.Proof.left1 _ _ _ _ _ q390 q391) :); have q412 := (fun (q141 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)) =>
     have q231 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q230 q141 (@Cash.Proof.left1 ℝ _ _ q201 _ _ _ (@Cash.Proof.ajs ℝ _ q201 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q233 := (fun (q208 : Cash.Proof.Holds Cash.Proof.Kind.eq
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q189) (Cash.Proof.node q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q197)))) => have q232 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q208 q231 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q196
     (@Cash.Proof.both ℝ _ q10 _ _ q201 _ _ _ (@Cash.Proof.cLeaf ℝ _ q9 _ _ (@Eq.refl Bool true)) q198 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q232 :) :);
     have q234 := (Or.resolve_left (Or.imp q194 q206 (And.right q207)) q233 :); have q247 := (Cash.Proof.heqMul _ _ _ q234 (Cash.Proof.mulL _ _ _ _ _ _ q243 q241 q246) :); have q288 := (Cash.Proof.hadd _ _ _ _ _ q247 q279
     (Cash.Proof.right1 _ _ _ _ _ q286 q287) :); have q297 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q29 q288 (Cash.Proof.right1 _ _ _ _ _ q295 q296) :);
     have q341 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q297 q329 q340 :); have q348 := (fun (q142 : Cash.Proof.Holds Cash.Proof.Kind.ge q143) => have q146 := (fun (q144 : Cash.Proof.Holds Cash.Proof.Kind.eq q82) =>
     have q145 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q144 (@Cash.Proof.hadd ℝ _ _ _ q66 _ _ (@Cash.Proof.hmul ℝ _ _ _ _ q143 q66 q15 q142 q99) q124 (@Cash.Proof.aj ℝ _ q66 _)) (@Cash.Proof.both ℝ _ q76 q67 q66 _ _ _ _
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q60 (@Cash.Proof.cLeaf ℝ _ q65 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q62 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q145 :) :); have q147 := (Or.resolve_right (Or.imp q71 q79 (And.right q80)) q146 :); have q153 := (Cash.Proof.heqMul _ _ _ q147 (Cash.Proof.mulL _ _ _ _ _ _ q151 q148 q152) :); have q178 := (Cash.Proof.heqMul _ _ _
     (Cash.Proof.heqMul _ _ _ q153 q168) q177 :); have q347 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q178 q341 q346 :); (Cash.Proof.hfalse q347 :) :); have q374 := (Cash.Proof.hadd _ _ _ _ _ q247 q365
     (Cash.Proof.right1 _ _ _ _ _ q372 q373) :); have q380 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q29 q374 (Cash.Proof.right1 _ _ _ _ _ q378 q379) :);
     have q404 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q380 q396 q403 :); have q410 := (fun (q349 : Cash.Proof.Holds Cash.Proof.Kind.gt q306) => have q352 := (fun (q350 : Cash.Proof.Holds Cash.Proof.Kind.eq
     (Cash.Proof.node q66 q67)) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q350 (@Cash.Proof.hadd ℝ _ _ _ q76 _ _ (@Cash.Proof.hmul ℝ _ _ _ _ q306 q76 q15 q349 q132) q124 q152) (@Cash.Proof.both ℝ _ q66 q67 q76 _ _ _ _ q75
     (@Cash.Proof.cLeaf ℝ _ q62 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))) :); have q353 := (Or.resolve_left (Or.imp q71 q79 (And.right q80)) q352 :); have q409 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
     (Cash.Proof.heqMul _ _ _ q353 q355) q404 q408 :); (Cash.Proof.hfalse q409 :) :); (Or.elim (@Cash.Proof.branchWeak ℝ _ _ _ q90) q348 q410 :) :); (Or.elim (@Cash.Proof.branchWeak ℝ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) q140 q412 :)
   exact Classical.byContradiction q414)

lemma G_support (ht : 0 < t) (hg : 0 ≤ g) (m : ℕ) :
    ∃ h, |h| ≤ g ∧ G t g m = m*h - t*((exp h)^2/2) := by
  obtain ⟨h,hh,e,-⟩ := gauge_support hg (m/t)
  exact ⟨h,hh,by (set_option backward.isDefEq.respectTransparency false in
                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q3 := Nat.cast m * h - t * (rexp h ^ 2 / 2)
                  let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                  have q6 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre h 1 Cash.Proof.eps)
                  have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast m) _ _ _ 1 q6) rfl
                  have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast m)) (@Cash.Proof.normAtom ℝ q5 h) q7
                  have q9 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q5 (rexp h))
                  have q10 := Cash.Proof.preB (rexp h) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                  have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                  have q12 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                  have q13 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q12
                  let q14 := Cash.Proof.pre (rexp h) 2 Cash.Proof.eps
                  have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q14) rfl
                  have q16 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q9 q11) q13 q15
                  have q17 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (rexp h ^ 2 :) 2) q16
                  have q18 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q14)
                  have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q18 rfl
                  have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q17 q19
                  let q21 := Cash.Proof.pre t 1 q14
                  have q22 := @Cash.Proof.cLeaf ℝ q5 q21 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                  have q23 := Cash.Proof.normSub _ _ _ _ _ q8 (Cash.Proof.normNeg _ _ _ q20 q22) (@Cash.Proof.ajs ℝ _ _ _)
                  have q24 := @Cash.Proof.normAtom ℝ q5 (gauge g (Nat.cast m / t))
                  let q25 := Cash.Proof.pre (gauge g (Nat.cast m / t)) 1 Cash.Proof.eps
                  have q26 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q25)
                  have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 (@Eq.refl Bool true)
                  have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q24 q27
                  let q29 := Cash.Proof.pre t 1 q25
                  have q30 := @Cash.Proof.cLeaf ℝ q5 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q31 := Cash.Proof.normSub _ _ _ _ _ q23 (Cash.Proof.normNeg _ _ _ q28 q30) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                  have q32 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt (G t g m) q3) => Cash.Proof.certify _ _ _ _ q31 q4
                  have q34 := @Cash.Proof.cLeaf ℝ q5 q21 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                  let q35 := Cash.Proof.pre (Nat.cast m) 1 (Cash.Proof.pre h 1 Cash.Proof.eps)
                  have q36 := @Cash.Proof.cLeaf ℝ q5 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q37 := Cash.Proof.both _ _ _ _ _ _ _ q34 q36 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                  let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                  let q39 := Cash.Proof.leaf ⟨1, 0, 1⟩ q21
                  let q40 := Cash.Proof.node q39 q38
                  have q41 := @Cash.Proof.aj ℝ q5 q40 (Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
                  have q42 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q38 q39) q41
                  have q43 := Cash.Proof.normSub _ _ _ _ _ q28 (Cash.Proof.normNeg _ _ _ q23 q37) q42
                  have q44 := fun (q33 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 (G t g m)) => Cash.Proof.certify _ _ _ _ q43 q33
                  let q46 := Cash.Proof.leaf ⟨0, 1, 1⟩ q21
                  let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
                  let q48 := Cash.Proof.node q46 q47
                  let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
                  let q50 := Cash.Proof.pre t⁻¹ 1 Cash.Proof.eps
                  have q51 := Cash.Proof.preL (Nat.cast m) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q50)
                  have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
                  have q53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast m)) (@Cash.Proof.normAtom ℝ q5 (t⁻¹)) q52
                  have q54 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (Nat.cast m) t) q53
                  have q55 := Cash.Proof.preR h _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q50)
                  have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast m) _ _ _ 1 q55) rfl
                  have q57 := Cash.Proof.normMul _ _ _ _ _ q54 (@Cash.Proof.normAtom ℝ q5 h) q56
                  have q58 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                  have q59 := Cash.Proof.normSub _ _ _ _ _ q57 (Cash.Proof.normNeg _ _ _ q17 q58) (@Cash.Proof.ajs ℝ _ _ _)
                  have q60 := @Cash.Proof.cLeaf ℝ q5 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                  let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
                  have q63 := @Cash.Proof.normNeg ℝ _ (gauge g (Nat.cast m / t)) q61 q62 q24 q60
                  have q64 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 1⟩ q14) q62
                  let q65 := Cash.Proof.pre (Nat.cast m) 1 (Cash.Proof.pre h 1 q50)
                  have q66 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q62 (Cash.Proof.leaf ⟨0, 1, 1⟩ q14)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q65)
                  have q67 := Cash.Proof.normSub _ _ _ _ _ q59 q63 (Cash.Proof.left0 _ _ _ _ _ q64 q66)
                  have q68 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q67 e
                  have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q65) (@Eq.refl Bool true)
                  have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q25) (@Eq.refl Bool true)
                  have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q14) rfl
                  have q72 := @Cash.Proof.aj ℝ q5 q61 (Cash.Proof.leaf ⟨1, 0, 1⟩ q14)
                  have q73 := @Cash.Proof.mulL ℝ _ q62 (Cash.Proof.leaf ⟨0, 1, 1⟩ q14) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q61 (Cash.Proof.leaf ⟨1, 0, 1⟩ q14) (Cash.Proof.node q61 (Cash.Proof.leaf ⟨1, 0, 1⟩ q14)) q70 q71 q72
                  have q74 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q61 (Cash.Proof.leaf ⟨1, 0, 1⟩ q14)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q65)
                  have q75 := Cash.Proof.heqMul _ _ _ q68 (Cash.Proof.mulL _ _ _ _ _ _ q73 q69 q74)
                  have q76 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q25)
                  have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
                  have q78 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q14)
                  have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q78 rfl
                  let q80 := Cash.Proof.pre t 1 Cash.Proof.eps
                  have q81 := @Cash.Proof.mulL ℝ _ q61 (Cash.Proof.leaf ⟨1, 0, 1⟩ q14) (Cash.Proof.leaf ⟨1, 0, 0⟩ q80) q38 q39 q40 q77 q79 (@Cash.Proof.ajs ℝ q5 q38 q39)
                  have q82 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q65)
                  have q83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q82 rfl
                  let q84 := Cash.Proof.pre t 1 q65
                  let q85 := Cash.Proof.leaf ⟨0, 1, 0⟩ q84
                  have q86 := Cash.Proof.mulL _ _ _ _ _ _ q81 q83 (@Cash.Proof.ajs ℝ q5 q40 q85)
                  have q87 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q84) (@Eq.refl Bool true)
                  have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q21) rfl
                  have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q29) (@Eq.refl Bool true)
                  let q90 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
                  let q91 := Cash.Proof.leaf ⟨2, 0, 0⟩ q29
                  have q92 := Cash.Proof.mulL _ _ _ _ _ _ q88 q89 (@Cash.Proof.aj ℝ q5 q90 q91)
                  have q93 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ q84) (Cash.Proof.node q90 q91)
                  have q94 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q75 q86) (Cash.Proof.mulL _ _ _ _ _ _ q87 q92 q93)
                  have q96 := @Cash.Proof.cLeaf ℝ q5 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q97 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q96
                  have q98 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q80)
                  have q99 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q97 q98
                  have q101 := fun (q95 : t = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q99 q95
                  have q103 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre t 1 q50) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q104 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q50)
                  have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
                  have q106 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) (@Cash.Proof.normAtom ℝ q5 (t⁻¹)) q105
                  have q107 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q106 q103) (@Cash.Proof.aj ℝ _ _ _)
                  have q109 := fun (q102 : t * t⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q107 q102
                  have q110 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 t))
                  have q112 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                  have q113 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q80)
                  have q114 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q112 q113
                  have q115 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q114 ht
                  have q116 := @Cash.Proof.cLeaf ℝ q5 q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q118 := fun (q111 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q80)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q111 q115 q116)
                  have q119 := Or.resolve_left (Or.imp q101 q109 (And.right (And.right q110))) q118
                  have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q35) rfl
                  have q121 := Cash.Proof.preL t _ _ _ 1 (Cash.Proof.preR (Nat.cast m) _ _ _ 1 q55)
                  have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q121 rfl
                  have q123 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 q50)) q49 q49 q85 (Cash.Proof.node q85 q49) q120 q122 (@Cash.Proof.ajs ℝ q5 q49 q85)
                  have q124 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q84) rfl
                  have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q35) rfl
                  have q126 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ q84) (Cash.Proof.leaf ⟨0, 2, 0⟩ q35)
                  have q127 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q119 q123) (Cash.Proof.mulL _ _ _ _ _ _ q124 q125 q126)
                  have q128 := Cash.Proof.hadd _ _ _ _ _ q94 q127 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q84 _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _))
                  have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q21) rfl
                  have q130 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q29) rfl
                  have q131 := @Cash.Proof.mulL ℝ _ q90 q91 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q46 q47 q48 q129 q130 (@Cash.Proof.aj ℝ q5 q46 q47)
                  have q132 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q35) rfl
                  have q133 := @Cash.Proof.mulL ℝ _ (Cash.Proof.node q90 q91) (Cash.Proof.leaf ⟨0, 2, 0⟩ q35) (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q48 q49 (Cash.Proof.node q48 q49) q131 q132 (@Cash.Proof.aj ℝ q5 q48 q49)
                  have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q21) rfl
                  have q135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q29) rfl
                  have q136 := @Cash.Proof.mulL ℝ _ q46 q47 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q39 q38 q40 q134 q135 (@Cash.Proof.aj ℝ q5 q39 q38)
                  have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q35) rfl
                  have q138 := @Cash.Proof.mulL ℝ _ q48 q49 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q40 (Cash.Proof.leaf ⟨0, 1, 0⟩ q35) (Cash.Proof.node q40 (Cash.Proof.leaf ⟨0, 1, 0⟩ q35)) q136 q137 q41
                  have q139 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q128 q133) q138
                  have q141 := fun (q45 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q48 q49)) => have q140 := (Cash.Proof.hadd _ _ _ _ _ q45 q139 (@Cash.Proof.both ℝ _ q48 q49 q40 _ _ _ _
                    (@Cash.Proof.both ℝ _ q46 q47 q39 q38 _ _ _ q34 (@Cash.Proof.cLeaf ℝ _ q29 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q36 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q140 :)
                  have q143 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q84) rfl
                  have q144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q21) rfl
                  have q145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q29) rfl
                  have q146 := @Cash.Proof.mulL ℝ _ q39 q38 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q46 q47 q48 q144 q145 (@Cash.Proof.aj ℝ q5 q46 q47)
                  have q147 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q84) q48
                  have q148 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q75 q86) (Cash.Proof.mulL _ _ _ _ _ _ q143 q146 q147)
                  have q149 := Cash.Proof.hadd _ _ _ _ _ q148 (Cash.Proof.heqMul _ _ _ q119 q123) (@Cash.Proof.both ℝ _ _ q48 q85 q49 _ _ _ (@Cash.Proof.cLeaf ℝ _ q84 _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ q5 q48 q49)
                    (@Cash.Proof.azl ℝ _ _))
                  have q151 := fun (q1 : ¬G t g m = q3) => have q142 := (Or.resolve_left (Or.imp q32 q44 (Cash.Proof.neCases _ _ _ q1)) q141 :); have q150 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q142 q149
                    (@Cash.Proof.both ℝ _ q40 _ q48 q49 _ _ _ (@Cash.Proof.both ℝ _ q39 q38 q46 q47 _ _ _ q22 q30 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q35 _ _ (@Eq.refl Bool true))
                    (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q150 :)
                  exact Classical.byContradiction q151)⟩

lemma pow_bound (ht : 0 < t) (hg : 0 ≤ g) (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (he : r ≤ exp g) :
    r^m ≤ exp (G t g m + t*(r^2 + exp (-g))/2) := by
  let s := max r (exp (-g))
  have hs : 0 < s := by (set_option backward.isDefEq.respectTransparency false in
                         have q4 := @Cash.Rules.max_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) r (rexp (-g))
                         have q7 := fun (q1 : ¬0 < s) => have q2 : ((max r (rexp (-g))) : ℝ) ≤ 0 := ((not_lt.mp q1) :); have q3 : (0 : ℝ) < (rexp (-g)) := ((exp_pos (-g)) :); have q5 : ((rexp (-g)) : ℝ) ≤ (max r (rexp (-g))) := ((And.left
                           (And.right q4)) :); (lt_irrefl _ (by linear_combination q2 + q3 + q5 : (0 : ℝ) < 0) :)
                         exact Classical.byContradiction q7)
  have hl : |log s| ≤ g := by
    exact abs_le.mpr ⟨(le_log_iff_exp_le hs).mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                      have q2 := @Cash.Rules.max_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) r (rexp (-g))
                                                      have q6 := fun (q1 : ¬rexp (-g) ≤ s) => have q3 : ((rexp (-g)) : ℝ) ≤ (max r (rexp (-g))) := ((And.left (And.right q2)) :);
                                                        have q4 : ((max r (rexp (-g))) : ℝ) < (rexp (-g)) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + q4 : (0 : ℝ) < 0) :)
                                                      exact Classical.byContradiction q6)),
      (log_le_iff_le_exp hs).mpr (by (set_option backward.isDefEq.respectTransparency false in
                                      let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                      let q4 := rexp (-g)
                                      have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (max r q4) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (max r q4)) q5
                                      let q7 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max r q4) 1 Cash.Proof.eps)
                                      have q8 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)) q7
                                      have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r) q6 q8
                                      have q11 := fun (q2 : max r q4 = r) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q9 q2
                                      have q14 := fun (q12 : max r q4 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ q7 _ (@Cash.Proof.normAtom ℝ _ q4) q6 (@Cash.Proof.aj ℝ _ _ q7)) q12
                                      have q15 := And.right (And.right (@Cash.Rules.max_rule ℝ q3 r q4))
                                      have q17 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 r) q17
                                      have q19 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp g) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
                                      have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp g)) q18 q19
                                      have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 he
                                      have q22 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp g) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp g)) q22
                                      have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (max r q4)) q23 (@Cash.Proof.aj ℝ _ _ _)
                                      have q27 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q28 := Cash.Proof.both _ _ _ _ _ _ _ q22 q27 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                      have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                      have q34 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps))
                                      have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 g) q33 q34
                                      have q36 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q35 hg
                                      have q37 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 g) q37
                                      have q39 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                      have q41 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre g 1 Cash.Proof.eps)
                                      have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q41 rfl
                                      have q45 := fun (q32 : ¬-g ≤ g) => have q40 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q38 q38 q39) (Cash.Proof.negLE _ _ _ q32) :);
                                        have q43 := (Cash.Proof.hmul _ _ _ _ _ q40 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q42 :); have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q36 q43 q37 :); (Cash.Proof.hfalse q44 :)
                                      have q46 := Iff.mpr (@exp_le_exp (-g) g) (Classical.byContradiction q45)
                                      have q47 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q4) q47
                                      have q49 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp g) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
                                      have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp g)) q48 q49
                                      have q51 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q50 q46
                                      have q55 := fun (q1 : ¬s ≤ rexp g) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 (Cash.Proof.negLE _ _ _ q1) :); have q30 := (fun (q16 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                        (Cash.Proof.node q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)))) => have q26 := (Cash.Proof.hadd _ _ _ _ _ q25 q16 (@Cash.Proof.both ℝ _ _ _ q7 _ _ _ _ q5 (@Cash.Proof.aj ℝ _ _ _)
                                        (@Cash.Proof.azl ℝ _ _)) :); have q29 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q26 q28 :); (Cash.Proof.hfalse q29 :) :); have q54 := (fun (q31 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                        (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) q7)) => have q52 := (Cash.Proof.hadd _ _ _ _ _ q31 q25 (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                                        (@Cash.Proof.left1 ℝ _ _ q7 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q53 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q51 q52
                                        (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q22 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q53 :) :); (Or.elim (Or.imp q11 q14 q15) q30 q54 :)
                                      exact Classical.byContradiction q55))⟩
  refine (pow_le_pow_left₀ hr (show r ≤ s by (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := @Cash.Rules.max_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) r (rexp (-g))
                                              have q6 := fun (q1 : ¬r ≤ s) => have q3 : (r : ℝ) ≤ (max r (rexp (-g))) := ((And.left q2) :); have q4 : ((max r (rexp (-g))) : ℝ) < r := ((not_le.mp q1) :);
                                                (lt_irrefl _ (by linear_combination q3 + q4 : (0 : ℝ) < 0) :)
                                              exact Classical.byContradiction q6)) _).trans ?_
  nth_rw 1 [← exp_log hs, ← exp_nat_mul]
  apply exp_le_exp.mpr
  have sh : s^2 ≤ r^2 + exp (-g) := by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := rexp (-g)
                                        let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                        let q5 := max r q2
                                        let q6 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                        let q7 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                        let q8 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                        let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                        let q10 := Cash.Proof.node q7 q9
                                        have q11 := And.left (And.right (@Cash.Rules.max_rule ℝ q4 r q2))
                                        have q12 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q12
                                        let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                        let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                        have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) q13 (@Cash.Proof.aj ℝ q4 q14 q15)
                                        have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 q11
                                        have q18 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ instIsOrderedAddMonoid
                                        have q19 := Iff.mpr (@exp_le_one_iff (-g)) (Iff.mpr (@neg_nonpos _ _ _ q18 g) hg)
                                        have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q2 _ q15 _ (@Cash.Proof.normOne ℝ _) q13 (@Cash.Proof.aj ℝ _ _ q15)) q19
                                        have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                        have q22 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q6)
                                        have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q22 rfl
                                        let q24 := Cash.Proof.pre q2 1 q6
                                        let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
                                        have q26 := Cash.Proof.mulR _ _ _ _ _ _ q21 q23 (@Cash.Proof.aj ℝ q4 q14 q25)
                                        have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                        have q28 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                        have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                        have q30 := Cash.Proof.mulR _ _ _ _ _ _ q27 q29 (@Cash.Proof.ajs ℝ _ q15 _)
                                        have q31 := Cash.Proof.mulL _ _ _ _ _ _ q26 q30 (@Cash.Proof.both ℝ _ q14 q25 _ q15 _ _ _ (@Cash.Proof.ajs ℝ _ q14 _) (@Cash.Proof.aj ℝ _ q25 q15) (@Cash.Proof.aj ℝ _ _ _))
                                        have q32 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 r)
                                        have q33 := Cash.Proof.preB r _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                        have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                        let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 2 Cash.Proof.eps)
                                        have q36 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q32 q34) (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.ajs ℝ q4 q35 q9)
                                        have q37 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre r 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q38 := Cash.Proof.both _ _ _ _ _ _ _ q12 q37 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q39 := @Cash.Proof.normNeg ℝ _ (r ^ 2 + q2 :) (Cash.Proof.node q9 q35) (Cash.Proof.node q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 2 Cash.Proof.eps))) q36 q38
                                        have q40 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 q5)
                                        have q41 := Cash.Proof.preB q5 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                        have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                                        let q43 := Cash.Proof.pre q5 2 Cash.Proof.eps
                                        let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                                        have q45 := @Cash.Proof.aj ℝ q4 q44 (Cash.Proof.node q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 2 Cash.Proof.eps)))
                                        have q46 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q40 q42) q39 q45
                                        have q48 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
                                        have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q48 rfl
                                        let q50 := Cash.Proof.pre q2 2 Cash.Proof.eps
                                        let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
                                        have q52 := Cash.Proof.mulR _ _ _ _ _ _ q49 q29 (@Cash.Proof.ajs ℝ q4 q25 q51)
                                        have q53 := Cash.Proof.mulR _ _ _ _ _ _ q42 q23 (@Cash.Proof.aj ℝ q4 q44 q25)
                                        have q54 := @Cash.Proof.aLeaf ℝ q4 q24 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                        let q55 := Cash.Proof.leaf ⟨0, 2, 0⟩ q24
                                        have q56 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q44 q51) q55
                                        have q57 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q44 q51) q54 q56
                                        have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q24) (@Eq.refl Bool true)
                                        have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q43) rfl
                                        have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q50) rfl
                                        have q62 := Cash.Proof.mulL _ _ _ _ _ _ q60 q61 (@Cash.Proof.aj ℝ _ _ _)
                                        let q63 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
                                        let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
                                        let q65 := Cash.Proof.leaf ⟨2, 0, 0⟩ q24
                                        have q66 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q63 q64) q65
                                        have q68 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q69 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) q68 (@Cash.Proof.azr ℝ q4 q14)
                                        have q70 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q69 hs
                                        have q71 := @Cash.Proof.aLeaf ℝ q4 q24 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let q72 := Cash.Proof.node q64 q14
                                        have q73 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q64 q14) (@Cash.Proof.aj ℝ q4 q63 q72)
                                        let q74 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                                        have q75 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q63 q72) q74
                                        have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                        have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                        have q80 := Cash.Proof.mulL _ _ _ _ _ _ q78 q79 (@Cash.Proof.aj ℝ _ _ _)
                                        have q82 := @Cash.Proof.ajs ℝ q4 q35 (Cash.Proof.leaf ⟨2, 0, 0⟩ q8)
                                        let q83 := Cash.Proof.leaf ⟨0, 2, 0⟩ q6
                                        have q84 := @Cash.Proof.aj ℝ q4 q83 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q8) q35)
                                        have q86 := @Cash.Proof.aLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q87 := @Cash.Proof.left1 ℝ _ q64 q14 q83 q7 (Cash.Proof.node q64 q7) q86 (@Cash.Proof.aj ℝ q4 q64 q7)
                                        have q88 := @Cash.Proof.aLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q89 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre r 2 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q90 := Cash.Proof.both _ _ _ _ _ _ _ q88 q89 (@Cash.Proof.azr ℝ q4 q9)
                                        have q91 := Cash.Proof.left1 _ _ _ _ _ q90 (@Cash.Proof.aj ℝ q4 q74 q9)
                                        have q92 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q64 q7) (Cash.Proof.node q74 q9)
                                        have q97 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q68 (@Cash.Proof.azr ℝ q4 q9)
                                        have q98 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q97 (exp_pos (-g))
                                        have q99 := Cash.Proof.preR r _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q6)
                                        have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q99 rfl
                                        let q101 := Cash.Proof.pre r 1 q6
                                        let q102 := Cash.Proof.leaf ⟨0, 1, 0⟩ q101
                                        have q103 := Cash.Proof.mulR _ _ _ _ _ _ q42 q100 (@Cash.Proof.aj ℝ q4 q44 q102)
                                        have q104 := Cash.Proof.preL r _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
                                        have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q104 rfl
                                        have q106 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                        let q107 := Cash.Proof.pre r 1 Cash.Proof.eps
                                        have q108 := @Cash.Proof.mulR ℝ _ q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q107) (Cash.Proof.leaf ⟨0, 1, 0⟩ q107) q102 q35 (Cash.Proof.node q35 q102) q105 q106 (@Cash.Proof.ajs ℝ q4 q102 q35)
                                        have q109 := @Cash.Proof.aLeaf ℝ q4 q101 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                        let q110 := Cash.Proof.leaf ⟨0, 2, 0⟩ q101
                                        have q111 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q44 q35) q110
                                        have q112 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q44 q35) q109 q111
                                        have q113 := Cash.Proof.hsq _ _ (Cash.Proof.mulL _ _ _ _ _ _ q103 q108 q112)
                                        have q114 := @Cash.Proof.aLeaf ℝ q4 q43 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q115 := @Cash.Proof.left1 ℝ _ q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 2 Cash.Proof.eps)) q35 Cash.Proof.z q15 q89 (@Cash.Proof.azr ℝ q4 q15)
                                        let q116 := Cash.Proof.leaf ⟨2, 0, 0⟩ q43
                                        have q117 := Cash.Proof.both _ _ _ _ _ _ _ q114 q115 (@Cash.Proof.aj ℝ q4 q116 q15)
                                        have q118 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q116 q15) q110
                                        have q120 := @Cash.Proof.cLeaf ℝ q4 q107 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q121 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 r) q120
                                        have q122 := @Cash.Proof.aj ℝ q4 q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q107)
                                        have q123 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) q121 q122
                                        have q124 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q123 (And.left (@Cash.Rules.max_rule ℝ q4 r q2))
                                        have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q107) rfl
                                        have q126 := Cash.Proof.preL r _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q8)
                                        have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q126 rfl
                                        have q128 := Cash.Proof.mulR _ _ _ _ _ _ q125 q127 (@Cash.Proof.ajs ℝ _ _ _)
                                        have q129 := Cash.Proof.mulL _ _ _ _ _ _ q26 q128 (@Cash.Proof.aj ℝ _ _ _)
                                        have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                        have q131 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q24) rfl
                                        let q132 := Cash.Proof.leaf ⟨2, 0, 0⟩ q6
                                        have q133 := Cash.Proof.mulL _ _ _ _ _ _ q130 q131 (@Cash.Proof.aj ℝ q4 q132 q55)
                                        let q134 := Cash.Proof.pre r 1 q8
                                        have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q134) rfl
                                        have q136 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q107) rfl
                                        have q137 := Cash.Proof.mulL _ _ _ _ _ _ q135 q136 (@Cash.Proof.aj ℝ _ _ _)
                                        have q138 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q132 q55) (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q134) (Cash.Proof.leaf ⟨0, 2, 0⟩ q107))
                                        have q139 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q124 q20 q129) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q133 q137 q138)
                                        have q142 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q143 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) q142
                                        have q144 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q107) q7
                                        have q145 := @Cash.Proof.normSub ℝ _ r q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q107) q7 (Cash.Proof.node q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q107)) (@Cash.Proof.normAtom ℝ q4 r) q143 q144
                                        have q147 := fun (q141 : max r q2 = r) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q145 q141
                                        have q149 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q143 (@Cash.Proof.ajs ℝ q4 q9 q7)
                                        have q151 := fun (q148 : max r q2 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q149 q148
                                        have q152 := And.right (And.right (@Cash.Rules.max_rule ℝ q4 r q2))
                                        have q156 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                        have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q107) rfl
                                        have q160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q43) rfl
                                        have q161 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q24) rfl
                                        let q162 := Cash.Proof.leaf ⟨0, 2, 0⟩ q43
                                        have q163 := Cash.Proof.mulL _ _ _ _ _ _ q160 q161 (@Cash.Proof.aj ℝ q4 q162 q65)
                                        have q164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q134) rfl
                                        have q165 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q101) (@Eq.refl Bool true)
                                        let q166 := Cash.Proof.leaf ⟨0, 2, 0⟩ q134
                                        let q167 := Cash.Proof.leaf ⟨2, 0, 0⟩ q101
                                        have q168 := Cash.Proof.mulL _ _ _ _ _ _ q164 q165 (@Cash.Proof.aj ℝ q4 q166 q167)
                                        have q169 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q162 q65) (Cash.Proof.node q166 q167)
                                        have q171 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q107) rfl
                                        have q172 := @Cash.Proof.aj ℝ q4 q83 (Cash.Proof.leaf ⟨2, 0, 0⟩ q107)
                                        let q174 := Cash.Proof.node q162 q83
                                        have q175 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q162 q83) (@Cash.Proof.aj ℝ q4 q174 q65)
                                        have q176 := @Cash.Proof.aj ℝ q4 q167 (Cash.Proof.leaf ⟨2, 0, 0⟩ q107)
                                        let q177 := Cash.Proof.node q167 (Cash.Proof.leaf ⟨2, 0, 0⟩ q107)
                                        have q178 := Cash.Proof.left1 _ _ _ _ _ q176 (@Cash.Proof.aj ℝ q4 q166 q177)
                                        have q179 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q174 q65) (Cash.Proof.node q166 q177)
                                        have q181 := @Cash.Proof.cLeaf ℝ q4 q43 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                        have q182 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                        have q183 := Cash.Proof.both _ _ _ _ _ _ _ q181 q182 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q184 := @Cash.Proof.cLeaf ℝ q4 q24 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q185 := @Cash.Proof.left0 ℝ _ q55 q15 q65 Cash.Proof.z q15 q184 (@Cash.Proof.azl ℝ q4 q15)
                                        have q186 := @Cash.Proof.both ℝ _ (Cash.Proof.node q116 q132) (Cash.Proof.node q55 q15) q174 q65 Cash.Proof.z q15 q15 q183 q185 (@Cash.Proof.azl ℝ q4 q15)
                                        have q187 := @Cash.Proof.cLeaf ℝ q4 q134 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                        have q188 := @Cash.Proof.cLeaf ℝ q4 q101 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q189 := @Cash.Proof.cLeaf ℝ q4 q107 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q190 := @Cash.Proof.both ℝ _ q110 (Cash.Proof.leaf ⟨0, 2, 0⟩ q107) q167 (Cash.Proof.leaf ⟨2, 0, 0⟩ q107) Cash.Proof.z Cash.Proof.z Cash.Proof.z q188 q189 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q191 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ q134) (Cash.Proof.node q110 (Cash.Proof.leaf ⟨0, 2, 0⟩ q107)) q166 q177 Cash.Proof.z Cash.Proof.z Cash.Proof.z q187 q190
                                          (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q192 := Cash.Proof.both _ _ _ _ _ _ _ q186 q191 (@Cash.Proof.azr ℝ q4 q15)
                                        have q197 := fun (q1 : (¬s ^ 2 ≤ r ^ 2 + q2 :)) => have q47 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q46 (Cash.Proof.negLE _ _ _ q1) :); have q95 := (fun
                                          (q3 : Cash.Proof.Holds Cash.Proof.Kind.ge q10) => have q58 := (Cash.Proof.heqMul _ _ _ (@Cash.Proof.heq ℝ _ _ q10 q17 q3 (@Cash.Proof.both ℝ _ q14 q15 q7 q9 _ _ _ (@Cash.Proof.cLeaf ℝ _ q6 _ _ rfl)
                                          (@Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))) (Cash.Proof.mulL _ _ _ _ _ _ q53 q52 q57) :); have q67 := (Cash.Proof.heqMul _ _ _ q58
                                          (Cash.Proof.mulL _ _ _ _ _ _ q62 q59 q66) :); have q76 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q67 (Cash.Proof.hmul _ _ _ _ _ q70 q20 q26) (Cash.Proof.both _ _ _ _ _ _ _ q73 q71 q75) :);
                                          have q77 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q47 q76 (@Cash.Proof.both ℝ _ q44 _ _ q74 q72 _ _ (@Cash.Proof.right0 ℝ _ q63 q72 q44 _ q72 (@Cash.Proof.cLeaf ℝ _ q43 _ _
                                          (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q72)) (@Cash.Proof.ajs ℝ _ _ q74) (@Cash.Proof.aj ℝ _ q72 _)) :); have q81 := (Cash.Proof.hmul _ _ _ _ _ q3 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q80 :);
                                          have q85 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hsq _ _ q34) q81 (Cash.Proof.right1 _ _ _ _ _ q82 q84) :);
                                          have q93 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q77 q85 (Cash.Proof.both _ _ _ _ _ _ _ q87 q91 q92) :);
                                          have q94 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q17 q20 q31) q93 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q51 q14 q64 q7 _ _ _
                                          (@Cash.Proof.cLeaf ℝ _ q50 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q6 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q25 q15 q74 q9 _ _ _
                                          (@Cash.Proof.cLeaf ℝ _ q24 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q8 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :);
                                          (Cash.Proof.hfalse q94 :) :); have q119 := (Cash.Proof.hadd _ _ _ _ _ q47 q113 (Cash.Proof.right0 _ _ _ _ _ q117 q118) :);
                                          have q140 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q119 q139 (@Cash.Proof.both ℝ _ _ q110 _ _ _ _ _ (@Cash.Proof.both ℝ _ q116 q15 q132 q55 _ _ _
                                          (@Cash.Proof.aj ℝ _ q116 q132) (@Cash.Proof.ajs ℝ _ q15 q55) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.right1 ℝ _ _ _ q110 _ _ (@Cash.Proof.aj ℝ _ q110 _) (@Cash.Proof.aj ℝ _ _ _))
                                          (@Cash.Proof.aj ℝ _ _ _)) :); have q195 := (fun (q96 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q14 q15)) => have q155 := (fun (q153 : Cash.Proof.Holds Cash.Proof.Kind.eq q10) =>
                                          Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q10 _ _ q153 q96 (@Cash.Proof.both ℝ _ q7 q9 q14 q15 _ _ _ (@Cash.Proof.cLeaf ℝ _ q6 _ _ (@Eq.refl Bool true)) q12
                                          (@Cash.Proof.azl ℝ q4 Cash.Proof.z))) :); have q158 := (Cash.Proof.heqMul _ _ _ (Or.resolve_right (Or.imp q147 q151 q152) q155) (Cash.Proof.mulL _ _ _ _ _ _ q156 q157 q122) :);
                                          have q159 := (Cash.Proof.heqMul _ _ _ q158 (@Cash.Proof.mulL ℝ _ q14 _ _ _ _ _ q53 (@Cash.Proof.mulR ℝ _ q14 q15 _ q102 _ _ q105 q127 (@Cash.Proof.ajs ℝ _ q102 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                          have q170 := (Cash.Proof.heqMul _ _ _ q159 (Cash.Proof.mulL _ _ _ _ _ _ q163 q168 q169) :); have q173 := (Cash.Proof.heqMul _ _ _ (Or.resolve_right (Or.imp q147 q151 q152) q155)
                                          (Cash.Proof.mulL _ _ _ _ _ _ q78 q171 q172) :); have q180 := (Cash.Proof.hadd _ _ _ _ _ q170 q173 (Cash.Proof.both _ _ _ _ _ _ _ q175 q178 q179) :);
                                          have q193 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q140 q180 q192 :); have q194 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q98 q193 q12 :); (Cash.Proof.hfalse q194 :) :);
                                          (Or.elim (@Cash.Proof.branchWeak ℝ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))) q95 q195 :)
                                        exact Classical.byContradiction q197)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := rexp (-g)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := G t g m + t * (r ^ 2 + q2) / 2
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q6 := rexp (log s)
   let q7 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q6) q8
   have q10 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 s) q9 q10
   have q12 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.eq _ _ _ q11 (exp_log hs)
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
   have q14 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre s 1 Cash.Proof.eps)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q14 rfl
   have q16 := Cash.Proof.mulL _ _ _ _ _ _ q13 q15 (@Cash.Proof.aj ℝ _ _ _)
   have q17 := Cash.Proof.preB q6 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
   have q19 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre s 1 Cash.Proof.eps)
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q6 _ _ _ 1 q19) rfl
   have q21 := Cash.Proof.mulR _ _ _ _ _ _ q18 q20 (@Cash.Proof.ajs ℝ _ _ _)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q6 _ _ _ 1 q14) rfl
   have q23 := Cash.Proof.preB s _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q23 rfl
   have q25 := Cash.Proof.mulR _ _ _ _ _ _ q22 q24 (@Cash.Proof.aj ℝ _ _ _)
   let q26 := Cash.Proof.pre q6 1 (Cash.Proof.pre s 1 Cash.Proof.eps)
   have q27 := @Cash.Proof.aLeaf ℝ q5 q26 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q28 := Cash.Proof.pre q6 2 Cash.Proof.eps
   let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
   let q30 := Cash.Proof.pre s 2 Cash.Proof.eps
   let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
   let q32 := Cash.Proof.leaf ⟨0, 2, 0⟩ q26
   let q33 := Cash.Proof.node q29 q31
   have q34 := Cash.Proof.both _ _ _ _ _ _ _ q27 (@Cash.Proof.aj ℝ q5 q29 q31) (@Cash.Proof.aj ℝ q5 q32 q33)
   have q35 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q12 q16) (Cash.Proof.mulL _ _ _ _ _ _ q21 q25 q34)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q26) rfl
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q28) rfl
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q30) rfl
   have q39 := Cash.Proof.mulL _ _ _ _ _ _ q37 q38 (@Cash.Proof.aj ℝ _ _ _)
   have q40 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ q26) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q28) (Cash.Proof.leaf ⟨0, 1, 0⟩ q30))
   have q41 := Cash.Proof.heqMul _ _ _ q35 (Cash.Proof.mulL _ _ _ _ _ _ q36 q39 q40)
   have q43 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q43
   let q45 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)
   have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q44 (@Cash.Proof.azl ℝ q5 q45)
   have q48 := fun (q42 : t = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q46 q42
   let q50 := Cash.Proof.pre t⁻¹ 1 Cash.Proof.eps
   have q51 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q50)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
   have q53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) (@Cash.Proof.normAtom ℝ q5 (t⁻¹)) q52
   have q54 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre t 1 q50) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q53 q54) (@Cash.Proof.aj ℝ _ _ _)
   have q57 := fun (q49 : t * t⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q55 q49
   have q58 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 t))
   have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q61 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
   have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q60 q61
   have q63 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q62 ht
   have q64 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q66 := fun (q59 : Cash.Proof.Holds Cash.Proof.Kind.eq q45) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q59 q63 q64)
   have q67 := Or.resolve_left (Or.imp q48 q57 (And.right (And.right q58))) q66
   let q68 := gauge g (Nat.cast m / t)
   have q69 := Cash.Proof.preR q68 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q50)
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 q69) (@Eq.refl Bool true)
   let q71 := Cash.Proof.pre q68 1 Cash.Proof.eps
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q71) (@Eq.refl Bool true)
   let q73 := Cash.Proof.pre t 1 (Cash.Proof.pre q68 1 q50)
   have q74 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q71) (Cash.Proof.leaf ⟨0, 1, 0⟩ q73)
   have q75 := Cash.Proof.heqMul _ _ _ q67 (Cash.Proof.mulL _ _ _ _ _ _ q72 q70 q74)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q73) (@Eq.refl Bool true)
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q71) (@Eq.refl Bool true)
   let q78 := Cash.Proof.leaf ⟨2, 0, 0⟩ q73
   have q79 := @Cash.Proof.aj ℝ q5 q78 (Cash.Proof.leaf ⟨0, 2, 0⟩ q71)
   have q80 := Cash.Proof.heqMul _ _ _ q75 (Cash.Proof.mulL _ _ _ _ _ _ q76 q77 q79)
   let q81 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q81) rfl
   have q83 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q50)
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 q83) (@Eq.refl Bool true)
   let q85 := Cash.Proof.pre t 1 (Cash.Proof.pre q2 1 q50)
   let q86 := Cash.Proof.leaf ⟨0, 1, 0⟩ q85
   have q87 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q81) q86
   have q88 := Cash.Proof.heqMul _ _ _ q67 (Cash.Proof.mulL _ _ _ _ _ _ q82 q84 q87)
   have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q85) (@Eq.refl Bool true)
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q81) rfl
   let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q85
   have q92 := @Cash.Proof.aj ℝ q5 q91 (Cash.Proof.leaf ⟨0, 1, 0⟩ q81)
   have q93 := Cash.Proof.heqMul _ _ _ q88 (Cash.Proof.mulL _ _ _ _ _ _ q89 q90 q92)
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q6 _ _ _ 1 q19) rfl
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q23 rfl
   have q96 := Cash.Proof.mulL _ _ _ _ _ _ q94 q95 (@Cash.Proof.aj ℝ _ _ _)
   have q97 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q12 q16) q96
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q26) rfl
   have q99 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q30) rfl
   have q100 := @Cash.Proof.aj ℝ q5 q32 (Cash.Proof.leaf ⟨2, 0, 0⟩ q30)
   have q101 := Cash.Proof.heqMul _ _ _ q97 (Cash.Proof.mulL _ _ _ _ _ _ q98 q99 q100)
   have q102 := Cash.Proof.hadd _ _ _ _ _ q93 q101 (@Cash.Proof.ajs ℝ _ _ _)
   have q103 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q5 r)
   have q104 := Cash.Proof.preB r _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
   have q106 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q103 q105) (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.aj ℝ _ _ _)
   have q107 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q5 s)
   have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
   have q109 := @Cash.Proof.cLeaf ℝ q5 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q110 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q107 q108) q109
   have q111 := Cash.Proof.normSub _ _ _ _ _ q106 q110 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q112 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q111 sh
   let q113 := Cash.Proof.pre r 2 Cash.Proof.eps
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q113) rfl
   have q115 := Cash.Proof.preR r _ _ _ 2 (@Cash.Proof.epsR ℝ q5 q50)
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 q115) rfl
   let q117 := Cash.Proof.pre t 1 (Cash.Proof.pre r 2 q50)
   let q118 := Cash.Proof.leaf ⟨0, 1, 0⟩ q117
   have q119 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q113) q118
   have q120 := Cash.Proof.heqMul _ _ _ q67 (Cash.Proof.mulL _ _ _ _ _ _ q114 q116 q119)
   have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q113) rfl
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q117) (@Eq.refl Bool true)
   let q123 := Cash.Proof.leaf ⟨1, 0, 0⟩ q117
   have q124 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q113) q123
   have q125 := Cash.Proof.heqMul _ _ _ q120 (Cash.Proof.mulL _ _ _ _ _ _ q121 q122 q124)
   have q126 := Cash.Proof.hadd _ _ _ _ _ q112 q125 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ q123 _ _ _ (@Cash.Proof.cLeaf ℝ _ q113 _ _ (@Eq.refl Bool true)) (@Cash.Proof.ajs ℝ _ _ q123) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   have q127 := @Cash.Proof.aLeaf ℝ q5 q30 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q128 := Cash.Proof.node q123 q32
   have q129 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q32 q123) q127 (@Cash.Proof.aj ℝ q5 q128 q31)
   have q130 := @Cash.Proof.cLeaf ℝ q5 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q131 := @Cash.Proof.left1 ℝ _ q91 (Cash.Proof.leaf ⟨0, 1, 0⟩ q81) (Cash.Proof.leaf ⟨1, 0, 0⟩ q81) Cash.Proof.z q91 q130 (@Cash.Proof.azr ℝ q5 q91)
   have q132 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q128 q31) q91
   have q133 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q102 q126 (Cash.Proof.both _ _ _ _ _ _ _ q129 q131 q132)
   have q134 := Cash.Proof.preL (Nat.cast m) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q50)
   have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q134 rfl
   have q136 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast m)) (@Cash.Proof.normAtom ℝ q5 (t⁻¹)) q135
   have q137 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (Nat.cast m) t) q136
   have q138 := Cash.Proof.preR (log s) _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q50)
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast m) _ _ _ 1 q138) rfl
   have q140 := Cash.Proof.normMul _ _ _ _ _ q137 (@Cash.Proof.normAtom ℝ q5 (log s)) q139
   have q141 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q142 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q141
   have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q28) rfl
   have q144 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.powDouble ℝ _ q6 1 _ q29 (@Cash.Proof.normPowOne ℝ _ q6 _ (@Cash.Proof.normAtom ℝ q5 q6)) q18) q142 q143
   have q145 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (q6 ^ 2 :) 2) q144
   have q146 := @Cash.Proof.cLeaf ℝ q5 q28 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q147 := Cash.Proof.normSub _ _ _ _ _ q140 (Cash.Proof.normNeg _ _ _ q145 q146) (@Cash.Proof.aj ℝ _ _ _)
   have q148 := @Cash.Proof.cLeaf ℝ q5 q28 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   let q149 := Cash.Proof.pre (Nat.cast m) 1 (Cash.Proof.pre (log s) 1 q50)
   have q150 := @Cash.Proof.cLeaf ℝ q5 q149 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q151 := Cash.Proof.both _ _ _ _ _ _ _ q150 q148 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q152 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q68) (Cash.Proof.normNeg _ _ _ q147 q151) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q153 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q152 (le_gauge (Nat.cast m / t) hl)
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q149) (@Eq.refl Bool true)
   have q155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q28) rfl
   have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q71) rfl
   let q157 := Cash.Proof.leaf ⟨2, 0, 0⟩ q71
   have q158 := Cash.Proof.mulL _ _ _ _ _ _ q155 q156 (@Cash.Proof.aj ℝ q5 q29 q157)
   let q159 := Cash.Proof.leaf ⟨0, 2, 0⟩ q149
   have q160 := @Cash.Proof.aj ℝ q5 q159 (Cash.Proof.node q29 q157)
   have q161 := Cash.Proof.hmul _ _ _ _ _ q153 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q154 q158 q160)
   let q162 := Cash.Proof.node q128 q33
   have q163 := @Cash.Proof.left1 ℝ _ q128 q31 q29 q33 q162 (@Cash.Proof.ajs ℝ q5 q31 q29) (@Cash.Proof.aj ℝ q5 q128 q33)
   have q164 := Cash.Proof.right0 _ _ _ _ _ q163 (@Cash.Proof.aj ℝ q5 q162 q157)
   let q165 := Cash.Proof.node q162 q157
   have q166 := Cash.Proof.right1 _ _ _ _ _ q164 (@Cash.Proof.aj ℝ q5 q159 q165)
   have q167 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q159 q165) q91
   have q168 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q133 q161 (Cash.Proof.left0 _ _ _ _ _ q166 q167)
   have q169 := @Cash.Proof.cLeaf ℝ q5 q71 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q170 := @Cash.Proof.right1 ℝ _ q162 q157 (Cash.Proof.leaf ⟨0, 2, 0⟩ q71) Cash.Proof.z q162 q169 (@Cash.Proof.azr ℝ q5 q162)
   let q171 := Cash.Proof.node q78 q159
   have q172 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q78 q159) q170 (@Cash.Proof.aj ℝ q5 q171 q162)
   have q173 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q171 q162) q91
   have q174 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q80 q168 (Cash.Proof.right0 _ _ _ _ _ q172 q173)
   have q175 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (log s) 1 Cash.Proof.eps)
   have q176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast m) _ _ _ 1 q175) rfl
   have q177 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast m)) (@Cash.Proof.normAtom ℝ q5 (log s)) q176
   have q178 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q113)
   have q179 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q178 rfl
   have q180 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q81)
   have q181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q180 rfl
   have q182 := Cash.Proof.mulR _ _ _ _ _ _ q179 q181 (@Cash.Proof.ajs ℝ _ _ _)
   have q183 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q106 q182
   let q184 := Cash.Proof.pre t 1 q81
   have q185 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q184) rfl
   let q186 := Cash.Proof.pre t 1 q113
   have q187 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q186) rfl
   have q188 := Cash.Proof.mulL _ _ _ _ _ _ q185 q187 (@Cash.Proof.aj ℝ _ _ _)
   have q189 := Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) (Cash.Proof.normMul _ _ _ _ _ q183 q142 q188)
   have q190 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q71)
   have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q190 rfl
   have q192 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) (@Cash.Proof.normAtom ℝ q5 q68) q191
   let q193 := Cash.Proof.pre t 1 q71
   let q194 := Cash.Proof.leaf ⟨1, 0, 0⟩ q193
   have q195 := @Cash.Proof.aj ℝ q5 q194 (Cash.Proof.leaf ⟨1, 0, 1⟩ q186)
   have q196 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ q184) (Cash.Proof.node q194 (Cash.Proof.leaf ⟨1, 0, 1⟩ q186))
   have q197 := Cash.Proof.normAdd _ _ _ _ _ q192 q189 (Cash.Proof.right1 _ _ _ _ _ q195 q196)
   have q198 := @Cash.Proof.cLeaf ℝ q5 q184 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q199 := @Cash.Proof.cLeaf ℝ q5 q193 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q200 := @Cash.Proof.cLeaf ℝ q5 q186 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q201 := @Cash.Proof.both ℝ _ q194 (Cash.Proof.leaf ⟨1, 0, 1⟩ q186) (Cash.Proof.leaf ⟨0, 1, 0⟩ q193) (Cash.Proof.leaf ⟨0, 1, 1⟩ q186) Cash.Proof.z Cash.Proof.z Cash.Proof.z q199 q200 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q202 := Cash.Proof.both _ _ _ _ _ _ _ q198 q201 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q203 := Cash.Proof.normSub _ _ _ _ _ q177 (Cash.Proof.normNeg q4 _ _ q197 q202) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q205 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q184) rfl
   have q206 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q186) rfl
   have q207 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Nat.cast m) 1 (Cash.Proof.pre (log s) 1 Cash.Proof.eps))
   have q208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q207 rfl
   have q209 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q193) (@Eq.refl Bool true)
   let q210 := Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 (Cash.Proof.pre (log s) 1 Cash.Proof.eps))
   let q211 := Cash.Proof.leaf ⟨0, 2, 0⟩ q193
   have q212 := Cash.Proof.mulL _ _ _ _ _ _ q208 q209 (@Cash.Proof.aj ℝ q5 q210 q211)
   have q213 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q210 q211) (Cash.Proof.leaf ⟨0, 1, 0⟩ q186)
   have q214 := Cash.Proof.mulL _ _ _ _ _ _ q205 (Cash.Proof.mulL _ _ _ _ _ _ q212 q206 q213) (@Cash.Proof.aj ℝ _ _ _)
   have q217 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q218 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q50)
   have q219 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (t⁻¹)) q217 q218
   have q221 := fun (q216 : 0 < t⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q219 q216
   have q224 := fun (q222 : t ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q46 q222
   have q227 := fun (q225 : Cash.Proof.Holds Cash.Proof.Kind.ge q45) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q225 q63 q64)
   have q228 := Or.resolve_right (Or.imp q221 q224 (And.left q58)) q227
   have q229 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q50)
   have q230 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 q229) (@Eq.refl Bool true)
   have q231 := Cash.Proof.preL (log s) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q50)
   have q232 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (Nat.cast m) _ _ _ 1 q231) rfl
   have q233 := Cash.Proof.preL q68 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q50)
   have q234 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preL t _ _ _ 1 q233) (@Eq.refl Bool true)
   let q235 := Cash.Proof.leaf ⟨2, 0, 0⟩ q149
   let q236 := Cash.Proof.leaf ⟨0, 2, 0⟩ q73
   have q237 := Cash.Proof.mulL _ _ _ _ _ _ q232 q234 (@Cash.Proof.ajs ℝ q5 q235 q236)
   have q238 := Cash.Proof.preL r _ _ _ 2 (@Cash.Proof.epsL ℝ q5 q50)
   have q239 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 q238) rfl
   let q240 := Cash.Proof.node q236 q235
   have q241 := Cash.Proof.mulL _ _ _ _ _ _ q237 q239 (@Cash.Proof.aj ℝ q5 q240 q118)
   have q242 := @Cash.Proof.ajs ℝ q5 q86 (Cash.Proof.node q240 q118)
   have q244 := @Cash.Proof.cLeaf ℝ q5 q73 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q245 := @Cash.Proof.cLeaf ℝ q5 q149 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q246 := @Cash.Proof.both ℝ _ q78 q159 q236 q235 Cash.Proof.z Cash.Proof.z Cash.Proof.z q244 q245 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q247 := @Cash.Proof.cLeaf ℝ q5 q117 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q248 := @Cash.Proof.left0 ℝ _ q123 q32 q118 Cash.Proof.z q32 q247 (@Cash.Proof.azl ℝ q5 q32)
   let q249 := Cash.Proof.node q32 q33
   have q250 := @Cash.Proof.left0 ℝ _ q128 q33 q118 q32 q249 q248 (@Cash.Proof.aj ℝ q5 q32 q33)
   have q251 := Cash.Proof.both _ _ _ _ _ _ _ q246 q250 (@Cash.Proof.azl ℝ q5 q249)
   have q252 := @Cash.Proof.cLeaf ℝ q5 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q253 := @Cash.Proof.both ℝ _ (Cash.Proof.node q171 q162) q91 (Cash.Proof.node q240 q118) q86 q249 Cash.Proof.z q249 q251 q252 (@Cash.Proof.azr ℝ q5 q249)
   have q256 := fun (q1 : ¬Nat.cast m * log s ≤ q4) => have q204 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q203 (Cash.Proof.negLE _ _ _ q1) :); have q215 := (Cash.Proof.hmul _ _ _ _ _ q204 (@Cash.Proof.hpos ℝ q5
     (⟨2, 0, 0⟩) rfl) q214 :); have q243 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q215 q228 (Cash.Proof.mulL _ _ _ _ _ _ q230 q241 q242) :); have q254 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q174 q243 q253 :);
     have q255 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q41 q254 (@Cash.Proof.both ℝ _ _ _ q32 q33 _ _ _ (@Cash.Proof.cLeaf ℝ _ q26 _ _ (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ _ _ q29 q31 _ _ _ (@Cash.Proof.cLeaf ℝ _ q28 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q30 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q255 :)
   exact Classical.byContradiction q256)

end OAI.NumberTheory.RankCircuits.GScan
