-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Moments
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Basic moment integrals. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta.Moments


open Real Set MeasureTheory

lemma pow (n m : ℕ) :
    Moment n (fun x : ℝ ↦ x^m) (((n:ℝ)+2)*((n:ℝ)+1)/(n+m+1)) where
  cont := by fun_prop
  val := by
    simp [← pow_add, integral_pow, div_eq_mul_inv]

lemma unit (n : ℕ) : Moment n (fun _ ↦ (1 : ℝ)) (n+2) := by
  simpa [mul_div_cancel_right₀ _ (show ((n : ℝ)+1) ≠ 0 by positivity)] using pow n 0

lemma linear (n : ℕ) : Moment n (fun x ↦ (x : ℝ)) (n+1) := by
  simpa using ((pow n 1).reval (b := (n:ℝ)+1) (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                              let q3 : ℝ := Nat.cast n + 1
                                                              let q4 : ℝ := Nat.cast n + 1 + 1
                                                              let q5 := (Nat.cast n + 2) * q3 / q4
                                                              let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                              have q8 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                              let q9 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
                                                              have q10 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q11 := Cash.Proof.both _ _ _ _ _ _ _ q8 q10 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                              have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _)
                                                                (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl) (@Cash.Proof.aj ℝ _ _ _))) q11
                                                              have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q12 (@Cash.Proof.azl ℝ _ _)
                                                              have q15 := fun (q6 : q4 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q13 q6
                                                              let q17 := Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps
                                                              have q18 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q17) (@Eq.refl Bool true)
                                                              have q19 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q17)
                                                              have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                                              let q21 := Cash.Proof.leaf ⟨2, 0, 0⟩ q17
                                                              let q22 := Cash.Proof.pre (Nat.cast n) 1 q17
                                                              have q23 := @Cash.Proof.aj ℝ q7 q21 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22)
                                                              have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ q7)
                                                                (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normOne ℝ q7) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl) (@Cash.Proof.aj ℝ _ _ _)))
                                                                (@Cash.Proof.normAtom ℝ _ _) (Cash.Proof.mulL _ _ _ _ _ _ q18 q20 q23)
                                                              have q25 := @Cash.Proof.cLeaf ℝ q7 q17 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                              have q26 := @Cash.Proof.cLeaf ℝ q7 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              let q27 := Cash.Proof.leaf ⟨0, 2, 0⟩ q17
                                                              have q28 := @Cash.Proof.both ℝ _ q21 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22) q27 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) Cash.Proof.z Cash.Proof.z Cash.Proof.z q25 q26
                                                                (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                              have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) (Cash.Proof.normNeg _ _ _ q24 q28) (@Cash.Proof.right0 ℝ _ q27 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q27)
                                                                (@Cash.Proof.aj ℝ _ _ _))
                                                              have q31 := fun (q16 : q4 * q4⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q29 q16
                                                              have q32 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 q4))
                                                              let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                                              have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                              let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                              have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast n)) q35 (@Cash.Proof.azr ℝ q7 q36)
                                                              have q38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q37 (@Cash.Rules.natNonneg ℝ q7 n)
                                                              have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q9) rfl
                                                              have q40 := Cash.Proof.hmul _ _ _ _ _ q38 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q39
                                                              have q41 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q9)
                                                              have q42 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl) q40 q41
                                                              have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                              have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q9) rfl
                                                              have q45 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q36
                                                              have q46 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q42 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q43 q44 q45)
                                                              have q47 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                              have q48 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q49 := Cash.Proof.both _ _ _ _ _ _ _ q47 q48 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                              have q51 := fun (q33 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q34)) =>
                                                                have q50 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q33 q46 q49 :); (Cash.Proof.hfalse q50 :)
                                                              have q52 := Or.resolve_left (Or.imp q15 q31 (And.right (And.right q32))) q51
                                                              have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q9) rfl
                                                              have q54 := Cash.Proof.preR (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q17)
                                                              have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q54 rfl
                                                              let q56 := Cash.Proof.leaf ⟨0, 2, 0⟩ q22
                                                              have q57 := Cash.Proof.mulL _ _ _ _ _ _ q53 q55 (@Cash.Proof.ajs ℝ q7 q36 q56)
                                                              have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                              have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q17) rfl
                                                              have q60 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q27
                                                              have q61 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q27) (Cash.Proof.node q56 q36)
                                                              have q62 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q58 q59 q60) q57 q61
                                                              have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q22) (@Eq.refl Bool true)
                                                              have q64 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 1 (@Cash.Proof.epsR ℝ q7 q17)
                                                              have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q64 rfl
                                                              let q66 := Cash.Proof.pre (Nat.cast n) 2 q17
                                                              let q67 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
                                                              have q68 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) q67
                                                              have q69 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q67
                                                              let q70 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q67
                                                              have q71 := Cash.Proof.left0 _ _ _ _ _ q69 (@Cash.Proof.aj ℝ q7 q70 q27)
                                                              have q72 := @Cash.Proof.aLeaf ℝ q7 q22 (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) rfl
                                                              let q73 := Cash.Proof.leaf ⟨0, 3, 0⟩ q22
                                                              have q74 := Cash.Proof.left0 _ _ _ _ _ q72 (@Cash.Proof.aj ℝ q7 q73 q36)
                                                              let q75 := Cash.Proof.node q70 q27
                                                              let q76 := Cash.Proof.node q73 q36
                                                              have q77 := Cash.Proof.both _ _ _ _ _ _ _ q71 q74 (@Cash.Proof.aj ℝ q7 q75 q76)
                                                              have q78 := Cash.Proof.mulL _ _ _ _ _ _ q62 (Cash.Proof.mulR _ _ _ _ _ _ q63 q65 q68) q77
                                                              have q80 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                              have q81 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q9) rfl
                                                              have q82 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q9)
                                                              have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q9) rfl
                                                              have q84 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                              have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
                                                              have q86 := @Cash.Proof.ajs ℝ q7 q36 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 2 Cash.Proof.eps))
                                                              have q87 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 2 Cash.Proof.eps))
                                                              have q88 := @Cash.Proof.aLeaf ℝ q7 q9 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                              have q89 := Cash.Proof.both _ _ _ _ _ _ _ q87 q88 (@Cash.Proof.aj ℝ _ _ _)
                                                              have q90 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q80 q81 q82) (Cash.Proof.mulR _ _ _ _ _ _ q83 q85 q86) q89
                                                              have q91 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q36 _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast n)) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ q36 _))
                                                                (@Cash.Proof.normAdd ℝ _ _ _ q36 _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast n)) (@Cash.Proof.normOne ℝ q7) (@Cash.Proof.ajs ℝ _ q36 _)) q90
                                                              have q92 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q19 rfl
                                                              have q93 := Cash.Proof.preL (Nat.cast n) _ _ _ 2 (@Cash.Proof.epsL ℝ q7 q17)
                                                              have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 rfl
                                                              let q95 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
                                                              have q96 := Cash.Proof.mulL _ _ _ _ _ _ q18 q94 (@Cash.Proof.ajs ℝ q7 q21 q95)
                                                              let q97 := Cash.Proof.leaf ⟨3, 0, 0⟩ q22
                                                              have q98 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q95 q21) q97
                                                              have q99 := Cash.Proof.normMul _ _ _ _ _ q91 (@Cash.Proof.normAtom ℝ _ _) (Cash.Proof.mulL _ _ _ _ _ _ q96 q92 q98)
                                                              have q100 := @Cash.Proof.cLeaf ℝ q7 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q101 := @Cash.Proof.both ℝ _ q95 q21 q67 q27 Cash.Proof.z Cash.Proof.z Cash.Proof.z q100 q25 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                              have q102 := @Cash.Proof.cLeaf ℝ q7 q22 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                                              have q103 := @Cash.Proof.both ℝ _ (Cash.Proof.node q95 q21) q97 (Cash.Proof.node q67 q27) q73 Cash.Proof.z Cash.Proof.z Cash.Proof.z q101 q102 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                              have q104 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ q4) q99) q103
                                                              have q105 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q36 _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast n)) (@Cash.Proof.normOne ℝ q7)
                                                                (@Cash.Proof.ajs ℝ _ q36 _)) q104 (@Cash.Proof.both ℝ _ _ q36 _ q73 q75 q76 _ (@Cash.Proof.right0 ℝ _ q67 q27 _ q70 q75 q69 (@Cash.Proof.aj ℝ q7 q70 q27))
                                                                (@Cash.Proof.ajs ℝ _ q36 q73) (@Cash.Proof.aj ℝ q7 q75 q76))
                                                              have q106 := fun (q79 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q3) => Cash.Proof.certify _ _ _ _ q105 q79
                                                              have q108 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q109 := Cash.Proof.both _ _ _ _ _ _ _ q108 q10 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                              have q110 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q36 _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast n)) (@Cash.Proof.normOne ℝ q7) (@Cash.Proof.ajs ℝ _ q36 _)) q109
                                                              have q111 := @Cash.Proof.ajs ℝ q7 q95 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                              let q112 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q95
                                                              have q113 := Cash.Proof.left0 _ _ _ _ _ q111 (@Cash.Proof.aj ℝ q7 q112 q21)
                                                              have q114 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q112 q21) (Cash.Proof.node q97 q34)
                                                              have q115 := Cash.Proof.both _ _ _ _ _ _ _ q113 (@Cash.Proof.aj ℝ q7 q97 q34) q114
                                                              have q116 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ q4) q99) q110 q115
                                                              have q117 := fun (q107 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q5) => Cash.Proof.certify _ _ _ _ q116 q107
                                                              have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                              have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q66) (@Eq.refl Bool true)
                                                              have q121 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q95
                                                              have q122 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q67 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                ⟨0, 1, 0⟩ Cash.Proof.eps) q95 q112 q119 q120 q121
                                                              have q123 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q17) rfl
                                                              have q124 := @Cash.Proof.mulL ℝ _ q70 q27 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q112 q21 (Cash.Proof.node q112 q21) q122 q123 (@Cash.Proof.aj ℝ q7 q112 q21)
                                                              have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q22) rfl
                                                              have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q9) rfl
                                                              have q127 := @Cash.Proof.mulL ℝ _ q73 q36 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q97 q34 (Cash.Proof.node q97 q34) q125 q126 (@Cash.Proof.aj ℝ q7 q97 q34)
                                                              have q128 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q52 q78) (Cash.Proof.mulL _ _ _ _ _ _ q124 q127 q114)
                                                              have q129 := @Cash.Proof.cLeaf ℝ q7 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q130 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q67 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q95 Cash.Proof.z Cash.Proof.z Cash.Proof.z q108 q129
                                                                (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                              have q131 := @Cash.Proof.cLeaf ℝ q7 q17 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                              have q132 := @Cash.Proof.both ℝ _ q70 q27 q112 q21 Cash.Proof.z Cash.Proof.z Cash.Proof.z q130 q131 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                              have q133 := @Cash.Proof.cLeaf ℝ q7 q22 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                              have q134 := @Cash.Proof.both ℝ _ q73 q36 q97 q34 Cash.Proof.z Cash.Proof.z Cash.Proof.z q133 q10 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                              have q135 := @Cash.Proof.both ℝ _ q75 q76 (Cash.Proof.node q112 q21) (Cash.Proof.node q97 q34) Cash.Proof.z Cash.Proof.z Cash.Proof.z q132 q134
                                                                (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                              have q137 := fun (q118 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q75 q76)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q118 q128 q135)
                                                              have q140 := fun (q1 : ¬q5 = q3) => have q138 := (Or.resolve_left (Or.imp q106 q117 (Cash.Proof.neCases _ _ _ q1)) q137 :); have q139 := (Cash.Proof.hadd _ _ _ _ _
                                                                (Cash.Proof.heqMul _ _ _ q52 q78) q138 q135 :); (Cash.Proof.hfalse q139 :)
                                                              exact Classical.byContradiction q140)))

lemma line (n : ℕ) : Moment n (fun x ↦ (1-x : ℝ)) 1 :=
  ((unit n).sub (linear n)).reval (by (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       let q3 : ℝ := Nat.cast n + 2 - (Nat.cast n + 1)
                                       let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                       have q6 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q7 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q8 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                       have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normNeg ℝ _ _ _ _
                                         (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                         (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))) (Cash.Proof.both _ _ _ _ _ _ _ q6 q7 q8)
                                       have q10 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q9 q10) q10
                                       have q12 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 1) => Cash.Proof.certify _ _ _ _ q11 q4
                                       have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q10
                                       have q16 := fun (q13 : Cash.Proof.cmp Cash.Proof.Kind.gt 1 q3) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q9 q14 q10) q13
                                       have q18 := @Cash.Proof.mzl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                       have q19 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q5) q18
                                       have q21 := fun (q17 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q20 := (Cash.Proof.hadd _ _ _ _ _ q17 q19 (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :); (Cash.Proof.hfalse q20 :)
                                       have q24 := fun (q1 : ¬q3 = 1) => have q22 := (Or.resolve_left (Or.imp q12 q16 (Cash.Proof.neCases _ _ _ q1)) q21 :); have q23 := (Cash.Proof.hadd _ _ _ _ _ q22 (@Cash.Proof.hz ℝ q5)
                                         (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :); (Cash.Proof.hfalse q23 :)
                                       exact Classical.byContradiction q24))

private lemma continuous_power_log (n : ℕ) (hn : 0 < n) :
    Continuous (fun x : ℝ ↦ x^n * log x) := by
  cases n with
  | zero => cases hn
  | succ n =>
    simp only [pow_succ, mul_assoc]
    exact (continuous_id'.pow n).mul continuous_mul_log

set_option maxHeartbeats 4000000 in
private lemma integral_power_log (n : ℕ) (hn : 0 < n) :
    ∫ x in (0:ℝ)..1, x^n * log x = -1/(n+1 : ℝ)^2 := by
  have hd (x) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (fun x ↦ x^(n+1) * log x)
      ((n+1 : ℝ) * (x^n * log x) + x^n) x := by
    refine ((hasDerivAt_pow (n+1) x).mul (Real.hasDerivAt_log hx.1.ne')).congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := x ^ n
     let q3 := (Nat.cast n + 1) * q2 * log x + x ^ n * x * x⁻¹
     let q4 := (Nat.cast n + 1) * (x ^ n * log x) + x ^ n
     let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q7 := Cash.Proof.pre x 1 Cash.Proof.eps
     have q8 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 x) q8
     have q10 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
     have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q9 q10
     have q13 := fun (q5 : x = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q11 q5
     have q15 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q6 x) (@Cash.Proof.normAtom ℝ q6 x) (@Cash.Proof.normAtom ℝ q6 (x⁻¹))
     have q16 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre x⁻¹ 1 Cash.Proof.eps)
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL x _ _ _ 1 q16) rfl
     have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 x) q15 q17
     let q19 := Cash.Proof.pre x 1 (Cash.Proof.pre x⁻¹ 1 Cash.Proof.eps)
     have q20 := @Cash.Proof.cLeaf ℝ q6 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Cash.Proof.normNeg _ _ _ q18 q20) (@Cash.Proof.aj ℝ _ _ _)
     have q23 := fun (q14 : x * x⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q21 q14
     have q24 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 x))
     have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q27 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
     have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 x) q26 q27
     have q29 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 (And.left hx)
     have q30 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q32 := fun (q25 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q25 q29 q30)
     have q33 := Or.resolve_left (Or.imp q13 q23 (And.right (And.right q24))) q32
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q19) rfl
     have q35 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q19)
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q35 rfl
     let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
     let q38 := Cash.Proof.pre q2 1 q19
     let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
     have q40 := Cash.Proof.mulR _ _ _ _ _ _ q34 q36 (@Cash.Proof.ajs ℝ q6 q37 q39)
     have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     let q42 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 q42) rfl
     have q44 := Cash.Proof.mulR _ _ _ _ _ _ q41 q43 (@Cash.Proof.aj ℝ _ _ _)
     have q45 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q39
     let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ q42
     have q47 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q39) (Cash.Proof.node q46 q37)
     have q48 := Cash.Proof.both _ _ _ _ _ _ _ q45 (@Cash.Proof.aj ℝ q6 q46 q37) q47
     have q49 := Cash.Proof.heqMul _ _ _ q33 (Cash.Proof.mulL _ _ _ _ _ _ q44 q40 q48)
     have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q38) (@Eq.refl Bool true)
     let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
     have q53 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q52
     have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q42) rfl
     have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q19) rfl
     have q56 := Cash.Proof.mulL _ _ _ _ _ _ q54 q55 (@Cash.Proof.aj ℝ _ _ _)
     let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
     have q58 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q52) (Cash.Proof.node q57 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19))
     have q59 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q50 q51 q53) q56 q58
     have q61 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (log x) 1 Cash.Proof.eps)
     have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q61) rfl
     have q63 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 (log x)) q62
     let q64 := Cash.Proof.pre q2 1 (Cash.Proof.pre (log x) 1 Cash.Proof.eps)
     have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q64) (@Eq.refl Bool true)
     have q66 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q64)
     have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 (@Eq.refl Bool true)
     let q68 := Cash.Proof.pre (Nat.cast n) 1 q64
     have q69 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q64) (Cash.Proof.leaf ⟨1, 0, 0⟩ q68)
     have q70 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ q6) (@Cash.Proof.ajs ℝ _ _ _)) q63 (Cash.Proof.mulL _ _ _ _ _ _ q65 q67 q69)
     have q71 := Cash.Proof.normAdd _ _ _ _ _ q70 (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.left0 ℝ _ _ _ q57 _ _ (@Cash.Proof.aj ℝ _ _ q57) (@Cash.Proof.aj ℝ _ _ _))
     have q72 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have q73 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast n)) (@Cash.Proof.normOne ℝ q6) q72
     have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q42) rfl
     have q75 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q42)
     have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
     have q77 := @Cash.Proof.aj ℝ q6 q57 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 q42))
     have q78 := Cash.Proof.normMul _ _ _ _ _ q73 (@Cash.Proof.normAtom ℝ q6 q2) (Cash.Proof.mulL _ _ _ _ _ _ q74 q76 q77)
     have q79 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (Cash.Proof.preL q2 _ _ _ 1 q61)
     have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 (@Eq.refl Bool true)
     have q81 := Cash.Proof.normMul _ _ _ _ _ q78 (@Cash.Proof.normAtom ℝ q6 (log x)) (Cash.Proof.mulL _ _ _ _ _ _ q62 q80 q69)
     have q82 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q7)
     have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q82 rfl
     have q84 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 x) q83
     have q85 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preL x _ _ _ 1 q16)
     have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
     have q87 := @Cash.Proof.normMul ℝ _ (x ^ n * x) (x⁻¹) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q7)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x⁻¹ 1 Cash.Proof.eps)) q39 q84 (@Cash.Proof.normAtom ℝ q6 (x⁻¹)) q86
     have q88 := Cash.Proof.normAdd _ _ _ _ _ q81 q87 (@Cash.Proof.left0 ℝ _ _ _ q39 _ _ (@Cash.Proof.ajs ℝ _ _ q39) (@Cash.Proof.aj ℝ _ _ _))
     have q89 := @Cash.Proof.cLeaf ℝ q6 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q90 := @Cash.Proof.cLeaf ℝ q6 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q91 := @Cash.Proof.cLeaf ℝ q6 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q92 := @Cash.Proof.both ℝ _ q39 (Cash.Proof.leaf ⟨1, 0, 0⟩ q64) q52 (Cash.Proof.leaf ⟨0, 1, 0⟩ q64) Cash.Proof.z Cash.Proof.z Cash.Proof.z q90 q91 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q93 := Cash.Proof.both _ _ _ _ _ _ _ q92 q89 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q94 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q64) q57 (Cash.Proof.leaf ⟨0, 1, 0⟩ q64) Cash.Proof.z q57 q91 (@Cash.Proof.azl ℝ q6 q57)
     have q95 := Cash.Proof.right1 _ _ _ _ _ q94 (@Cash.Proof.aj ℝ q6 q52 q57)
     let q96 := Cash.Proof.node q52 q57
     have q97 := Cash.Proof.both _ _ _ _ _ _ _ q95 q89 (@Cash.Proof.azr ℝ q6 q96)
     have q98 := Cash.Proof.normSub _ _ _ _ _ q71 (Cash.Proof.normNeg _ _ _ q88 q93) q97
     have q99 := fun (q60 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => Cash.Proof.certify _ _ _ _ q98 q60
     have q101 := @Cash.Proof.cLeaf ℝ q6 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q102 := Cash.Proof.both _ _ _ _ _ _ _ q91 q101 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q103 := Cash.Proof.both _ _ _ _ _ _ _ q102 q89 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q104 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q64) q46 (Cash.Proof.leaf ⟨1, 0, 0⟩ q64) Cash.Proof.z q46 q91 (@Cash.Proof.azl ℝ q6 q46)
     have q105 := Cash.Proof.left1 _ _ _ _ _ q104 (@Cash.Proof.aj ℝ q6 q39 q46)
     have q106 := Cash.Proof.both _ _ _ _ _ _ _ q105 q89 (@Cash.Proof.azr ℝ q6 (Cash.Proof.node q39 q46))
     have q107 := Cash.Proof.normSub _ _ _ _ _ q88 (Cash.Proof.normNeg _ _ _ q71 q103) q106
     have q108 := fun (q100 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ q107 q100
     have q110 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q35 rfl
     have q111 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q37 q57 q57 q52 q96 q74 q110 (@Cash.Proof.ajs ℝ q6 q57 q52)
     have q112 := @Cash.Proof.heqMul ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q37) q57 q96 q33 q111
     have q113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q38) rfl
     have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q42) rfl
     have q115 := @Cash.Proof.mulL ℝ _ q52 q57 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q39 q46 (Cash.Proof.node q39 q46) q113 q114 (@Cash.Proof.aj ℝ q6 q39 q46)
     have q116 := Cash.Proof.mulL _ _ _ _ _ _ q51 q54 (@Cash.Proof.aj ℝ q6 q52 q57)
     have q117 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q112 q115) q116
     have q118 := @Cash.Proof.cLeaf ℝ q6 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q119 := Cash.Proof.both _ _ _ _ _ _ _ q118 q101 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q121 := fun (q109 : Cash.Proof.Holds Cash.Proof.Kind.gt q96) => have q120 := (Cash.Proof.hadd _ _ _ _ _ q109 (Cash.Proof.heqMul _ _ _ q117 q115) q119 :); (Cash.Proof.hfalse q120 :)
     have q125 := fun (q1 : ¬q3 = q4) => have q122 := (Or.resolve_left (Or.imp q99 q108 (Cash.Proof.neCases _ _ _ q1)) q121 :); have q123 := (Cash.Proof.hadd _ _ _ _ _ q122 q33 (@Cash.Proof.both ℝ _ q39 q46 _ q37 _ _ _
       (@Cash.Proof.ajs ℝ _ q39 _) (@Cash.Proof.aj ℝ q6 q46 q37) q47) :); have q124 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q49 q59) q123 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
       (@Cash.Proof.both ℝ _ _ q52 _ q39 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q118 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q57 _ q46 q37 _ _ _ q101 q20 (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
       (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q124 :)
     exact Classical.byContradiction q125)
  have h₁ := ((continuous_power_log n hn).intervalIntegrable 0 1 (μ := volume)).const_mul
    (n+1 : ℝ)
  have h₂ : IntervalIntegrable (fun x ↦ x^n) volume (0:ℝ) 1 :=  (continuous_id'.pow n).intervalIntegrable (0:ℝ) 1 (μ := volume)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuous_power_log (n+1) (by omega)).continuousOn hd (h₁.add h₂)
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul, integral_pow] at h
  simp at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ∫ (x : ℝ) in 0..1, x ^ n * log x
   let q3 : ℝ := Nat.cast n + 1
   let q4 := q3 ^ 2
   let q5 := -1 / q4
   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q8 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q7) q8
   let q10 := q4⁻¹
   let q11 := Cash.Proof.pre q10 1 Cash.Proof.eps
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q7 q11) (@Eq.refl Bool true)
   have q13 := Cash.Proof.normMul _ _ _ _ _ q9 (@Cash.Proof.normAtom ℝ q7 q10) q12
   let q14 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q15 := @Cash.Proof.cLeaf ℝ q7 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q15
   let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q19 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 (-1) q4) q13) q16 (@Cash.Proof.aj ℝ q7 q17 q18)
   have q20 := fun (q6 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q5) => Cash.Proof.certify _ _ _ _ q19 q6
   have q22 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q23 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 (-1) q4) q13) q22
   let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q23 (@Cash.Proof.ajs ℝ q7 q24 q25)
   have q27 := fun (q21 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q2) => Cash.Proof.certify _ _ _ _ q26 q21
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q30 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q29
   have q31 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q32 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q7) (@Cash.Proof.normOne ℝ q7) q31
   have q33 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q32 q8
   let q34 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
   let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
   have q36 := @Cash.Proof.ajs ℝ q7 q35 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast n)) q33 q36
   have q38 := @Cash.Proof.sendGap ℝ q7 ℕ (Cash.embeddingNat ℝ) 0 n rfl hn
   have q39 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q40 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q35
   have q41 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q30 (Cash.Proof.certify _ _ _ _ q37 q38) (Cash.Proof.right0 _ _ _ _ _ q39 q40)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q34) rfl
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q34) rfl
   have q45 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
   let q47 : ℝ := Cash.Proof.pre (Nat.cast n) 2 Cash.Proof.eps
   let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
   have q49 := Cash.Proof.mulR _ _ _ _ _ _ q44 q46 (@Cash.Proof.ajs ℝ q7 q35 q48)
   have q50 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q48
   have q51 := @Cash.Proof.aLeaf ℝ q7 q34 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.aj ℝ _ _ _)
   have q53 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q42 q43 q40) q49 q52
   have q54 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q41 q41 q53
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q7 q11) rfl
   have q56 := Cash.Proof.preL (Nat.cast n) _ _ _ 2 (@Cash.Proof.epsL ℝ q7 q11)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q56 rfl
   let q58 := Cash.Proof.pre (Nat.cast n) 2 q11
   let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
   have q60 := Cash.Proof.mulL _ _ _ _ _ _ q55 q57 (@Cash.Proof.ajs ℝ q7 q17 q59)
   have q61 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q11)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q61 rfl
   let q63 := Cash.Proof.node q59 q17
   let q64 := Cash.Proof.pre (Nat.cast n) 1 q11
   let q65 := Cash.Proof.leaf ⟨0, 2, 0⟩ q64
   have q66 := Cash.Proof.mulL _ _ _ _ _ _ q60 q62 (@Cash.Proof.aj ℝ q7 q63 q65)
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q7 q14) rfl
   have q68 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q47)
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q68 rfl
   let q70 := Cash.Proof.pre q2 1 q47
   let q71 := Cash.Proof.leaf ⟨0, 1, 0⟩ q70
   have q72 := Cash.Proof.mulL _ _ _ _ _ _ q67 q69 (@Cash.Proof.ajs ℝ q7 q18 q71)
   have q73 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q34)
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q73 rfl
   let q75 := Cash.Proof.node q71 q18
   let q76 := Cash.Proof.pre q2 1 q34
   let q77 := Cash.Proof.leaf ⟨0, 2, 0⟩ q76
   have q78 := Cash.Proof.mulL _ _ _ _ _ _ q72 q74 (@Cash.Proof.ajs ℝ q7 q75 q77)
   have q79 := Cash.Proof.mulR _ _ _ _ _ _ q66 q78 (@Cash.Proof.aj ℝ _ _ _)
   have q82 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q3 _ (@Cash.Proof.normAdd ℝ _ _ _ q35 _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast n)) (@Cash.Proof.normOne ℝ q7) (@Cash.Proof.ajs ℝ _ q35 _))) q53
   have q83 := @Cash.Proof.cLeaf ℝ q7 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q84 := Cash.Proof.both _ _ _ _ _ _ _ q8 q83 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q85 := @Cash.Proof.cLeaf ℝ q7 q34 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q86 := Cash.Proof.both _ _ _ _ _ _ _ q84 q85 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (Cash.Proof.normNeg _ _ _ q82 q86) (@Cash.Proof.azl ℝ _ _)
   have q89 := fun (q81 : q4 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q87 q81
   let q91 := q4 * q10
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q61 rfl
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q11) rfl
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
   let q95 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
   have q96 := Cash.Proof.mulL _ _ _ _ _ _ q93 q94 (@Cash.Proof.ajs ℝ q7 q25 q95)
   let q97 := Cash.Proof.node q95 q25
   let q98 := Cash.Proof.leaf ⟨2, 0, 0⟩ q64
   have q99 := Cash.Proof.mulL _ _ _ _ _ _ q96 q92 (@Cash.Proof.aj ℝ q7 q97 q98)
   have q100 := Cash.Proof.normMul _ _ _ _ _ q82 (@Cash.Proof.normAtom ℝ q7 q10) q99
   have q101 := @Cash.Proof.cLeaf ℝ q7 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q102 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q103 := @Cash.Proof.both ℝ _ q95 q25 q59 q17 Cash.Proof.z Cash.Proof.z Cash.Proof.z q101 q102 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q104 := @Cash.Proof.cLeaf ℝ q7 q64 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q105 := @Cash.Proof.both ℝ _ q97 q98 q63 q65 Cash.Proof.z Cash.Proof.z Cash.Proof.z q103 q104 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   let q106 := Cash.Proof.node q97 q98
   let q107 := Cash.Proof.node q63 q65
   have q108 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) (@Cash.Proof.normNeg ℝ _ q91 q106 q107 q100 q105) (@Cash.Proof.right0 ℝ _ q63 q65 _ _ _ (@Cash.Proof.right0 ℝ _ q59 q17 _ _ _ (@Cash.Proof.aj ℝ _ _ q59)
     (@Cash.Proof.aj ℝ _ _ q17)) (@Cash.Proof.aj ℝ _ _ q65))
   have q110 := fun (q90 : q91 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q108 q90
   have q111 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 q4))
   have q114 := fun (q112 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 : Cash.Proof.Q } Cash.Proof.eps)
     (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 : Cash.Proof.Q } q47)) (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 : Cash.Proof.Q } q34))) =>
     have q113 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q112 q54 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ q48 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q47 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q34 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q113 :)
   have q115 := Or.resolve_left (Or.imp q89 q110 (And.right (And.right q111))) q114
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q11) rfl
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q58) (@Eq.refl Bool true)
   have q119 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q95
   let q120 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q95
   have q121 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q59 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q95 q120 q117 q118 q119
   have q122 := Cash.Proof.mulL _ _ _ _ _ _ q121 q116 (@Cash.Proof.aj ℝ q7 q120 q25)
   have q123 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q64) (@Eq.refl Bool true)
   let q124 := Cash.Proof.node q120 q25
   have q125 := Cash.Proof.mulL _ _ _ _ _ _ q122 q123 (@Cash.Proof.aj ℝ q7 q124 q98)
   have q127 := @Cash.Proof.cLeaf ℝ q7 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q128 := Cash.Proof.both _ _ _ _ _ _ _ q8 q127 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q129 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q35 _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast n)) (@Cash.Proof.normOne ℝ q7) (@Cash.Proof.ajs ℝ _ q35 _)) q128
   let q130 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
   have q131 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q129 (@Cash.Proof.azl ℝ q7 q130)
   have q133 := fun (q126 : q3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q131 q126
   let q135 := Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps
   have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q135) (@Eq.refl Bool true)
   have q137 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q135)
   have q138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q137 (@Eq.refl Bool true)
   let q139 := Cash.Proof.leaf ⟨1, 0, 0⟩ q135
   let q140 := Cash.Proof.pre (Nat.cast n) 1 q135
   let q141 := Cash.Proof.leaf ⟨1, 0, 0⟩ q140
   have q142 := Cash.Proof.mulL _ _ _ _ _ _ q136 q138 (@Cash.Proof.ajs ℝ q7 q139 q141)
   have q143 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q35 _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast n)) (@Cash.Proof.normOne ℝ q7) (@Cash.Proof.ajs ℝ _ q35 _)) (@Cash.Proof.invOther ℝ _ q3 q3 _ _
     (@Cash.Proof.normAdd ℝ _ _ _ q35 _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast n)) (@Cash.Proof.normOne ℝ q7) (@Cash.Proof.ajs ℝ _ q35 _)) (@Cash.Proof.normAdd ℝ _ _ _ q35 _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast n))
     (@Cash.Proof.normOne ℝ q7) (@Cash.Proof.ajs ℝ _ q35 _)) (@Cash.Proof.normAtom ℝ _ _)) q142
   have q144 := @Cash.Proof.cLeaf ℝ q7 q140 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q145 := @Cash.Proof.cLeaf ℝ q7 q135 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q146 := Cash.Proof.leaf ⟨0, 1, 0⟩ q140
   let q147 := Cash.Proof.leaf ⟨0, 1, 0⟩ q135
   have q148 := @Cash.Proof.both ℝ _ q141 q139 q146 q147 Cash.Proof.z Cash.Proof.z Cash.Proof.z q144 q145 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q149 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) (Cash.Proof.normNeg _ _ _ q143 q148) (@Cash.Proof.aj ℝ _ _ _)
   have q151 := fun (q134 : q3 * q3⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q149 q134
   have q152 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 q3))
   have q155 := fun (q153 : Cash.Proof.Holds Cash.Proof.Kind.eq q130) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q130 _ _ q153 q41 (@Cash.Proof.both ℝ _ _ _ _ q35 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@Cash.Proof.cLeaf ℝ _ q34 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)))
   have q156 := Or.resolve_left (Or.imp q133 q151 (And.right (And.right q152))) q155
   have q157 := @Cash.Proof.ajs ℝ q7 q35 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q158 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast n)) (@Cash.Proof.normOne ℝ q7) q157
   have q159 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q14) rfl
   have q160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
   let q161 := Cash.Proof.leaf ⟨1, 0, 0⟩ q76
   have q162 := Cash.Proof.mulL _ _ _ _ _ _ q159 q160 (@Cash.Proof.ajs ℝ q7 q24 q161)
   have q163 := Cash.Proof.normMul _ _ _ _ _ q158 (@Cash.Proof.normAtom ℝ q7 q2) q162
   let q164 := Cash.Proof.node q24 q139
   have q165 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q24 q139) (@Cash.Proof.aj ℝ q7 q161 q164)
   have q166 := Cash.Proof.normAdd _ _ _ _ _ q163 (@Cash.Proof.normAtom ℝ q7 (q3⁻¹)) q165
   have q167 := @Cash.Proof.cLeaf ℝ q7 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q168 := Cash.Proof.both _ _ _ _ _ _ _ q15 q145 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   let q169 := Cash.Proof.leaf ⟨0, 1, 0⟩ q76
   let q170 := Cash.Proof.node q18 q147
   have q171 := @Cash.Proof.both ℝ _ q161 q164 q169 q170 Cash.Proof.z Cash.Proof.z Cash.Proof.z q167 q168 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q172 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (Cash.Proof.normNeg _ _ _ q166 q171) (@Cash.Proof.azl ℝ _ _)
   have q173 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q172 h
   have q174 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q76) (@Eq.refl Bool true)
   have q175 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q14) rfl
   have q176 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q135) (@Eq.refl Bool true)
   have q177 := @Cash.Proof.mulL ℝ _ q18 q147 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q24 q139 q164 q175 q176 (@Cash.Proof.aj ℝ q7 q24 q139)
   have q178 := @Cash.Proof.mulL ℝ _ q169 q170 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q161 q164 (Cash.Proof.node q161 q164) q174 q177 (@Cash.Proof.aj ℝ q7 q161 q164)
   have q179 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q14) rfl
   have q180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q135) rfl
   have q181 := @Cash.Proof.mulL ℝ _ q24 q139 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q24 q139 q164 q179 q180 (@Cash.Proof.aj ℝ q7 q24 q139)
   have q182 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q34)
   have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q182 rfl
   have q184 := Cash.Proof.preR (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q135)
   have q185 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q184 (@Eq.refl Bool true)
   let q186 := Cash.Proof.node q141 q161
   have q187 := @Cash.Proof.mulL ℝ _ q24 q139 q35 q161 q141 q186 q183 q185 (@Cash.Proof.ajs ℝ q7 q161 q141)
   have q188 := Cash.Proof.mulR _ _ _ _ _ _ q181 q187 (@Cash.Proof.ajs ℝ q7 q164 q186)
   have q189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q76) rfl
   have q190 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q45) rfl
   let q191 := Cash.Proof.leaf ⟨1, 0, 0⟩ q70
   have q192 := Cash.Proof.mulR _ _ _ _ _ _ q189 q190 (@Cash.Proof.aj ℝ q7 q161 q191)
   have q193 := @Cash.Proof.aLeaf ℝ q7 q76 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q194 := Cash.Proof.leaf ⟨2, 0, 0⟩ q76
   have q195 := Cash.Proof.right1 _ _ _ _ _ q193 (@Cash.Proof.aj ℝ q7 q141 q194)
   have q196 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q141 q194) (Cash.Proof.node q191 q164)
   have q197 := Cash.Proof.both _ _ _ _ _ _ _ q195 (@Cash.Proof.aj ℝ q7 q191 q164) q196
   have q198 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q173 q178) (Cash.Proof.mulL _ _ _ _ _ _ q192 q188 q197)
   have q199 := @Cash.Proof.cLeaf ℝ q7 q140 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q200 := @Cash.Proof.right0 ℝ _ q141 q194 q146 Cash.Proof.z q194 q199 (@Cash.Proof.azl ℝ q7 q194)
   have q201 := @Cash.Proof.cLeaf ℝ q7 q135 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q202 := @Cash.Proof.right1 ℝ _ q24 q139 q147 Cash.Proof.z q24 q201 (@Cash.Proof.azr ℝ q7 q24)
   let q203 := Cash.Proof.node q191 q24
   have q204 := @Cash.Proof.right1 ℝ _ q191 q164 q147 q24 q203 q202 (@Cash.Proof.aj ℝ q7 q191 q24)
   have q205 := Cash.Proof.both _ _ _ _ _ _ _ q200 q204 (@Cash.Proof.aj ℝ q7 q194 q203)
   let q206 := Cash.Proof.node q194 q203
   have q207 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q206
   have q208 := Cash.Proof.hadd _ _ _ _ _ q156 q198 (Cash.Proof.left1 _ _ _ _ _ q205 q207)
   have q209 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q210 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q95 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q95 q209 (@Cash.Proof.azl ℝ q7 q95)
   have q211 := @Cash.Proof.left0 ℝ _ q120 q25 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q95 q97 q210 (@Cash.Proof.aj ℝ q7 q95 q25)
   have q212 := @Cash.Proof.left0 ℝ _ q124 q98 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q97 q106 q211 (@Cash.Proof.aj ℝ q7 q97 q98)
   have q213 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q206 (Cash.Proof.node q124 q98) q106 (Cash.Proof.node q106 q206) q212 (@Cash.Proof.aj ℝ q7 q106 q206)
   have q214 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q115 q125) q208 q213
   have q215 := @Cash.Proof.cLeaf ℝ q7 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q216 := @Cash.Proof.both ℝ _ q59 q17 q95 q25 Cash.Proof.z Cash.Proof.z Cash.Proof.z q215 q22 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q217 := @Cash.Proof.cLeaf ℝ q7 q64 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q218 := @Cash.Proof.both ℝ _ q63 q65 q97 q98 Cash.Proof.z Cash.Proof.z Cash.Proof.z q216 q217 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q219 := @Cash.Proof.cLeaf ℝ q7 q76 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q220 := @Cash.Proof.cLeaf ℝ q7 q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q221 := @Cash.Proof.cLeaf ℝ q7 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q222 := @Cash.Proof.both ℝ _ q71 q18 q191 q24 Cash.Proof.z Cash.Proof.z Cash.Proof.z q220 q221 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q223 := @Cash.Proof.both ℝ _ q77 q75 q194 q203 Cash.Proof.z Cash.Proof.z Cash.Proof.z q219 q222 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   let q224 := Cash.Proof.node q77 q75
   have q225 := @Cash.Proof.both ℝ _ q107 q224 q106 q206 Cash.Proof.z Cash.Proof.z Cash.Proof.z q218 q223 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q227 := fun (q28 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q17 q18)) => have q80 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q54 q28 q79 :);
     have q226 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q80 q214 q225 :); (Cash.Proof.hfalse q226 :)
   have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
   have q230 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q48 q24 q24 q191 q203 q159 q229 (@Cash.Proof.ajs ℝ q7 q24 q191)
   have q231 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q73 rfl
   have q232 := @Cash.Proof.mulL ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q48) (Cash.Proof.leaf ⟨2, 0, 0⟩ q34) q24 q203 q194 q206 q230 q231 (@Cash.Proof.ajs ℝ q7 q203 q194)
   have q233 := Cash.Proof.mulR _ _ _ _ _ _ q99 q232 (@Cash.Proof.aj ℝ q7 q106 q206)
   have q235 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q140) (@Eq.refl Bool true)
   let q236 := Cash.Proof.node q141 q139
   have q237 := @Cash.Proof.mulL ℝ _ q146 q147 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q141 q139 q236 q235 q176 (@Cash.Proof.aj ℝ q7 q141 q139)
   have q238 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q236
   have q239 := Cash.Proof.heqMul _ _ _ q156 (Cash.Proof.mulL _ _ _ _ _ _ q117 q237 q238)
   have q240 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q140) rfl
   have q241 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q76) rfl
   let q242 := Cash.Proof.node q146 q77
   have q243 := @Cash.Proof.mulL ℝ _ q141 q194 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q146 q77 q242 q240 q241 (@Cash.Proof.aj ℝ q7 q146 q77)
   have q244 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q70) (@Eq.refl Bool true)
   have q245 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q14) rfl
   have q246 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q135) rfl
   have q247 := @Cash.Proof.mulL ℝ _ q24 q139 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q18 q147 q170 q245 q246 (@Cash.Proof.aj ℝ q7 q18 q147)
   let q248 := Cash.Proof.node q71 q170
   have q249 := @Cash.Proof.mulL ℝ _ q191 q164 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q71 q170 q248 q244 q247 (@Cash.Proof.aj ℝ q7 q71 q170)
   have q250 := Cash.Proof.mulL _ _ _ _ _ _ q243 q249 (@Cash.Proof.aj ℝ q7 q242 q248)
   have q251 := @Cash.Proof.right0 ℝ _ q146 q77 q141 Cash.Proof.z q77 q144 (@Cash.Proof.azl ℝ q7 q77)
   have q252 := @Cash.Proof.right1 ℝ _ q18 q147 q139 Cash.Proof.z q18 q145 (@Cash.Proof.azr ℝ q7 q18)
   have q253 := @Cash.Proof.right1 ℝ _ q71 q170 q139 q18 q75 q252 (@Cash.Proof.aj ℝ q7 q71 q18)
   have q254 := @Cash.Proof.both ℝ _ q141 q139 q242 q248 q77 q75 q224 q251 q253 (@Cash.Proof.aj ℝ q7 q77 q75)
   have q255 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q224
   have q256 := @Cash.Proof.left1 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q236 (Cash.Proof.node q242 q248) q224 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q224) q254 q255
   have q257 := Cash.Proof.hadd _ _ _ _ _ q239 (Cash.Proof.heqMul _ _ _ q198 q250) q256
   have q258 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ q17 _ q59 q63 (@Cash.Proof.left0 ℝ _ _ q59 _ _ q59 q8 (@Cash.Proof.azl ℝ _ q59)) (@Cash.Proof.aj ℝ _ q59 q17)) (@Cash.Proof.aj ℝ q7 q63 q65)
   have q259 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q224 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q59) q17) q65) q107 (Cash.Proof.node q107 q224) q258
     (@Cash.Proof.aj ℝ q7 q107 q224)
   have q260 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q115 q257 q259
   have q261 := @Cash.Proof.cLeaf ℝ q7 q76 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q262 := @Cash.Proof.cLeaf ℝ q7 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q263 := @Cash.Proof.both ℝ _ q191 q24 q71 q18 Cash.Proof.z Cash.Proof.z Cash.Proof.z q262 q15 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q264 := @Cash.Proof.both ℝ _ q194 q203 q77 q75 Cash.Proof.z Cash.Proof.z Cash.Proof.z q261 q263 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q265 := @Cash.Proof.both ℝ _ q106 q206 q107 q224 Cash.Proof.z Cash.Proof.z Cash.Proof.z q105 q264 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q267 := fun (q228 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q25 q24)) => have q234 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q54 q228 q233 :);
     have q266 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q234 q260 q265 :); (Cash.Proof.hfalse q266 :)
   have q269 := fun (q1 : ¬q2 = q5) => Or.elim (Or.imp q20 q27 (Cash.Proof.neCases _ _ _ q1)) q227 q267
   exact Classical.byContradiction q269)

set_option maxHeartbeats 4000000 in
lemma entropy (n : ℕ) : Moment n (fun x ↦ x * log x) (-((n+1)/(n+2))) where
  cont := ((continuous_id'.pow n).mul continuous_mul_log).continuousOn
  val := by
    simp only [RCLike.ofReal_real_eq_id, id_eq, ← mul_assoc, ← pow_succ]
    rw [integral_power_log _ (by omega)]
    push_cast
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 : ℝ := (Nat.cast n + 1 + 1) ^ 2
     let q4 := (Nat.cast n + 2) * (Nat.cast n + 1) * (-1 / q3)
     let q5 : ℝ := Nat.cast n + 2
     let q6 := -((Nat.cast n + 1) / q5)
     let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q9 := q5⁻¹
     let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
     have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q10) (@Eq.refl Bool true)
     have q12 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q10)
     have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
     let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     let q15 := Cash.Proof.pre (Nat.cast n) 1 q10
     let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
     have q17 := Cash.Proof.mulL _ _ _ _ _ _ q11 q13 (@Cash.Proof.aj ℝ q8 q14 q16)
     have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q8 q9) q17
     have q19 := Eq.trans (@Cash.Rules.div_rule ℝ q8 (Nat.cast n + 1) q5) q18
     have q20 := @Cash.Proof.cLeaf ℝ q8 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q21 := @Cash.Proof.cLeaf ℝ q8 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     let q23 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
     have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q23) rfl
     have q25 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
     let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
     let q28 : ℝ := Cash.Proof.pre (Nat.cast n) 2 Cash.Proof.eps
     let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
     have q30 := Cash.Proof.mulR _ _ _ _ _ _ q24 q26 (@Cash.Proof.ajs ℝ q8 q27 q29)
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q23) rfl
     let q33 := Cash.Proof.leaf ⟨2, 0, 0⟩ q23
     have q34 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q33
     have q35 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q29
     have q36 := @Cash.Proof.aLeaf ℝ q8 q23 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
     have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.aj ℝ _ _ _)
     have q38 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q31 q32 q34) q30 q37
     have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
       (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q38
     have q40 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q8) q40
     let q42 := q3⁻¹
     let q43 := Cash.Proof.pre q42 1 Cash.Proof.eps
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 q43) (@Eq.refl Bool true)
     have q45 := Cash.Proof.normMul _ _ _ _ _ q41 (@Cash.Proof.normAtom ℝ q8 q42) q44
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q8 q43) rfl
     have q47 := Cash.Proof.preL (Nat.cast n) _ _ _ 2 (@Cash.Proof.epsL ℝ q8 q43)
     have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q47 rfl
     let q49 := Cash.Proof.leaf ⟨0, 2, 0⟩ q43
     let q50 := Cash.Proof.pre (Nat.cast n) 2 q43
     let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
     have q52 := Cash.Proof.mulL _ _ _ _ _ _ q46 q48 (@Cash.Proof.ajs ℝ q8 q49 q51)
     have q53 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q43)
     have q54 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) q53 rfl
     let q55 := Cash.Proof.pre (Nat.cast n) 1 q43
     let q56 := Cash.Proof.leaf ⟨0, 3, 0⟩ q55
     have q57 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q51 q49) q56
     have q58 := Cash.Proof.normMul _ _ _ _ _ q39 (Eq.trans (@Cash.Rules.div_rule ℝ q8 (-1) q3) q45) (Cash.Proof.mulL _ _ _ _ _ _ q52 q54 q57)
     have q59 := @Cash.Proof.cLeaf ℝ q8 q55 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
     have q60 := @Cash.Proof.cLeaf ℝ q8 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q61 := @Cash.Proof.cLeaf ℝ q8 q43 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q62 := Cash.Proof.both _ _ _ _ _ _ _ q60 q61 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q63 := Cash.Proof.both _ _ _ _ _ _ _ q62 q59 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q64 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q19 q22) (Cash.Proof.normNeg _ _ _ q58 q63) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q65 := fun (q7 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q6) => Cash.Proof.certify _ _ _ _ q64 q7
     have q67 := @Cash.Proof.cLeaf ℝ q8 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q68 := @Cash.Proof.cLeaf ℝ q8 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q69 := Cash.Proof.both _ _ _ _ _ _ _ q67 q68 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q70 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q19 q22) q69
     let q71 := Cash.Proof.node q51 q14
     have q72 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q51 q14) (@Cash.Proof.aj ℝ q8 q71 q49)
     let q73 := Cash.Proof.node q71 q49
     let q74 := Cash.Proof.node q56 q16
     have q75 := Cash.Proof.both _ _ _ _ _ _ _ q72 (@Cash.Proof.aj ℝ q8 q56 q16) (@Cash.Proof.aj ℝ q8 q73 q74)
     have q77 := fun (q66 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q4) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q58 q70 q75) q66
     let q79 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
     let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
     let q81 := Cash.Proof.node q79 q80
     let q82 := Cash.Proof.leaf ⟨2, 0, 0⟩ q43
     let q83 := Cash.Proof.node q81 q82
     let q84 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
     let q85 := Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ q55) q84
     have q86 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Nat.cast n)) q86 (@Cash.Proof.azr ℝ q8 q27)
     have q88 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q87 (@Cash.Rules.natNonneg ℝ q8 n)
     have q89 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q27
     have q90 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 0⟩) rfl) q88 q89
     have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q50) rfl
     have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 q10) rfl
     have q93 := Cash.Proof.mulR _ _ _ _ _ _ q91 q92 (@Cash.Proof.aj ℝ q8 q79 q80)
     have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q43) rfl
     have q95 := @Cash.Proof.mulR ℝ _ q81 q82 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q81 q82 q83 q93 q94 (@Cash.Proof.aj ℝ q8 q81 q82)
     have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q55) rfl
     have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 q15) rfl
     have q98 := Cash.Proof.mulR _ _ _ _ _ _ q96 q97 (@Cash.Proof.aj ℝ _ _ q84)
     have q99 := Cash.Proof.mulR _ _ _ _ _ _ q95 q98 (@Cash.Proof.aj ℝ q8 q83 q85)
     have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q53 rfl
     have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q12 rfl
     have q102 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 2 (@Cash.Proof.epsL ℝ q8 q43)
     have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
     let q104 := Cash.Proof.pre (Nat.cast n) 3 q43
     let q105 := Cash.Proof.leaf ⟨1, 0, 0⟩ q104
     have q106 := Cash.Proof.mulR _ _ _ _ _ _ q103 q101 (@Cash.Proof.ajs ℝ q8 q105 q84)
     let q107 := Cash.Proof.node q84 q105
     let q108 := Cash.Proof.leaf ⟨2, 0, 0⟩ q55
     have q109 := Cash.Proof.mulR _ _ _ _ _ _ q106 q100 (@Cash.Proof.ajs ℝ q8 q107 q108)
     have q110 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 q43)
     have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q110 rfl
     have q112 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 q10)
     have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q112 rfl
     let q114 := Cash.Proof.leaf ⟨3, 0, 0⟩ q50
     let q115 := Cash.Proof.pre (Nat.cast n) 2 q10
     let q116 := Cash.Proof.leaf ⟨0, 1, 0⟩ q115
     have q117 := Cash.Proof.mulR _ _ _ _ _ _ q111 q113 (@Cash.Proof.aj ℝ q8 q114 q116)
     have q118 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.node q108 q107) (Cash.Proof.node q114 q116)
     have q119 := @Cash.Proof.aLeaf ℝ q8 q50 (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨4, 0, 0⟩) rfl
     let q120 := Cash.Proof.leaf ⟨4, 0, 0⟩ q50
     have q121 := Cash.Proof.left0 _ _ _ _ _ q119 (@Cash.Proof.aj ℝ q8 q120 q80)
     let q122 := Cash.Proof.node q120 q80
     let q123 := Cash.Proof.node q116 q82
     have q124 := Cash.Proof.both _ _ _ _ _ _ _ q121 (@Cash.Proof.ajs ℝ q8 q82 q116) (@Cash.Proof.aj ℝ q8 q122 q123)
     have q125 := @Cash.Proof.aLeaf ℝ q8 q55 (⟨3, 0, 0⟩) (⟨2, 0, 0⟩) (⟨5, 0, 0⟩) rfl
     have q126 := @Cash.Proof.aLeaf ℝ q8 q15 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     let q127 := Cash.Proof.leaf ⟨0, 2, 0⟩ q15
     have q128 := Cash.Proof.right0 _ _ _ _ _ q126 (@Cash.Proof.aj ℝ q8 q127 q105)
     let q129 := Cash.Proof.leaf ⟨5, 0, 0⟩ q55
     let q130 := Cash.Proof.node q127 q105
     have q131 := Cash.Proof.both _ _ _ _ _ _ _ q125 q128 (@Cash.Proof.aj ℝ q8 q129 q130)
     let q132 := Cash.Proof.node q122 q123
     let q133 := Cash.Proof.node q129 q130
     have q134 := Cash.Proof.both _ _ _ _ _ _ _ q124 q131 (@Cash.Proof.aj ℝ q8 q132 q133)
     have q135 := Cash.Proof.mulL _ _ _ _ _ _ q99 (Cash.Proof.mulR _ _ _ _ _ _ q109 q117 q118) q134
     have q138 := @Cash.Proof.ajs ℝ q8 q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have q139 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Nat.cast n)) (@Cash.Proof.normOne ℝ q8) q138
     have q140 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q141 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q27
     have q142 := Cash.Proof.normAdd _ _ _ _ _ q139 (@Cash.Proof.normOne ℝ q8) (Cash.Proof.left0 _ _ _ _ _ q140 q141)
     have q143 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q144 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q33
     have q145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q23) rfl
     have q146 := Cash.Proof.mulR _ _ _ _ _ _ q145 q26 (@Cash.Proof.ajs ℝ q8 q33 q29)
     have q147 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q29
     have q148 := @Cash.Proof.aLeaf ℝ q8 q23 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
     have q149 := Cash.Proof.both _ _ _ _ _ _ _ q147 q148 (@Cash.Proof.aj ℝ _ _ _)
     have q150 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q143 q32 q144) q146 q149
     have q151 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q142) q150
     have q152 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q153 := @Cash.Proof.cLeaf ℝ q8 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q154 := Cash.Proof.both _ _ _ _ _ _ _ q152 q153 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q155 := @Cash.Proof.cLeaf ℝ q8 q23 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q156 := Cash.Proof.both _ _ _ _ _ _ _ q154 q155 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q157 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (Cash.Proof.normNeg _ _ _ q151 q156) (@Cash.Proof.azl ℝ _ _)
     have q159 := fun (q137 : q3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q157 q137
     have q161 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q53 rfl
     have q162 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q43) rfl
     have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
     have q164 := Cash.Proof.mulL _ _ _ _ _ _ q162 q163 (@Cash.Proof.ajs ℝ _ _ q79)
     let q165 := Cash.Proof.leaf ⟨4, 0, 0⟩ q43
     have q166 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q79 q165) (Cash.Proof.leaf ⟨4, 0, 0⟩ q55)
     have q167 := Cash.Proof.normMul _ _ _ _ _ q151 (@Cash.Proof.normAtom ℝ q8 q42) (Cash.Proof.mulL _ _ _ _ _ _ q164 q161 q166)
     have q168 := @Cash.Proof.cLeaf ℝ q8 q55 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q169 := @Cash.Proof.cLeaf ℝ q8 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q170 := @Cash.Proof.cLeaf ℝ q8 q43 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q171 := Cash.Proof.both _ _ _ _ _ _ _ q169 q170 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q172 := Cash.Proof.both _ _ _ _ _ _ _ q171 q168 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q173 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (Cash.Proof.normNeg _ _ _ q167 q172) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q51 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q51) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ _))
     have q175 := fun (q160 : q3 * q42 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q173 q160
     have q176 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q3))
     let q178 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
     let q179 := Cash.Proof.leaf ⟨0, 4, 0⟩ q23
     have q180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q23) rfl
     have q181 := Cash.Proof.hmul _ _ _ _ _ q88 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q180
     have q182 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q23)
     have q183 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 0⟩) rfl) q181 q182
     have q184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q185 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q8 q23) rfl
     have q186 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q23) rfl
     have q187 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 3⟩) q25 rfl
     let q188 := Cash.Proof.leaf ⟨1, 0, 3⟩ q28
     have q189 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 1⟩ q23) q188
     have q190 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q188
     have q191 := @Cash.Proof.aLeaf ℝ q8 q23 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
     have q192 := Cash.Proof.both _ _ _ _ _ _ _ q190 q191 (@Cash.Proof.aj ℝ _ _ q27)
     have q193 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q184 q185 q182) (Cash.Proof.mulR _ _ _ _ _ _ q186 q187 q189) q192
     have q194 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q183 q183 q193
     have q195 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q23) rfl
     have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q197 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q28) rfl
     let q198 := Cash.Proof.leaf ⟨4, 0, 0⟩ q23
     have q199 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q29) q198
     have q200 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q196 q197 q147) q195 q199
     have q201 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q194 (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) q200
     have q203 := fun (q177 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) q178) q179)) => have q202 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q177 q201
       (@Cash.Proof.both ℝ _ _ q179 _ q198 _ _ _ (@Cash.Proof.both ℝ _ _ q178 _ q29 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q28 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
       (@Cash.Proof.cLeaf ℝ _ q23 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q202 :)
     have q204 := Or.resolve_left (Or.imp q159 q175 (And.right (And.right q176))) q203
     have q205 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q43) rfl
     have q206 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q207 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q50) rfl
     have q208 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q79
     have q209 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q79) q165
     have q210 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q206 q207 q208) q205 q209
     have q211 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q55) rfl
     have q212 := Cash.Proof.mulL _ _ _ _ _ _ q210 q211 (@Cash.Proof.aj ℝ _ _ _)
     have q213 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q50) rfl
     have q214 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q51
     have q215 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q8 q28) rfl
     have q216 := Cash.Proof.preB (Nat.cast n) _ _ _ 2 2 (@Cash.Proof.epsR ℝ q8 q43)
     have q217 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q216 rfl
     let q218 := Cash.Proof.leaf ⟨1, 0, 1⟩ q28
     let q219 := Cash.Proof.pre (Nat.cast n) 4 q43
     let q220 := Cash.Proof.leaf ⟨0, 1, 1⟩ q219
     have q221 := Cash.Proof.mulL _ _ _ _ _ _ q215 q217 (@Cash.Proof.ajs ℝ q8 q218 q220)
     let q222 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q51
     have q223 := @Cash.Proof.aj ℝ q8 q222 (Cash.Proof.node q220 q218)
     have q224 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q184 q213 q214) q221 q223
     have q225 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q8 q43) rfl
     have q226 := Cash.Proof.preR (Nat.cast n) _ _ _ 2 (@Cash.Proof.epsR ℝ q8 q43)
     have q227 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) q226 rfl
     have q228 := Cash.Proof.mulR _ _ _ _ _ _ q225 q227 (@Cash.Proof.ajs ℝ _ _ _)
     have q229 := @Cash.Proof.aLeaf ℝ q8 q50 (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨0, 3, 0⟩) rfl
     let q230 := Cash.Proof.leaf ⟨0, 3, 0⟩ q50
     have q231 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q230
     let q232 := Cash.Proof.leaf ⟨0, 4, 0⟩ q43
     let q233 := Cash.Proof.node q232 q218
     have q234 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q218 q232) (@Cash.Proof.aj ℝ q8 q220 q233)
     let q235 := Cash.Proof.node q220 q233
     have q236 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q230) q235
     have q237 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q229 q231) q234 q236
     have q238 := Cash.Proof.preR (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q43)
     have q239 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨3, 0, 1⟩) (⟨0, 6, 0⟩) q238 rfl
     have q240 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsL ℝ q8 q23) rfl
     have q241 := Cash.Proof.preB (Nat.cast n) _ _ _ 2 1 (@Cash.Proof.epsR ℝ q8 q43)
     have q242 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) q241 rfl
     let q243 := Cash.Proof.leaf ⟨3, 0, 1⟩ q23
     let q244 := Cash.Proof.leaf ⟨0, 3, 1⟩ q104
     have q245 := Cash.Proof.mulL _ _ _ _ _ _ q240 q242 (@Cash.Proof.ajs ℝ q8 q243 q244)
     have q246 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.node q244 q243) (Cash.Proof.leaf ⟨0, 6, 0⟩ q55)
     have q247 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q224 q228 q237) (Cash.Proof.mulL _ _ _ _ _ _ q245 q239 q246) (@Cash.Proof.aj ℝ _ _ _)
     have q248 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 1 (@Cash.Proof.epsR ℝ q8 q43)
     have q249 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨3, 0, 1⟩) (⟨0, 6, 0⟩) q248 rfl
     have q250 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q8 q55) rfl
     have q251 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 2 (@Cash.Proof.epsR ℝ q8 q43)
     have q252 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) q251 rfl
     let q253 := Cash.Proof.leaf ⟨0, 4, 0⟩ q55
     let q254 := Cash.Proof.leaf ⟨0, 2, 0⟩ q104
     have q255 := Cash.Proof.mulR _ _ _ _ _ _ q250 q252 (@Cash.Proof.aj ℝ q8 q253 q254)
     let q256 := Cash.Proof.leaf ⟨0, 6, 0⟩ q50
     have q257 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.node q253 q254) q256
     have q258 := @Cash.Proof.aLeaf ℝ q8 q50 (⟨0, 3, 0⟩) (⟨0, 6, 0⟩) (⟨0, 9, 0⟩) rfl
     let q259 := Cash.Proof.leaf ⟨0, 9, 0⟩ q50
     have q260 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q259
     let q261 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q259
     have q262 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q258 q260) (@Cash.Proof.aj ℝ q8 q261 q235)
     have q263 := @Cash.Proof.aLeaf ℝ q8 q55 (⟨0, 6, 0⟩) (⟨0, 4, 0⟩) (⟨0, 10, 0⟩) rfl
     have q264 := @Cash.Proof.aLeaf ℝ q8 q104 (⟨0, 3, 1⟩) (⟨0, 2, 0⟩) (⟨0, 7, 1⟩) rfl
     let q265 := Cash.Proof.leaf ⟨0, 7, 1⟩ q104
     have q266 := Cash.Proof.left0 _ _ _ _ _ q264 (@Cash.Proof.aj ℝ q8 q265 q243)
     let q267 := Cash.Proof.leaf ⟨0, 10, 0⟩ q55
     let q268 := Cash.Proof.node q265 q243
     have q269 := Cash.Proof.both _ _ _ _ _ _ _ q263 q266 (@Cash.Proof.aj ℝ q8 q267 q268)
     have q270 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q261 q235) (Cash.Proof.node q267 q268)
     have q271 := Cash.Proof.mulL _ _ _ _ _ _ q247 (Cash.Proof.mulR _ _ _ _ _ _ q255 q249 q257) (Cash.Proof.both _ _ _ _ _ _ _ q262 q269 q270)
     have q272 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q273 := Cash.Proof.mLeaf _ _ _ (⟨0, 9, 0⟩) (⟨0, 2, 0⟩) (⟨18, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q50) rfl
     have q274 := Cash.Proof.mulL _ _ _ _ _ _ q272 q273 (@Cash.Proof.aj ℝ _ _ _)
     have q275 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q219) (@Eq.refl Bool true)
     have q276 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q43) rfl
     have q277 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q28) rfl
     have q278 := Cash.Proof.mulL _ _ _ _ _ _ q276 q277 (@Cash.Proof.aj ℝ _ _ q178)
     let q279 := Cash.Proof.leaf ⟨1, 0, 0⟩ q219
     let q280 := Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ q43) q178
     have q281 := Cash.Proof.mulL _ _ _ _ _ _ q275 q278 (@Cash.Proof.aj ℝ q8 q279 q280)
     let q282 := Cash.Proof.leaf ⟨18, 0, 0⟩ q50
     have q283 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q282) (Cash.Proof.node q279 q280)
     have q284 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨0, 2, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q55) rfl
     have q285 := Cash.Proof.mLeaf _ _ _ (⟨0, 7, 1⟩) (⟨0, 2, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q104) (@Eq.refl Bool true)
     have q286 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ q8 q23) rfl
     let q287 := Cash.Proof.leaf ⟨7, 0, 0⟩ q104
     have q288 := @Cash.Proof.aj ℝ q8 q287 (Cash.Proof.leaf ⟨0, 3, 0⟩ q23)
     let q289 := Cash.Proof.leaf ⟨20, 0, 0⟩ q55
     have q290 := @Cash.Proof.aj ℝ q8 q289 (Cash.Proof.node q287 (Cash.Proof.leaf ⟨0, 3, 0⟩ q23))
     have q291 := Cash.Proof.mulL _ _ _ _ _ _ q284 (Cash.Proof.mulL _ _ _ _ _ _ q285 q286 q288) q290
     have q292 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q274 q281 q283) q291 (@Cash.Proof.aj ℝ _ _ _)
     have q293 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q204 q271) q292
     have q295 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q296 := @Cash.Proof.cLeaf ℝ q8 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q297 := Cash.Proof.both _ _ _ _ _ _ _ q295 q296 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q298 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q27 _ _ (@Cash.Proof.normAtom ℝ q8 (Nat.cast n)) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ q27 _)) q297
     let q299 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q23)
     have q300 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q298 (@Cash.Proof.azl ℝ q8 q299)
     have q302 := fun (q294 : q5 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q300 q294
     have q304 := @Cash.Proof.ajs ℝ q8 q27 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     have q305 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Nat.cast n)) (@Cash.Proof.normNat ℝ q8 2) q304
     have q306 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q10) rfl
     have q307 := Cash.Proof.mulL _ _ _ _ _ _ q306 q13 (@Cash.Proof.aj ℝ _ _ q16)
     have q308 := Cash.Proof.normMul _ _ _ _ _ q305 (@Cash.Proof.normAtom ℝ q8 q9) q307
     have q309 := @Cash.Proof.cLeaf ℝ q8 q10 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q310 := Cash.Proof.both _ _ _ _ _ _ _ q309 q21 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q311 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (Cash.Proof.normNeg _ _ _ q308 q310) (@Cash.Proof.right0 ℝ _ _ q84 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q84))
     have q313 := fun (q303 : q5 * q9 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q311 q303
     have q314 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q5))
     have q316 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q317 := @Cash.Proof.cLeaf ℝ q8 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q318 := Cash.Proof.both _ _ _ _ _ _ _ q316 q317 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q319 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q320 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q23) rfl
     have q321 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q183 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q319 q320 q141)
     have q323 := fun (q315 : Cash.Proof.Holds Cash.Proof.Kind.eq q299) => have q322 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q315 q321 q318 :); (Cash.Proof.hfalse q322 :)
     have q324 := Or.resolve_left (Or.imp q302 q313 (And.right (And.right q314))) q323
     have q325 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q23) rfl
     have q326 := Cash.Proof.preR (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q10)
     have q327 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q326 rfl
     have q328 := Cash.Proof.mulL _ _ _ _ _ _ q325 q327 (@Cash.Proof.ajs ℝ q8 q27 q127)
     have q329 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q8 q10) rfl
     have q330 := Cash.Proof.mulL _ _ _ _ _ _ q184 q329 (@Cash.Proof.aj ℝ _ _ _)
     let q331 := Cash.Proof.leaf ⟨0, 2, 0⟩ q10
     let q332 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q331
     have q333 := @Cash.Proof.aj ℝ q8 q332 (Cash.Proof.node q127 q27)
     have q334 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q15) rfl
     have q335 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 1 (@Cash.Proof.epsR ℝ q8 q10)
     have q336 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q335 rfl
     have q337 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q27 q84 q84 q116 (Cash.Proof.node q116 q84) q334 q336 (@Cash.Proof.ajs ℝ q8 q84 q116)
     have q338 := @Cash.Proof.aLeaf ℝ q8 q15 (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) rfl
     have q339 := Cash.Proof.left0 _ _ _ _ _ q338 (@Cash.Proof.aj ℝ _ _ q27)
     let q340 := Cash.Proof.leaf ⟨0, 3, 0⟩ q15
     have q341 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q332 q116) (Cash.Proof.node q340 q27)
     have q342 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q332 q116) q339 q341
     have q343 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q330 q328 q333) q337 q342
     have q344 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q115) (@Eq.refl Bool true)
     have q345 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q10) rfl
     have q346 := Cash.Proof.mulL _ _ _ _ _ _ q206 q345 (@Cash.Proof.aj ℝ _ _ _)
     let q347 := Cash.Proof.leaf ⟨2, 0, 0⟩ q10
     let q348 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q347
     let q349 := Cash.Proof.leaf ⟨1, 0, 0⟩ q115
     have q350 := Cash.Proof.mulL _ _ _ _ _ _ q346 q344 (@Cash.Proof.aj ℝ q8 q348 q349)
     have q351 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q15) rfl
     have q352 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q23) rfl
     have q353 := Cash.Proof.mulL _ _ _ _ _ _ q351 q352 (@Cash.Proof.aj ℝ _ _ _)
     let q354 := Cash.Proof.leaf ⟨3, 0, 0⟩ q15
     have q355 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q348 q349) (Cash.Proof.node q354 (Cash.Proof.leaf ⟨0, 1, 0⟩ q23))
     have q356 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q324 q343) (Cash.Proof.mulL _ _ _ _ _ _ q350 q353 q355)
     have q357 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) rfl
     let q358 := Cash.Proof.node q282 q347
     have q359 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps) q358
     have q360 := Cash.Proof.both _ _ _ _ _ _ _ q357 (@Cash.Proof.aj ℝ q8 q282 q347) q359
     let q361 := Cash.Proof.node q279 q349
     have q362 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q279 q349) (@Cash.Proof.aj ℝ q8 q361 q280)
     let q363 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps) q358
     let q364 := Cash.Proof.node q361 q280
     have q365 := Cash.Proof.both _ _ _ _ _ _ _ q360 q362 (@Cash.Proof.aj ℝ q8 q363 q364)
     have q366 := @Cash.Proof.aLeaf ℝ q8 q23 (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) rfl
     let q367 := Cash.Proof.node q354 q287
     have q368 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q287 q354) q366 (@Cash.Proof.aj ℝ q8 q367 q179)
     let q369 := Cash.Proof.node q367 q179
     have q370 := Cash.Proof.left1 _ _ _ _ _ q368 (@Cash.Proof.aj ℝ q8 q289 q369)
     have q371 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q363 q364) (Cash.Proof.node q289 q369)
     have q372 := Cash.Proof.hadd _ _ _ _ _ q293 q356 (Cash.Proof.both _ _ _ _ _ _ _ q365 q370 q371)
     have q373 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) (⟨0, 4, 0⟩) rfl
     have q374 := @Cash.Proof.aLeaf ℝ q8 q50 (⟨1, 0, 0⟩) (⟨18, 0, 0⟩) (⟨19, 0, 0⟩) rfl
     let q375 := Cash.Proof.leaf ⟨19, 0, 0⟩ q50
     have q376 := Cash.Proof.right0 _ _ _ _ _ q374 (@Cash.Proof.aj ℝ q8 q375 q347)
     let q377 := Cash.Proof.node q375 q347
     have q378 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) q377
     have q379 := @Cash.Proof.aLeaf ℝ q8 q43 (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) (⟨12, 0, 0⟩) rfl
     let q380 := Cash.Proof.leaf ⟨12, 0, 0⟩ q43
     have q381 := Cash.Proof.right0 _ _ _ _ _ q379 (@Cash.Proof.aj ℝ q8 q380 q178)
     let q382 := Cash.Proof.node q380 q178
     have q383 := Cash.Proof.right1 _ _ _ _ _ q381 (@Cash.Proof.aj ℝ q8 q361 q382)
     let q384 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) q377
     let q385 := Cash.Proof.node q361 q382
     have q386 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q373 q376 q378) q383 (@Cash.Proof.aj ℝ q8 q384 q385)
     have q387 := @Cash.Proof.aLeaf ℝ q8 q55 (⟨4, 0, 0⟩) (⟨20, 0, 0⟩) (⟨24, 0, 0⟩) rfl
     let q388 := Cash.Proof.leaf ⟨24, 0, 0⟩ q55
     have q389 := Cash.Proof.right0 _ _ _ _ _ q387 (@Cash.Proof.aj ℝ q8 q388 q369)
     have q390 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q384 q385) (Cash.Proof.node q388 q369)
     have q391 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q204 q212) q372 (Cash.Proof.both _ _ _ _ _ _ _ q386 q389 q390)
     have q392 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsL ℝ q8 q28) rfl
     have q393 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) q216 rfl
     let q394 := Cash.Proof.leaf ⟨0, 1, 3⟩ q219
     have q395 := Cash.Proof.mulL _ _ _ _ _ _ q392 q393 (@Cash.Proof.ajs ℝ q8 q188 q394)
     have q396 := @Cash.Proof.aj ℝ q8 q222 (Cash.Proof.node q394 q188)
     have q397 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q184 q213 q214) q395 q396
     have q398 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) q226 rfl
     have q399 := Cash.Proof.mulR _ _ _ _ _ _ q225 q398 (@Cash.Proof.ajs ℝ q8 q232 q51)
     have q400 := @Cash.Proof.aLeaf ℝ q8 q50 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     let q401 := Cash.Proof.leaf ⟨0, 2, 0⟩ q50
     have q402 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q401
     let q403 := Cash.Proof.node q232 q188
     have q404 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q188 q232) (@Cash.Proof.aj ℝ q8 q394 q403)
     let q405 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q401
     let q406 := Cash.Proof.node q394 q403
     have q407 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q400 q402) q404 (@Cash.Proof.aj ℝ q8 q405 q406)
     have q408 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) q238 rfl
     have q409 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q241 rfl
     let q410 := Cash.Proof.leaf ⟨0, 1, 0⟩ q104
     have q411 := Cash.Proof.mulL _ _ _ _ _ _ q325 q409 (@Cash.Proof.ajs ℝ q8 q27 q410)
     let q412 := Cash.Proof.node q410 q27
     have q413 := Cash.Proof.mulL _ _ _ _ _ _ q411 q408 (@Cash.Proof.ajs ℝ q8 q412 q253)
     have q414 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q405 q406) (Cash.Proof.node q253 q412)
     have q415 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q397 q399 q407) q413 q414
     have q416 := @Cash.Proof.aLeaf ℝ q8 q50 (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨0, 6, 0⟩) rfl
     have q417 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q256
     let q418 := Cash.Proof.leaf ⟨0, 4, 0⟩ q50
     let q419 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q256
     have q420 := @Cash.Proof.left1 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q401 q418 q256 q419 q416 q417
     have q421 := Cash.Proof.left0 _ _ _ _ _ q420 (@Cash.Proof.aj ℝ q8 q419 q406)
     have q422 := @Cash.Proof.aLeaf ℝ q8 q55 (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (⟨0, 8, 0⟩) rfl
     have q423 := @Cash.Proof.aLeaf ℝ q8 q104 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     let q424 := Cash.Proof.node q254 q27
     have q425 := @Cash.Proof.left0 ℝ _ q410 q27 q410 q254 q424 q423 (@Cash.Proof.aj ℝ q8 q254 q27)
     let q426 := Cash.Proof.leaf ⟨0, 8, 0⟩ q55
     have q427 := Cash.Proof.both _ _ _ _ _ _ _ q422 q425 (@Cash.Proof.aj ℝ q8 q426 q424)
     have q428 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q419 q406) (Cash.Proof.node q426 q424)
     have q429 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) q248 rfl
     have q430 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) q251 rfl
     let q431 := Cash.Proof.node q253 q410
     have q432 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q188 q253 q253 q410 q431 q250 q430 (@Cash.Proof.aj ℝ q8 q253 q410)
     have q433 := Cash.Proof.mulR _ _ _ _ _ _ q432 q429 (@Cash.Proof.ajs ℝ q8 q431 q418)
     have q434 := Cash.Proof.mulL _ _ _ _ _ _ q415 q433 (Cash.Proof.both _ _ _ _ _ _ _ q421 q427 q428)
     have q435 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨4, 0, 0⟩) (⟨0, 24, 0⟩) (@Cash.Proof.epsR ℝ q8 q50) rfl
     have q436 := Cash.Proof.mulL _ _ _ _ _ _ q196 q435 (@Cash.Proof.aj ℝ _ _ _)
     have q437 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q219) rfl
     have q438 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q8 q43) rfl
     have q439 := Cash.Proof.mulL _ _ _ _ _ _ q438 q197 (@Cash.Proof.aj ℝ _ _ q29)
     let q440 := Cash.Proof.leaf ⟨0, 1, 0⟩ q219
     let q441 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ q43) q29
     have q442 := Cash.Proof.mulL _ _ _ _ _ _ q437 q439 (@Cash.Proof.aj ℝ q8 q440 q441)
     let q443 := Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 24, 0⟩ q50)
     let q444 := Cash.Proof.node q440 q441
     have q445 := Cash.Proof.mulL _ _ _ _ _ _ q436 q442 (@Cash.Proof.aj ℝ q8 q443 q444)
     have q446 := Cash.Proof.mLeaf _ _ _ (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q8 q55) rfl
     have q447 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q8 q104) rfl
     let q448 := Cash.Proof.leaf ⟨0, 8, 0⟩ q104
     have q449 := Cash.Proof.mulL _ _ _ _ _ _ q447 q195 (@Cash.Proof.aj ℝ q8 q448 q198)
     let q450 := Cash.Proof.leaf ⟨0, 32, 0⟩ q55
     let q451 := Cash.Proof.node q448 q198
     have q452 := Cash.Proof.mulL _ _ _ _ _ _ q446 q449 (@Cash.Proof.aj ℝ q8 q450 q451)
     have q453 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q443 q444) (Cash.Proof.node q450 q451)
     have q454 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q204 q434) (Cash.Proof.mulL _ _ _ _ _ _ q445 q452 q453)
     have q455 := @Cash.Proof.aLeaf ℝ q8 q50 (⟨1, 0, 0⟩) (⟨0, 24, 0⟩) (⟨0, 23, 0⟩) rfl
     let q456 := Cash.Proof.leaf ⟨0, 23, 0⟩ q50
     have q457 := Cash.Proof.left0 _ _ _ _ _ q455 (@Cash.Proof.aj ℝ q8 q456 q80)
     let q458 := Cash.Proof.node q456 q80
     have q459 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q458
     have q460 := @Cash.Proof.aLeaf ℝ q8 q43 (⟨2, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 14, 0⟩) rfl
     let q461 := Cash.Proof.leaf ⟨0, 14, 0⟩ q43
     have q462 := Cash.Proof.right0 _ _ _ _ _ q460 (@Cash.Proof.aj ℝ q8 q461 q29)
     let q463 := Cash.Proof.node q461 q29
     have q464 := Cash.Proof.right1 _ _ _ _ _ q462 (@Cash.Proof.aj ℝ q8 q440 q463)
     let q465 := Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q458
     let q466 := Cash.Proof.node q440 q463
     have q467 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q457 q459) q464 (@Cash.Proof.aj ℝ q8 q465 q466)
     have q468 := @Cash.Proof.aLeaf ℝ q8 q55 (⟨3, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 29, 0⟩) rfl
     let q469 := Cash.Proof.node q84 q448
     have q470 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q84 q448) (@Cash.Proof.aj ℝ q8 q469 q198)
     let q471 := Cash.Proof.leaf ⟨0, 29, 0⟩ q55
     let q472 := Cash.Proof.node q469 q198
     have q473 := Cash.Proof.both _ _ _ _ _ _ _ q468 q470 (@Cash.Proof.aj ℝ q8 q471 q472)
     have q474 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q465 q466) (Cash.Proof.node q471 q472)
     have q476 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have q477 := @Cash.Proof.aLeaf ℝ q8 q50 (⟨19, 0, 0⟩) (⟨0, 23, 0⟩) (⟨0, 4, 0⟩) rfl
     have q478 := @Cash.Proof.aLeaf ℝ q8 q10 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q479 := Cash.Proof.both _ _ _ _ _ _ _ q477 q478 (@Cash.Proof.aj ℝ q8 q418 q14)
     let q480 := Cash.Proof.node q418 q14
     have q481 := Cash.Proof.both _ _ _ _ _ _ _ q476 q479 (@Cash.Proof.azl ℝ q8 q480)
     have q482 := @Cash.Proof.cLeaf ℝ q8 q219 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q483 := @Cash.Proof.left0 ℝ _ q279 q349 q440 Cash.Proof.z q349 q482 (@Cash.Proof.azl ℝ q8 q349)
     have q484 := @Cash.Proof.aLeaf ℝ q8 q43 (⟨12, 0, 0⟩) (⟨0, 14, 0⟩) (⟨0, 2, 0⟩) rfl
     have q485 := @Cash.Proof.cLeaf ℝ q8 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q486 := Cash.Proof.both _ _ _ _ _ _ _ q484 q485 (@Cash.Proof.azr ℝ q8 q49)
     let q487 := Cash.Proof.node q349 q49
     have q488 := @Cash.Proof.both ℝ _ q361 q382 q440 q463 q349 q49 q487 q483 q486 (@Cash.Proof.aj ℝ q8 q349 q49)
     have q489 := Cash.Proof.both _ _ _ _ _ _ _ q481 q488 (@Cash.Proof.aj ℝ q8 q480 q487)
     have q490 := @Cash.Proof.aLeaf ℝ q8 q55 (⟨24, 0, 0⟩) (⟨0, 29, 0⟩) (⟨0, 5, 0⟩) rfl
     have q491 := @Cash.Proof.cLeaf ℝ q8 q23 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have q492 := @Cash.Proof.aLeaf ℝ q8 q15 (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) rfl
     have q493 := @Cash.Proof.aLeaf ℝ q8 q104 (⟨7, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 1, 0⟩) rfl
     let q494 := Cash.Proof.leaf ⟨2, 0, 0⟩ q15
     have q495 := Cash.Proof.both _ _ _ _ _ _ _ q492 q493 (@Cash.Proof.aj ℝ q8 q494 q410)
     let q496 := Cash.Proof.node q494 q410
     have q497 := Cash.Proof.both _ _ _ _ _ _ _ q495 q491 (@Cash.Proof.azr ℝ q8 q496)
     let q498 := Cash.Proof.leaf ⟨0, 5, 0⟩ q55
     have q499 := Cash.Proof.both _ _ _ _ _ _ _ q490 q497 (@Cash.Proof.aj ℝ q8 q498 q496)
     have q500 := Cash.Proof.both _ _ _ _ _ _ _ q489 q499 (@Cash.Proof.aj ℝ _ _ _)
     have q502 := @Cash.Proof.cLeaf ℝ q8 q50 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q503 := Cash.Proof.both _ _ _ _ _ _ _ q502 q67 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q504 := @Cash.Proof.cLeaf ℝ q8 q115 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q505 := @Cash.Proof.cLeaf ℝ q8 q43 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q506 := @Cash.Proof.both ℝ _ q116 q82 q349 q49 Cash.Proof.z Cash.Proof.z Cash.Proof.z q504 q505 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q507 := @Cash.Proof.both ℝ _ q122 q123 q480 q487 Cash.Proof.z Cash.Proof.z Cash.Proof.z q503 q506 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q508 := @Cash.Proof.cLeaf ℝ q8 q55 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
     have q509 := @Cash.Proof.cLeaf ℝ q8 q15 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q510 := @Cash.Proof.cLeaf ℝ q8 q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q511 := @Cash.Proof.both ℝ _ q127 q105 q494 q410 Cash.Proof.z Cash.Proof.z Cash.Proof.z q509 q510 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q512 := @Cash.Proof.both ℝ _ q129 q130 q498 q496 Cash.Proof.z Cash.Proof.z Cash.Proof.z q508 q511 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     let q513 := Cash.Proof.node q480 q487
     let q514 := Cash.Proof.node q498 q496
     have q515 := @Cash.Proof.both ℝ _ q132 q133 q513 q514 Cash.Proof.z Cash.Proof.z Cash.Proof.z q507 q512 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q517 := fun (q78 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q83 q85)) => have q136 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q90 q78 q135 :); have q475 := (Cash.Proof.hadd _ _ _ _ _ q78 q454
       (Cash.Proof.both _ _ _ _ _ _ _ q467 q473 q474) :); have q501 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q391 q475 q500 :);
       have q516 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q136 q501 q515 :); (Cash.Proof.hfalse q516 :)
     let q519 := Cash.Proof.node q73 q74
     have q520 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 q50) rfl
     have q521 := Cash.Proof.mulR _ _ _ _ _ _ q520 q11 (@Cash.Proof.aj ℝ q8 q51 q14)
     have q522 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q8 q43) rfl
     have q523 := @Cash.Proof.mulR ℝ _ q71 q49 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q71 q49 q73 q521 q522 (@Cash.Proof.aj ℝ q8 q71 q49)
     have q524 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsL ℝ q8 q55) rfl
     have q525 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q15) rfl
     have q526 := Cash.Proof.mulR _ _ _ _ _ _ q524 q525 (@Cash.Proof.aj ℝ q8 q56 q16)
     have q527 := @Cash.Proof.mulR ℝ _ q73 q74 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q73 q74 q519 q523 q526 (@Cash.Proof.aj ℝ q8 q73 q74)
     have q528 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q53 rfl
     have q529 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q102 rfl
     let q530 := Cash.Proof.node q16 q410
     have q531 := @Cash.Proof.mulR ℝ _ q51 q14 q27 q410 q16 q530 q529 q13 (@Cash.Proof.ajs ℝ q8 q410 q16)
     let q532 := Cash.Proof.leaf ⟨0, 2, 0⟩ q55
     have q533 := Cash.Proof.mulR _ _ _ _ _ _ q531 q528 (@Cash.Proof.ajs ℝ q8 q530 q532)
     have q534 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 3, 0⟩) q110 rfl
     have q535 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q112 rfl
     let q536 := Cash.Proof.node q230 q349
     have q537 := @Cash.Proof.mulR ℝ _ q56 q16 q27 q230 q349 q536 q534 q535 (@Cash.Proof.aj ℝ q8 q230 q349)
     have q538 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.node q532 q530) q536
     have q539 := @Cash.Proof.aLeaf ℝ q8 q50 (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) (⟨0, 4, 0⟩) rfl
     have q540 := @Cash.Proof.left0 ℝ _ q51 q14 q230 q418 q480 q539 (@Cash.Proof.aj ℝ q8 q418 q14)
     have q541 := @Cash.Proof.both ℝ _ q71 q49 q230 q349 q480 q487 q513 q540 (@Cash.Proof.ajs ℝ q8 q49 q349) (@Cash.Proof.aj ℝ q8 q480 q487)
     have q542 := @Cash.Proof.aLeaf ℝ q8 q55 (⟨0, 3, 0⟩) (⟨0, 2, 0⟩) (⟨0, 5, 0⟩) rfl
     have q543 := @Cash.Proof.aLeaf ℝ q8 q15 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q544 := Cash.Proof.right0 _ _ _ _ _ q543 (@Cash.Proof.aj ℝ q8 q494 q410)
     have q545 := @Cash.Proof.both ℝ _ q56 q16 q532 q530 q498 q496 q514 q542 q544 (@Cash.Proof.aj ℝ q8 q498 q496)
     have q546 := @Cash.Proof.both ℝ _ q73 q74 q536 (Cash.Proof.node q532 q530) q513 q514 (Cash.Proof.node q513 q514) q541 q545 (@Cash.Proof.aj ℝ q8 q513 q514)
     have q547 := Cash.Proof.mulL _ _ _ _ _ _ q527 (Cash.Proof.mulR _ _ _ _ _ _ q533 q537 q538) q546
     have q549 := @Cash.Proof.aLeaf ℝ q8 q43 (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) (⟨0, 6, 0⟩) rfl
     let q550 := Cash.Proof.node q401 q14
     have q551 := @Cash.Proof.right0 ℝ _ q51 q14 q51 q401 q550 q400 (@Cash.Proof.aj ℝ q8 q401 q14)
     have q552 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q550
     let q553 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q550
     let q554 := Cash.Proof.leaf ⟨0, 6, 0⟩ q43
     have q555 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q551 q552) q549 (@Cash.Proof.aj ℝ q8 q553 q554)
     have q556 := @Cash.Proof.aLeaf ℝ q8 q55 (⟨0, 4, 0⟩) (⟨0, 3, 0⟩) (⟨0, 7, 0⟩) rfl
     let q557 := Cash.Proof.leaf ⟨0, 7, 0⟩ q55
     have q558 := Cash.Proof.right0 _ _ _ _ _ q556 (@Cash.Proof.aj ℝ q8 q557 q16)
     have q559 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q553 q554) (Cash.Proof.node q557 q16)
     have q561 := Cash.Proof.mLeaf _ _ _ (⟨0, 9, 0⟩) (⟨2, 0, 0⟩) (⟨0, 18, 0⟩) (@Cash.Proof.epsR ℝ q8 q50) rfl
     have q562 := Cash.Proof.mulL _ _ _ _ _ _ q319 q561 (@Cash.Proof.aj ℝ _ _ _)
     have q563 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q219) rfl
     have q564 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q8 q43) rfl
     have q565 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q28) rfl
     have q566 := Cash.Proof.mulL _ _ _ _ _ _ q564 q565 (@Cash.Proof.aj ℝ _ _ q29)
     let q567 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ q43) q29
     have q568 := Cash.Proof.mulL _ _ _ _ _ _ q563 q566 (@Cash.Proof.aj ℝ q8 q440 q567)
     let q569 := Cash.Proof.leaf ⟨0, 18, 0⟩ q50
     let q570 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q569
     let q571 := Cash.Proof.node q440 q567
     have q572 := Cash.Proof.mulL _ _ _ _ _ _ q562 q568 (@Cash.Proof.aj ℝ q8 q570 q571)
     have q573 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨2, 0, 0⟩) (⟨0, 20, 0⟩) (@Cash.Proof.epsR ℝ q8 q55) rfl
     have q574 := Cash.Proof.mLeaf _ _ _ (⟨0, 7, 1⟩) (⟨2, 0, 0⟩) (⟨0, 7, 0⟩) (@Cash.Proof.epsR ℝ q8 q104) rfl
     have q575 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 1⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q23) rfl
     let q576 := Cash.Proof.leaf ⟨0, 7, 0⟩ q104
     have q577 := @Cash.Proof.aj ℝ q8 q576 (Cash.Proof.leaf ⟨3, 0, 0⟩ q23)
     let q578 := Cash.Proof.leaf ⟨0, 20, 0⟩ q55
     let q579 := Cash.Proof.node q576 (Cash.Proof.leaf ⟨3, 0, 0⟩ q23)
     have q580 := Cash.Proof.mulL _ _ _ _ _ _ q573 (Cash.Proof.mulL _ _ _ _ _ _ q574 q575 q577) (@Cash.Proof.aj ℝ q8 q578 q579)
     have q581 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q570 q571) (Cash.Proof.node q578 q579)
     have q582 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q204 q271) (Cash.Proof.mulL _ _ _ _ _ _ q572 q580 q581)
     have q583 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
     let q584 := Cash.Proof.node q569 q331
     have q585 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q584
     have q586 := Cash.Proof.both _ _ _ _ _ _ _ q583 (@Cash.Proof.aj ℝ q8 q569 q331) q585
     let q587 := Cash.Proof.node q440 q116
     have q588 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q440 q116) (@Cash.Proof.aj ℝ q8 q587 q567)
     let q589 := Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q584
     let q590 := Cash.Proof.node q587 q567
     have q591 := Cash.Proof.both _ _ _ _ _ _ _ q586 q588 (@Cash.Proof.aj ℝ q8 q589 q590)
     have q592 := @Cash.Proof.aLeaf ℝ q8 q23 (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) rfl
     let q593 := Cash.Proof.node q340 q576
     have q594 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q576 q340) q592 (@Cash.Proof.aj ℝ q8 q593 q198)
     let q595 := Cash.Proof.node q593 q198
     have q596 := Cash.Proof.left1 _ _ _ _ _ q594 (@Cash.Proof.aj ℝ q8 q578 q595)
     have q597 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q589 q590) (Cash.Proof.node q578 q595)
     have q598 := Cash.Proof.hadd _ _ _ _ _ q582 (Cash.Proof.heqMul _ _ _ q324 q343) (Cash.Proof.both _ _ _ _ _ _ _ q591 q596 q597)
     have q599 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨4, 0, 0⟩) rfl
     have q600 := @Cash.Proof.aLeaf ℝ q8 q50 (⟨0, 2, 0⟩) (⟨0, 18, 0⟩) (⟨0, 20, 0⟩) rfl
     have q601 := @Cash.Proof.aLeaf ℝ q8 q10 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
     have q602 := Cash.Proof.both _ _ _ _ _ _ _ q600 q601 (@Cash.Proof.aj ℝ _ _ q80)
     let q603 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 20, 0⟩ q50) q80
     have q604 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q603
     have q605 := @Cash.Proof.aLeaf ℝ q8 q43 (⟨0, 6, 0⟩) (⟨0, 8, 0⟩) (⟨0, 14, 0⟩) rfl
     have q606 := Cash.Proof.right0 _ _ _ _ _ q605 (@Cash.Proof.aj ℝ q8 q461 q29)
     have q607 := Cash.Proof.right1 _ _ _ _ _ q606 (@Cash.Proof.aj ℝ q8 q587 q463)
     have q608 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q603) (Cash.Proof.node q587 q463)
     have q609 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q599 q602 q604) q607 q608
     have q610 := @Cash.Proof.aLeaf ℝ q8 q55 (⟨0, 7, 0⟩) (⟨0, 20, 0⟩) (⟨0, 27, 0⟩) rfl
     have q611 := @Cash.Proof.aLeaf ℝ q8 q15 (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 2, 0⟩) rfl
     let q612 := Cash.Proof.node q127 q576
     have q613 := @Cash.Proof.right0 ℝ _ q340 q576 q16 q127 q612 q611 (@Cash.Proof.aj ℝ q8 q127 q576)
     have q614 := Cash.Proof.right0 _ _ _ _ _ q613 (@Cash.Proof.aj ℝ q8 q612 q198)
     let q615 := Cash.Proof.leaf ⟨0, 27, 0⟩ q55
     let q616 := Cash.Proof.node q612 q198
     have q617 := Cash.Proof.both _ _ _ _ _ _ _ q610 q614 (@Cash.Proof.aj ℝ q8 q615 q616)
     have q618 := Cash.Proof.both _ _ _ _ _ _ _ q609 q617 (@Cash.Proof.aj ℝ _ _ _)
     have q620 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q621 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨0, 4, 0⟩) (⟨24, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q50) rfl
     have q622 := Cash.Proof.mulL _ _ _ _ _ _ q620 q621 (@Cash.Proof.aj ℝ _ _ _)
     have q623 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q219) rfl
     have q624 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q43) rfl
     have q625 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q28) rfl
     have q626 := Cash.Proof.mulL _ _ _ _ _ _ q624 q625 (@Cash.Proof.aj ℝ _ _ q178)
     let q627 := Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ q43) q178
     have q628 := Cash.Proof.mulL _ _ _ _ _ _ q623 q626 (@Cash.Proof.aj ℝ q8 q279 q627)
     let q629 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨24, 0, 0⟩ q50)
     let q630 := Cash.Proof.node q279 q627
     have q631 := Cash.Proof.mulL _ _ _ _ _ _ q622 q628 (@Cash.Proof.aj ℝ q8 q629 q630)
     have q632 := Cash.Proof.mLeaf _ _ _ (⟨0, 8, 0⟩) (⟨0, 4, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q55) rfl
     have q633 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q104) rfl
     have q634 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q8 q23) rfl
     let q635 := Cash.Proof.leaf ⟨8, 0, 0⟩ q104
     have q636 := Cash.Proof.mulL _ _ _ _ _ _ q633 q634 (@Cash.Proof.aj ℝ q8 q635 q179)
     let q637 := Cash.Proof.leaf ⟨32, 0, 0⟩ q55
     let q638 := Cash.Proof.node q635 q179
     have q639 := Cash.Proof.mulL _ _ _ _ _ _ q632 q636 (@Cash.Proof.aj ℝ q8 q637 q638)
     have q640 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q629 q630) (Cash.Proof.node q637 q638)
     have q641 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q204 q434) (Cash.Proof.mulL _ _ _ _ _ _ q631 q639 q640)
     have q642 := @Cash.Proof.cLeaf ℝ q8 q219 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q643 := @Cash.Proof.left0 ℝ _ q440 q116 q279 Cash.Proof.z q116 q642 (@Cash.Proof.azl ℝ q8 q116)
     have q644 := @Cash.Proof.aLeaf ℝ q8 q43 (⟨0, 14, 0⟩) (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q645 := Cash.Proof.both _ _ _ _ _ _ _ q644 q153 (@Cash.Proof.azr ℝ q8 q82)
     have q646 := Cash.Proof.both _ _ _ _ _ _ _ q643 q645 (@Cash.Proof.aj ℝ q8 q116 q82)
     have q647 := @Cash.Proof.aLeaf ℝ q8 q50 (⟨0, 20, 0⟩) (⟨24, 0, 0⟩) (⟨4, 0, 0⟩) rfl
     have q648 := Cash.Proof.left0 _ _ _ _ _ q647 (@Cash.Proof.aj ℝ q8 q120 q80)
     have q649 := Cash.Proof.both _ _ _ _ _ _ _ q152 q648 (@Cash.Proof.azl ℝ q8 q122)
     have q650 := Cash.Proof.both _ _ _ _ _ _ _ q649 q646 (@Cash.Proof.aj ℝ q8 q122 q123)
     have q651 := @Cash.Proof.aLeaf ℝ q8 q55 (⟨0, 27, 0⟩) (⟨32, 0, 0⟩) (⟨5, 0, 0⟩) rfl
     have q652 := @Cash.Proof.aLeaf ℝ q8 q104 (⟨0, 7, 0⟩) (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) rfl
     have q653 := @Cash.Proof.left1 ℝ _ q127 q576 q635 q105 q130 q652 (@Cash.Proof.aj ℝ q8 q127 q105)
     have q654 := @Cash.Proof.both ℝ _ q612 q198 q635 q179 q130 Cash.Proof.z q130 q653 q155 (@Cash.Proof.azr ℝ q8 q130)
     have q655 := @Cash.Proof.both ℝ _ q615 q616 q637 q638 q129 q130 q133 q651 q654 (@Cash.Proof.aj ℝ q8 q129 q130)
     have q656 := Cash.Proof.both _ _ _ _ _ _ _ q650 q655 (@Cash.Proof.aj ℝ q8 q132 q133)
     have q658 := @Cash.Proof.cLeaf ℝ q8 q50 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have q659 := Cash.Proof.both _ _ _ _ _ _ _ q658 q20 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q660 := @Cash.Proof.cLeaf ℝ q8 q115 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q661 := @Cash.Proof.both ℝ _ q349 q49 q116 q82 Cash.Proof.z Cash.Proof.z Cash.Proof.z q660 q61 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q662 := @Cash.Proof.both ℝ _ q480 q487 q122 q123 Cash.Proof.z Cash.Proof.z Cash.Proof.z q659 q661 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q663 := @Cash.Proof.cLeaf ℝ q8 q55 (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
     have q664 := @Cash.Proof.cLeaf ℝ q8 q15 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q665 := @Cash.Proof.cLeaf ℝ q8 q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q666 := @Cash.Proof.both ℝ _ q494 q410 q127 q105 Cash.Proof.z Cash.Proof.z Cash.Proof.z q664 q665 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q667 := @Cash.Proof.both ℝ _ q498 q496 q129 q130 Cash.Proof.z Cash.Proof.z Cash.Proof.z q663 q666 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q668 := @Cash.Proof.both ℝ _ q513 q514 q132 q133 Cash.Proof.z Cash.Proof.z Cash.Proof.z q662 q667 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q670 := fun (q518 : Cash.Proof.Holds Cash.Proof.Kind.gt q519) => have q548 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q90 q518 q547 :); have q560 := (Cash.Proof.hadd _ _ _ _ _ q204 q518
       (Cash.Proof.both _ _ _ _ _ _ _ q555 q558 q559) :); have q619 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q560 q598 q618 :); have q657 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q619 q641 q656 :);
       have q669 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q548 q657 q668 :); (Cash.Proof.hfalse q669 :)
     have q672 := fun (q1 : ¬q4 = q6) => Or.elim (Or.imp q65 q77 (Cash.Proof.neCases _ _ _ q1)) q517 q670
     exact Classical.byContradiction q672)

set_option maxHeartbeats 4000000 in
lemma poleTerm (n : ℕ) (hn : 0 < n) :
    Moment n (fun x ↦ (1-x)*log x) (-(1/(n+1) + 1/(n+2))) := by
  have hl : Moment n log (-((n+2)/(n+1))) :=
    ⟨(continuous_power_log n hn).continuousOn, by
      simp [integral_power_log n hn]
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q3 : ℝ := Nat.cast n + 1
       let q4 := q3 ^ 2
       let q5 := (Nat.cast n + 2) * (Nat.cast n + 1) * (-1 / q4)
       let q6 := -((Nat.cast n + 2) / q3)
       let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       let q9 := q3⁻¹
       let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
       have q11 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q10) (@Eq.refl Bool true)
       have q12 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q10)
       have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 (@Eq.refl Bool true)
       let q14 := Cash.Proof.leaf ⟨2, 0, 0⟩ q10
       let q15 := Cash.Proof.pre (Nat.cast n) 1 q10
       let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
       have q17 := Cash.Proof.mulL _ _ _ _ _ _ q11 q13 (@Cash.Proof.aj ℝ q8 q14 q16)
       have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q8 q9) q17
       have q19 := Eq.trans (@Cash.Rules.div_rule ℝ q8 (Nat.cast n + 2) q3) q18
       have q20 := @Cash.Proof.cLeaf ℝ q8 q10 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q21 := @Cash.Proof.cLeaf ℝ q8 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q22 := Cash.Proof.leaf ⟨0, 2, 0⟩ q10
       let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
       have q24 := @Cash.Proof.both ℝ _ q14 q16 q22 q23 Cash.Proof.z Cash.Proof.z Cash.Proof.z q20 q21 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
       let q25 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
       have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q25) rfl
       have q27 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
       have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
       let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
       let q30 : ℝ := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 2 Cash.Proof.eps)
       have q31 := Cash.Proof.mulR _ _ _ _ _ _ q26 q28 (@Cash.Proof.ajs ℝ q8 q29 q30)
       have q32 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
       have q33 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q25) rfl
       have q34 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q25)
       have q35 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q30
       have q36 := @Cash.Proof.aLeaf ℝ q8 q25 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
       have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.aj ℝ _ _ _)
       have q38 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q32 q33 q34) q31 q37
       have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
         (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q38
       have q40 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q8) q40
       let q42 := q4⁻¹
       let q43 := Cash.Proof.pre q42 1 Cash.Proof.eps
       have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 q43) (@Eq.refl Bool true)
       have q45 := Cash.Proof.normMul _ _ _ _ _ q41 (@Cash.Proof.normAtom ℝ q8 q42) q44
       have q46 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q8 q43) rfl
       have q47 := Cash.Proof.preL (Nat.cast n) _ _ _ 2 (@Cash.Proof.epsL ℝ q8 q43)
       have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q47 rfl
       let q49 := Cash.Proof.leaf ⟨0, 2, 0⟩ q43
       let q50 := Cash.Proof.pre (Nat.cast n) 2 q43
       let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
       have q52 := Cash.Proof.mulL _ _ _ _ _ _ q46 q48 (@Cash.Proof.ajs ℝ q8 q49 q51)
       have q53 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q43)
       have q54 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) q53 rfl
       let q55 := Cash.Proof.pre (Nat.cast n) 1 q43
       let q56 := Cash.Proof.leaf ⟨0, 3, 0⟩ q55
       have q57 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q51 q49) q56
       have q58 := Cash.Proof.normMul _ _ _ _ _ q39 (Eq.trans (@Cash.Rules.div_rule ℝ q8 (-1) q4) q45) (Cash.Proof.mulL _ _ _ _ _ _ q52 q54 q57)
       have q59 := @Cash.Proof.cLeaf ℝ q8 q55 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
       have q60 := @Cash.Proof.cLeaf ℝ q8 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q61 := @Cash.Proof.cLeaf ℝ q8 q43 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
       let q63 := Cash.Proof.leaf ⟨2, 0, 0⟩ q43
       have q64 := @Cash.Proof.both ℝ _ q51 q49 q62 q63 Cash.Proof.z Cash.Proof.z Cash.Proof.z q60 q61 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
       have q65 := Cash.Proof.both _ _ _ _ _ _ _ q64 q59 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
       have q66 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q19 q24) (Cash.Proof.normNeg _ _ _ q58 q65) (@Cash.Proof.both ℝ _ q22 q23 _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q62 q63 q22 _ _ (@Cash.Proof.ajs ℝ _ q22 q62)
         (@Cash.Proof.aj ℝ _ _ q63)) (@Cash.Proof.ajs ℝ _ q23 _) (@Cash.Proof.aj ℝ _ _ _))
       have q67 := fun (q7 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q6) => Cash.Proof.certify _ _ _ _ q66 q7
       have q69 := @Cash.Proof.cLeaf ℝ q8 q10 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q70 := @Cash.Proof.cLeaf ℝ q8 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q71 := @Cash.Proof.both ℝ _ q22 q23 q14 q16 Cash.Proof.z Cash.Proof.z Cash.Proof.z q69 q70 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
       have q72 := @Cash.Proof.normNeg ℝ _ q6 (Cash.Proof.node q22 q23) (Cash.Proof.node q14 q16) (Cash.Proof.normNeg _ _ _ q19 q24) q71
       let q73 := Cash.Proof.node q51 q14
       have q74 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q51 q14) (@Cash.Proof.aj ℝ q8 q73 q49)
       have q75 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q73 q49) (Cash.Proof.node q56 q16)
       have q76 := Cash.Proof.both _ _ _ _ _ _ _ q74 (@Cash.Proof.aj ℝ q8 q56 q16) q75
       have q78 := fun (q68 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q5) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q58 q72 q76) q68
       let q80 := Cash.Proof.node q62 q22
       let q81 := Cash.Proof.leaf ⟨3, 0, 0⟩ q55
       have q83 := @Cash.Proof.cLeaf ℝ q8 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q84 := Cash.Proof.both _ _ _ _ _ _ _ q40 q83 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
       have q85 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q29 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ q8) (@Cash.Proof.ajs ℝ _ q29 _)) q84
       let q86 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q25)
       have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q85 (@Cash.Proof.azl ℝ q8 q86)
       have q89 := fun (q82 : q3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q87 q82
       have q91 := @Cash.Proof.ajs ℝ q8 q29 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
       have q92 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Nat.cast n)) (@Cash.Proof.normOne ℝ q8) q91
       have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q10) rfl
       let q94 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
       have q95 := Cash.Proof.mulL _ _ _ _ _ _ q93 q13 (@Cash.Proof.aj ℝ q8 q94 q16)
       have q96 := Cash.Proof.normMul _ _ _ _ _ q92 (@Cash.Proof.normAtom ℝ q8 q9) q95
       have q97 := @Cash.Proof.cLeaf ℝ q8 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q98 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
       have q99 := @Cash.Proof.both ℝ _ q94 q16 q98 q23 Cash.Proof.z Cash.Proof.z Cash.Proof.z q97 q21 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
       have q100 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (Cash.Proof.normNeg _ _ _ q96 q99) (@Cash.Proof.right0 ℝ _ q98 q23 _ _ _ (@Cash.Proof.aj ℝ _ _ q98) (@Cash.Proof.aj ℝ _ _ q23))
       have q102 := fun (q90 : q3 * q9 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q100 q90
       have q103 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q3))
       have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
       have q106 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q105
       have q107 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
       have q108 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q8) (@Cash.Proof.normOne ℝ q8) q107
       have q109 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q108 q40
       have q110 := @Cash.Proof.ajs ℝ q8 q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
       have q111 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Nat.cast n)) q109 q110
       have q112 := @Cash.Proof.sendGap ℝ q8 ℕ (Cash.embeddingNat ℝ) 0 n rfl hn
       have q113 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q114 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q29
       have q115 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q106 (Cash.Proof.certify _ _ _ _ q111 q112) (Cash.Proof.right0 _ _ _ _ _ q113 q114)
       have q116 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q117 := @Cash.Proof.cLeaf ℝ q8 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q118 := Cash.Proof.both _ _ _ _ _ _ _ q116 q117 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
       have q120 := fun (q104 : Cash.Proof.Holds Cash.Proof.Kind.eq q86) => have q119 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q104 q115 q118 :); (Cash.Proof.hfalse q119 :)
       have q121 := Or.resolve_left (Or.imp q89 q102 (And.right (And.right q103))) q120
       have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q10) rfl
       have q123 := @Cash.Proof.preR ℝ _ q42 q10 Cash.Proof.eps q10 1 (@Cash.Proof.epsR ℝ q8 q10)
       let q124 := Cash.Proof.pre q42 1 q10
       have q125 := @Cash.Proof.preR ℝ _ (Nat.cast n) q10 q43 q124 2 q123
       have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q125 (@Eq.refl Bool true)
       let q127 := Cash.Proof.pre (Nat.cast n) 2 q124
       let q128 := Cash.Proof.leaf ⟨1, 0, 0⟩ q127
       have q129 := Cash.Proof.mulR _ _ _ _ _ _ q122 q126 (@Cash.Proof.ajs ℝ q8 q98 q128)
       have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
       have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 q50) (@Eq.refl Bool true)
       have q132 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q51
       have q133 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q51 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q51 (Cash.Proof.node (Cash.Proof.leaf
         ⟨1, 0, 0⟩ Cash.Proof.eps) q51) q130 q131 q132
       have q134 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q128
       let q135 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q128
       let q136 := Cash.Proof.node q51 q98
       have q137 := Cash.Proof.both _ _ _ _ _ _ _ q134 (@Cash.Proof.aj ℝ q8 q51 q98) (@Cash.Proof.aj ℝ q8 q135 q136)
       have q138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 q43) rfl
       have q139 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q123 rfl
       let q140 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
       let q141 := Cash.Proof.leaf ⟨1, 0, 0⟩ q124
       have q142 := Cash.Proof.mulL _ _ _ _ _ _ q138 q139 (@Cash.Proof.ajs ℝ q8 q140 q141)
       let q143 := Cash.Proof.node q135 q136
       let q144 := Cash.Proof.node q141 q140
       have q145 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q133 q129 q137) q142 (@Cash.Proof.aj ℝ q8 q143 q144)
       have q146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q8 q55) (@Eq.refl Bool true)
       have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preR (Nat.cast n) _ _ _ 1 q123) (@Eq.refl Bool true)
       let q148 := Cash.Proof.leaf ⟨0, 2, 0⟩ q55
       let q149 := Cash.Proof.pre (Nat.cast n) 1 q124
       let q150 := Cash.Proof.leaf ⟨2, 0, 0⟩ q149
       have q151 := Cash.Proof.mulL _ _ _ _ _ _ q146 q147 (@Cash.Proof.ajs ℝ q8 q148 q150)
       have q152 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q143 q144) (Cash.Proof.node q150 q148)
       have q153 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q123) (@Eq.refl Bool true)
       have q154 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q15) (@Eq.refl Bool true)
       have q155 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB (Nat.cast n) _ _ _ 1 2 q123) (@Eq.refl Bool true)
       let q156 := Cash.Proof.pre (Nat.cast n) 3 q124
       let q157 := Cash.Proof.leaf ⟨1, 0, 0⟩ q156
       have q158 := Cash.Proof.mulR _ _ _ _ _ _ q154 q155 (@Cash.Proof.aj ℝ q8 q23 q157)
       let q159 := Cash.Proof.node q23 q157
       let q160 := Cash.Proof.leaf ⟨1, 0, 0⟩ q149
       have q161 := Cash.Proof.mulR _ _ _ _ _ _ q158 q153 (@Cash.Proof.ajs ℝ q8 q159 q160)
       have q162 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preB (Nat.cast n) _ _ _ 1 1 q123) (@Eq.refl Bool true)
       have q163 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.node q160 q159) (Cash.Proof.leaf ⟨2, 0, 0⟩ q127)
       have q164 := @Cash.Proof.aLeaf ℝ q8 q127 (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) rfl
       let q165 := Cash.Proof.leaf ⟨3, 0, 0⟩ q127
       have q166 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q165
       let q167 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q165
       have q168 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q164 q166) (@Cash.Proof.aj ℝ q8 q167 q136)
       let q169 := Cash.Proof.node q167 q136
       have q170 := Cash.Proof.left0 _ _ _ _ _ q168 (@Cash.Proof.aj ℝ q8 q169 q144)
       have q171 := @Cash.Proof.aLeaf ℝ q8 q149 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
       let q172 := Cash.Proof.leaf ⟨3, 0, 0⟩ q149
       have q173 := Cash.Proof.left0 _ _ _ _ _ q171 (@Cash.Proof.aj ℝ q8 q172 q148)
       let q174 := Cash.Proof.node q172 q148
       have q175 := Cash.Proof.right0 _ _ _ _ _ q173 (@Cash.Proof.aj ℝ q8 q174 q159)
       have q176 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q169 q144) (Cash.Proof.node q174 q159)
       have q177 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q145 q151 q152) (Cash.Proof.mulR _ _ _ _ _ _ q161 q162 q163) (Cash.Proof.both _ _ _ _ _ _ _ q170 q175 q176)
       have q179 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q25) rfl
       have q180 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q30
       have q181 := @Cash.Proof.aLeaf ℝ q8 q25 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
       have q182 := Cash.Proof.both _ _ _ _ _ _ _ q180 q181 (@Cash.Proof.aj ℝ _ _ _)
       have q183 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q130 q179 q114) q31 q182
       have q184 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q92) q183
       have q185 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Nat.cast n) 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q186 := Cash.Proof.both _ _ _ _ _ _ _ q40 q185 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
       have q187 := @Cash.Proof.cLeaf ℝ q8 q25 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q188 := Cash.Proof.both _ _ _ _ _ _ _ q186 q187 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
       have q189 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (Cash.Proof.normNeg _ _ _ q184 q188) (@Cash.Proof.azl ℝ _ _)
       have q191 := fun (q178 : q4 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q189 q178
       have q193 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q53 rfl
       have q194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q43) rfl
       have q195 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
       let q196 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
       have q197 := Cash.Proof.mulL _ _ _ _ _ _ q194 q195 (@Cash.Proof.ajs ℝ q8 q196 q62)
       let q198 := Cash.Proof.leaf ⟨2, 0, 0⟩ q55
       have q199 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q62 q196) q198
       have q200 := Cash.Proof.normMul _ _ _ _ _ q184 (@Cash.Proof.normAtom ℝ q8 q42) (Cash.Proof.mulL _ _ _ _ _ _ q197 q193 q199)
       have q201 := @Cash.Proof.cLeaf ℝ q8 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q202 := @Cash.Proof.cLeaf ℝ q8 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q203 := @Cash.Proof.both ℝ _ q62 q196 q51 q140 Cash.Proof.z Cash.Proof.z Cash.Proof.z q201 q202 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
       have q204 := @Cash.Proof.cLeaf ℝ q8 q55 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q205 := @Cash.Proof.both ℝ _ (Cash.Proof.node q62 q196) q198 (Cash.Proof.node q51 q140) q148 Cash.Proof.z Cash.Proof.z Cash.Proof.z q203 q204 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
       have q206 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (Cash.Proof.normNeg _ _ _ q200 q205) (@Cash.Proof.right0 ℝ _ _ q148 _ _ _ (@Cash.Proof.right0 ℝ _ q51 q140 _ _ _ q132 (@Cash.Proof.aj ℝ _ _ q140))
         (@Cash.Proof.aj ℝ _ _ q148))
       have q208 := fun (q192 : q4 * q42 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q206 q192
       have q209 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q4))
       have q212 := fun (q210 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 2 Cash.Proof.eps))) (Cash.Proof.leaf
         ⟨0, 2, 0⟩ q25))) => have q211 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q210 (@Cash.Proof.hmul ℝ _ _ _ _ _ _ q115 q115 q183) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ q30 _ _ _ q116
         (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q25 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q211 :)
       have q213 := Or.resolve_left (Or.imp q191 q208 (And.right (And.right q209))) q212
       have q214 := Cash.Proof.preL q42 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q10)
       have q215 := @Cash.Proof.preL ℝ _ (Nat.cast n) q43 q10 q124 2 q214
       have q216 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q215 (@Eq.refl Bool true)
       let q217 := Cash.Proof.leaf ⟨0, 1, 0⟩ q127
       have q218 := Cash.Proof.mulL _ _ _ _ _ _ q93 q216 (@Cash.Proof.ajs ℝ q8 q94 q217)
       have q219 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q214 rfl
       let q220 := Cash.Proof.node q217 q94
       let q221 := Cash.Proof.leaf ⟨0, 1, 0⟩ q124
       have q222 := Cash.Proof.mulL _ _ _ _ _ _ q218 q219 (@Cash.Proof.aj ℝ q8 q220 q221)
       have q223 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q214) (@Eq.refl Bool true)
       let q224 := Cash.Proof.leaf ⟨0, 2, 0⟩ q149
       have q225 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q220 q221) q224
       have q226 := Cash.Proof.heqMul _ _ _ q213 (Cash.Proof.mulL _ _ _ _ _ _ q222 q223 q225)
       have q227 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q124) (@Eq.refl Bool true)
       have q228 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q127) (@Eq.refl Bool true)
       have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q10) rfl
       let q230 := Cash.Proof.node q128 q98
       have q231 := @Cash.Proof.mulL ℝ _ q217 q94 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q128 q98 q230 q228 q229 (@Cash.Proof.aj ℝ q8 q128 q98)
       have q232 := Cash.Proof.mulL _ _ _ _ _ _ q231 q227 (@Cash.Proof.aj ℝ q8 q230 q141)
       have q233 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q149) (@Eq.refl Bool true)
       have q234 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q230 q141) q150
       have q235 := Cash.Proof.heqMul _ _ _ q226 (Cash.Proof.mulL _ _ _ _ _ _ q232 q233 q234)
       have q236 := @Cash.Proof.aLeaf ℝ q8 q127 (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) rfl
       let q237 := Cash.Proof.leaf ⟨4, 0, 0⟩ q127
       have q238 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q237
       have q239 := @Cash.Proof.aLeaf ℝ q8 q10 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
       let q240 := Cash.Proof.node q51 q22
       have q241 := @Cash.Proof.left1 ℝ _ q51 q98 q98 q22 q240 q239 (@Cash.Proof.aj ℝ q8 q51 q22)
       let q242 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q237
       have q243 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q236 q238) q241 (@Cash.Proof.aj ℝ q8 q242 q240)
       have q244 := @Cash.Proof.aLeaf ℝ q8 q124 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
       let q245 := Cash.Proof.leaf ⟨2, 0, 0⟩ q124
       have q246 := Cash.Proof.left0 _ _ _ _ _ q244 (@Cash.Proof.aj ℝ q8 q245 q140)
       let q247 := Cash.Proof.node q242 q240
       let q248 := Cash.Proof.node q245 q140
       have q249 := Cash.Proof.both _ _ _ _ _ _ _ q243 q246 (@Cash.Proof.aj ℝ q8 q247 q248)
       have q250 := @Cash.Proof.aLeaf ℝ q8 q149 (⟨3, 0, 0⟩) (⟨2, 0, 0⟩) (⟨5, 0, 0⟩) rfl
       let q251 := Cash.Proof.leaf ⟨5, 0, 0⟩ q149
       have q252 := Cash.Proof.left0 _ _ _ _ _ q250 (@Cash.Proof.aj ℝ q8 q251 q148)
       let q253 := Cash.Proof.node q251 q148
       have q254 := Cash.Proof.left0 _ _ _ _ _ q252 (@Cash.Proof.aj ℝ q8 q253 q159)
       have q255 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q247 q248) (Cash.Proof.node q253 q159)
       have q256 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q121 q177) q235 (Cash.Proof.both _ _ _ _ _ _ _ q249 q254 q255)
       have q257 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q43) rfl
       have q258 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
       have q259 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q50) (@Eq.refl Bool true)
       have q260 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q62
       let q261 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q62
       have q262 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q51 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q62 q261 q258 q259 q260
       have q263 := Cash.Proof.mulL _ _ _ _ _ _ q262 q257 (@Cash.Proof.aj ℝ q8 q261 q196)
       have q264 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q55) (@Eq.refl Bool true)
       have q265 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q261 q196) q198
       have q266 := Cash.Proof.heqMul _ _ _ q213 (Cash.Proof.mulL _ _ _ _ _ _ q263 q264 q265)
       have q267 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 q10) rfl
       have q268 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q98
       have q269 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q98 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q98 (Cash.Proof.node (Cash.Proof.leaf
         ⟨1, 0, 0⟩ Cash.Proof.eps) q98) q130 q267 q268
       have q270 := Cash.Proof.preB q9 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
       have q271 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q270 rfl
       let q272 := Cash.Proof.pre q9 2 Cash.Proof.eps
       let q273 := Cash.Proof.leaf ⟨1, 0, 0⟩ q272
       have q274 := Cash.Proof.mulR _ _ _ _ _ _ q122 q271 (@Cash.Proof.ajs ℝ q8 q98 q273)
       have q275 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q273
       let q276 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q273
       have q277 := Cash.Proof.both _ _ _ _ _ _ _ q275 q239 (@Cash.Proof.aj ℝ q8 q276 q22)
       have q278 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 q15) (@Eq.refl Bool true)
       have q279 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (Nat.cast n) _ _ _ 1 q270) (@Eq.refl Bool true)
       let q280 := Cash.Proof.pre (Nat.cast n) 1 q272
       let q281 := Cash.Proof.leaf ⟨1, 0, 0⟩ q280
       have q282 := Cash.Proof.mulL _ _ _ _ _ _ q278 q279 (@Cash.Proof.aj ℝ q8 q23 q281)
       let q283 := Cash.Proof.node q276 q22
       let q284 := Cash.Proof.node q23 q281
       have q285 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q269 q274 q277) q282 (@Cash.Proof.aj ℝ q8 q283 q284)
       have q286 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q270) (@Eq.refl Bool true)
       have q287 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q98 q23 q23 q281 q284 q154 q286 (@Cash.Proof.aj ℝ q8 q23 q281)
       have q288 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB (Nat.cast n) _ _ _ 1 1 q270) (@Eq.refl Bool true)
       let q289 := Cash.Proof.pre (Nat.cast n) 2 q272
       let q290 := Cash.Proof.leaf ⟨1, 0, 0⟩ q289
       have q291 := Cash.Proof.mulR _ _ _ _ _ _ q287 q288 (@Cash.Proof.ajs ℝ q8 q284 q290)
       have q292 := @Cash.Proof.aLeaf ℝ q8 q15 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
       have q293 := @Cash.Proof.aLeaf ℝ q8 q280 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
       let q294 := Cash.Proof.leaf ⟨0, 2, 0⟩ q15
       let q295 := Cash.Proof.leaf ⟨2, 0, 0⟩ q280
       have q296 := Cash.Proof.both _ _ _ _ _ _ _ q292 q293 (@Cash.Proof.aj ℝ q8 q294 q295)
       have q297 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q283 q290) (Cash.Proof.node q294 q295)
       have q298 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q283 q290) q296 q297
       have q299 := Cash.Proof.heqMul _ _ _ q121 (Cash.Proof.mulL _ _ _ _ _ _ q285 q291 q298)
       have q300 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q10) rfl
       have q301 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q272) (@Eq.refl Bool true)
       let q302 := Cash.Proof.leaf ⟨0, 1, 0⟩ q272
       have q303 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q302
       let q304 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q302
       have q305 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q258 q301 q303) q300 (@Cash.Proof.aj ℝ q8 q304 q14)
       have q306 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q289) (@Eq.refl Bool true)
       let q307 := Cash.Proof.node q304 q14
       let q308 := Cash.Proof.leaf ⟨0, 1, 0⟩ q289
       have q309 := Cash.Proof.mulL _ _ _ _ _ _ q305 q306 (@Cash.Proof.aj ℝ q8 q307 q308)
       have q310 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q15) rfl
       have q311 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q8 q280) (@Eq.refl Bool true)
       let q312 := Cash.Proof.leaf ⟨2, 0, 0⟩ q15
       let q313 := Cash.Proof.leaf ⟨0, 2, 0⟩ q280
       have q314 := Cash.Proof.mulL _ _ _ _ _ _ q310 q311 (@Cash.Proof.aj ℝ q8 q312 q313)
       let q315 := Cash.Proof.node q312 q313
       have q316 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q307 q308) q315
       have q317 := Cash.Proof.heqMul _ _ _ q299 (Cash.Proof.mulL _ _ _ _ _ _ q309 q314 q316)
       have q318 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
       have q319 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q302
       let q320 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q302
       have q321 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q302 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q320 q318 q319
       let q322 := Cash.Proof.node q62 q14
       have q323 := Cash.Proof.both _ _ _ _ _ _ _ q321 (@Cash.Proof.aj ℝ q8 q62 q14) (@Cash.Proof.aj ℝ q8 q320 q322)
       let q324 := Cash.Proof.node q320 q322
       let q325 := Cash.Proof.node q308 q196
       have q326 := Cash.Proof.both _ _ _ _ _ _ _ q323 (@Cash.Proof.ajs ℝ q8 q196 q308) (@Cash.Proof.aj ℝ q8 q324 q325)
       have q327 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q324 q325) (Cash.Proof.node q198 q315)
       have q328 := Cash.Proof.both _ _ _ _ _ _ _ q326 (@Cash.Proof.aj ℝ q8 q198 q315) q327
       have q329 := Cash.Proof.both _ _ _ _ _ _ _ q60 q69 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
       have q330 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
       have q331 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q237
       let q332 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q237
       have q333 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q237 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q332 q330 q331
       have q334 := Cash.Proof.right0 _ _ _ _ _ q333 (@Cash.Proof.aj ℝ q8 q332 q302)
       let q335 := Cash.Proof.node q332 q302
       have q336 := Cash.Proof.both _ _ _ _ _ _ _ q334 q329 (@Cash.Proof.azr ℝ q8 q335)
       have q337 := @Cash.Proof.cLeaf ℝ q8 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q338 := @Cash.Proof.right1 ℝ _ q308 q196 q140 Cash.Proof.z q308 q337 (@Cash.Proof.azr ℝ q8 q308)
       let q339 := Cash.Proof.node q245 q308
       have q340 := @Cash.Proof.left1 ℝ _ q245 q140 q325 q308 q339 q338 (@Cash.Proof.aj ℝ q8 q245 q308)
       have q341 := Cash.Proof.both _ _ _ _ _ _ _ q336 q340 (@Cash.Proof.aj ℝ q8 q335 q339)
       have q342 := @Cash.Proof.cLeaf ℝ q8 q55 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q343 := @Cash.Proof.left1 ℝ _ q251 q148 q198 Cash.Proof.z q251 q342 (@Cash.Proof.azr ℝ q8 q251)
       have q344 := @Cash.Proof.aLeaf ℝ q8 q15 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
       let q345 := Cash.Proof.node q157 q313
       have q346 := Cash.Proof.both _ _ _ _ _ _ _ q344 (@Cash.Proof.aj ℝ q8 q157 q313) (@Cash.Proof.aj ℝ q8 q16 q345)
       let q347 := Cash.Proof.node q16 q345
       have q348 := Cash.Proof.both _ _ _ _ _ _ _ q343 q346 (@Cash.Proof.aj ℝ q8 q251 q347)
       have q349 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q335 q339) (Cash.Proof.node q251 q347)
       have q350 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q256 (Cash.Proof.hadd _ _ _ _ _ q266 q317 q328) (Cash.Proof.both _ _ _ _ _ _ _ q341 q348 q349)
       have q351 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q270) rfl
       have q352 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q270 rfl
       have q353 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q98 q94 q94 q302 (Cash.Proof.node q302 q94) q93 q352 (@Cash.Proof.ajs ℝ q8 q94 q302)
       have q354 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q302 q94) (Cash.Proof.leaf ⟨0, 1, 0⟩ q280)
       have q355 := Cash.Proof.heqMul _ _ _ q121 (Cash.Proof.mulL _ _ _ _ _ _ q353 q351 q354)
       have q356 := @Cash.Proof.aLeaf ℝ q8 q272 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
       let q357 := Cash.Proof.leaf ⟨0, 2, 0⟩ q272
       have q358 := Cash.Proof.left1 _ _ _ _ _ q356 (@Cash.Proof.aj ℝ q8 q332 q357)
       let q359 := Cash.Proof.node q332 q357
       have q360 := Cash.Proof.right0 _ _ _ _ _ q358 (@Cash.Proof.aj ℝ q8 q359 q94)
       have q361 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q359 q94) q339
       have q362 := @Cash.Proof.aLeaf ℝ q8 q280 (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) rfl
       let q363 := Cash.Proof.leaf ⟨0, 3, 0⟩ q280
       have q364 := Cash.Proof.left1 _ _ _ _ _ q362 (@Cash.Proof.aj ℝ q8 q157 q363)
       let q365 := Cash.Proof.node q157 q363
       have q366 := Cash.Proof.left1 _ _ _ _ _ q364 (@Cash.Proof.aj ℝ q8 q16 q365)
       have q367 := @Cash.Proof.aj ℝ q8 q251 (Cash.Proof.node q16 q365)
       have q368 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q360 q361) (Cash.Proof.left1 _ _ _ _ _ q366 q367) (@Cash.Proof.aj ℝ _ _ _)
       have q369 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q350 q355 q368
       have q370 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q50) rfl
       have q371 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q8 q10) rfl
       have q372 := @Cash.Proof.mulR ℝ _ q62 q22 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q62 q22 q80 q370 q371 (@Cash.Proof.aj ℝ q8 q62 q22)
       have q373 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q125 rfl
       have q374 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) q270 rfl
       let q375 := Cash.Proof.leaf ⟨2, 0, 0⟩ q272
       have q376 := Cash.Proof.mulR _ _ _ _ _ _ q373 q374 (@Cash.Proof.aj ℝ q8 q217 q375)
       let q377 := Cash.Proof.node q217 q375
       have q378 := Cash.Proof.mulL _ _ _ _ _ _ q372 q376 (@Cash.Proof.ajs ℝ q8 q80 q377)
       have q379 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q43) rfl
       have q380 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q123 rfl
       let q381 := Cash.Proof.leaf ⟨0, 2, 0⟩ q124
       have q382 := Cash.Proof.mulL _ _ _ _ _ _ q379 q380 (@Cash.Proof.ajs ℝ q8 q63 q381)
       let q383 := Cash.Proof.node q377 q80
       let q384 := Cash.Proof.node q381 q63
       have q385 := Cash.Proof.mulR _ _ _ _ _ _ q378 q382 (@Cash.Proof.aj ℝ q8 q383 q384)
       have q386 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q55) rfl
       have q387 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) (Cash.Proof.preR (Nat.cast n) _ _ _ 1 q123) rfl
       let q388 := Cash.Proof.leaf ⟨0, 3, 0⟩ q149
       have q389 := Cash.Proof.mulL _ _ _ _ _ _ q386 q387 (@Cash.Proof.ajs ℝ q8 q81 q388)
       let q390 := Cash.Proof.node q388 q81
       have q391 := Cash.Proof.mulR _ _ _ _ _ _ q389 q282 (@Cash.Proof.aj ℝ q8 q390 q284)
       have q392 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q383 q384) (Cash.Proof.node q390 q284)
       have q393 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q123) rfl
       have q394 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB (Nat.cast n) _ _ _ 1 2 q123) rfl
       have q395 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q270) rfl
       let q396 := Cash.Proof.leaf ⟨0, 1, 0⟩ q156
       have q397 := Cash.Proof.mulR _ _ _ _ _ _ q394 q395 (@Cash.Proof.aj ℝ q8 q396 q295)
       let q398 := Cash.Proof.node q396 q295
       have q399 := Cash.Proof.mulR _ _ _ _ _ _ q397 q393 (@Cash.Proof.ajs ℝ q8 q398 q224)
       have q400 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) (Cash.Proof.preB (Nat.cast n) _ _ _ 1 1 q123) rfl
       let q401 := Cash.Proof.leaf ⟨0, 3, 0⟩ q127
       have q402 := Cash.Proof.mulR _ _ _ _ _ _ q400 q288 (@Cash.Proof.aj ℝ q8 q401 q290)
       have q403 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.node q224 q398) (Cash.Proof.node q401 q290)
       have q404 := @Cash.Proof.aLeaf ℝ q8 q127 (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) (⟨0, 4, 0⟩) rfl
       let q405 := Cash.Proof.leaf ⟨0, 4, 0⟩ q127
       have q406 := Cash.Proof.left0 _ _ _ _ _ q404 (@Cash.Proof.aj ℝ q8 q405 q375)
       let q407 := Cash.Proof.node q405 q375
       have q408 := Cash.Proof.left0 _ _ _ _ _ q406 (@Cash.Proof.aj ℝ q8 q407 q80)
       let q409 := Cash.Proof.node q290 q63
       have q410 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q63 q290) (@Cash.Proof.aj ℝ q8 q381 q409)
       let q411 := Cash.Proof.node q381 q409
       have q412 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q407 q80) q411
       have q413 := @Cash.Proof.aLeaf ℝ q8 q149 (⟨0, 3, 0⟩) (⟨0, 2, 0⟩) (⟨0, 5, 0⟩) rfl
       let q414 := Cash.Proof.leaf ⟨0, 5, 0⟩ q149
       have q415 := Cash.Proof.left0 _ _ _ _ _ q413 (@Cash.Proof.aj ℝ q8 q414 q81)
       have q416 := @Cash.Proof.aLeaf ℝ q8 q280 (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) rfl
       let q417 := Cash.Proof.leaf ⟨3, 0, 0⟩ q280
       have q418 := Cash.Proof.right1 _ _ _ _ _ q416 (@Cash.Proof.aj ℝ q8 q396 q417)
       let q419 := Cash.Proof.node q396 q417
       have q420 := Cash.Proof.left1 _ _ _ _ _ q418 (@Cash.Proof.aj ℝ q8 q23 q419)
       let q421 := Cash.Proof.node q414 q81
       have q422 := @Cash.Proof.aj ℝ q8 q421 (Cash.Proof.node q23 q419)
       have q423 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q408 q410 q412) (Cash.Proof.both _ _ _ _ _ _ _ q415 q420 q422) (@Cash.Proof.aj ℝ _ _ _)
       have q424 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q385 q391 q392) (Cash.Proof.mulR _ _ _ _ _ _ q399 q402 q403) q423
       have q425 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q405
       let q426 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q405
       have q427 := Cash.Proof.right0 _ _ _ _ _ q425 (@Cash.Proof.aj ℝ q8 q426 q375)
       have q428 := @Cash.Proof.aLeaf ℝ q8 q10 (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨0, 3, 0⟩) rfl
       let q429 := Cash.Proof.leaf ⟨0, 3, 0⟩ q10
       have q430 := Cash.Proof.right1 _ _ _ _ _ q428 (@Cash.Proof.aj ℝ q8 q62 q429)
       let q431 := Cash.Proof.node q426 q375
       let q432 := Cash.Proof.node q62 q429
       have q433 := Cash.Proof.both _ _ _ _ _ _ _ q427 q430 (@Cash.Proof.aj ℝ q8 q431 q432)
       let q434 := Cash.Proof.node q431 q432
       have q435 := Cash.Proof.right0 _ _ _ _ _ q433 (@Cash.Proof.aj ℝ q8 q434 q411)
       let q436 := Cash.Proof.node q294 q419
       have q437 := @Cash.Proof.right0 ℝ _ q23 q419 q23 q294 q436 q292 (@Cash.Proof.aj ℝ q8 q294 q419)
       have q438 := Cash.Proof.right1 _ _ _ _ _ q437 (@Cash.Proof.aj ℝ q8 q421 q436)
       have q439 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q434 q411) (Cash.Proof.node q421 q436)
       have q440 := Cash.Proof.hadd _ _ _ _ _ q121 (Cash.Proof.heqMul _ _ _ q121 q424) (Cash.Proof.both _ _ _ _ _ _ _ q435 q438 q439)
       have q441 := @Cash.Proof.cLeaf ℝ q8 q127 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
       have q442 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q237 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q405 Cash.Proof.z Cash.Proof.z Cash.Proof.z q116 q441 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
       have q443 := @Cash.Proof.cLeaf ℝ q8 q272 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q444 := @Cash.Proof.both ℝ _ q332 q357 q426 q375 Cash.Proof.z Cash.Proof.z Cash.Proof.z q442 q443 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
       have q445 := @Cash.Proof.aLeaf ℝ q8 q10 (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 2, 0⟩) rfl
       have q446 := @Cash.Proof.right1 ℝ _ q62 q429 q94 q22 q80 q445 (@Cash.Proof.aj ℝ q8 q62 q22)
       have q447 := @Cash.Proof.both ℝ _ q359 q94 q431 q432 Cash.Proof.z q80 q80 q444 q446 (@Cash.Proof.azl ℝ q8 q80)
       have q448 := @Cash.Proof.cLeaf ℝ q8 q124 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q449 := @Cash.Proof.cLeaf ℝ q8 q289 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q450 := @Cash.Proof.right0 ℝ _ q290 q63 q308 Cash.Proof.z q63 q449 (@Cash.Proof.azl ℝ q8 q63)
       have q451 := @Cash.Proof.both ℝ _ q245 q308 q381 q409 Cash.Proof.z q63 q63 q448 q450 (@Cash.Proof.azl ℝ q8 q63)
       have q452 := @Cash.Proof.both ℝ _ (Cash.Proof.node q359 q94) q339 q434 q411 q80 q63 (Cash.Proof.node q80 q63) q447 q451 (@Cash.Proof.aj ℝ q8 q80 q63)
       have q453 := @Cash.Proof.cLeaf ℝ q8 q149 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
       have q454 := @Cash.Proof.right0 ℝ _ q414 q81 q251 Cash.Proof.z q81 q453 (@Cash.Proof.azl ℝ q8 q81)
       have q455 := @Cash.Proof.aLeaf ℝ q8 q15 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
       have q456 := @Cash.Proof.cLeaf ℝ q8 q156 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q457 := @Cash.Proof.cLeaf ℝ q8 q280 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
       have q458 := @Cash.Proof.both ℝ _ q157 q363 q396 q417 Cash.Proof.z Cash.Proof.z Cash.Proof.z q456 q457 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
       have q459 := @Cash.Proof.both ℝ _ q16 q365 q294 q419 q23 Cash.Proof.z q23 q455 q458 (@Cash.Proof.azr ℝ q8 q23)
       have q460 := @Cash.Proof.both ℝ _ q251 (Cash.Proof.node q16 q365) q421 q436 q81 q23 (Cash.Proof.node q81 q23) q454 q459 (@Cash.Proof.aj ℝ q8 q81 q23)
       have q461 := Cash.Proof.both _ _ _ _ _ _ _ q452 q460 (@Cash.Proof.aj ℝ _ _ _)
       have q462 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q369 q440 q461
       have q463 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q50) rfl
       have q464 := @Cash.Proof.mulL ℝ _ q62 q22 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q51 q14 q73 q463 q300 (@Cash.Proof.aj ℝ q8 q51 q14)
       have q465 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q8 q43) rfl
       have q466 := @Cash.Proof.mulL ℝ _ q80 q63 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q73 q49 (Cash.Proof.node q73 q49) q464 q465 (@Cash.Proof.aj ℝ q8 q73 q49)
       have q467 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ q8 q55) rfl
       have q468 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q15) rfl
       have q469 := @Cash.Proof.mulL ℝ _ q81 q23 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q56 q16 (Cash.Proof.node q56 q16) q467 q468 (@Cash.Proof.aj ℝ q8 q56 q16)
       have q470 := Cash.Proof.heqMul _ _ _ q462 (Cash.Proof.mulL _ _ _ _ _ _ q466 q469 q75)
       have q472 := fun (q79 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.node q80 q63) (Cash.Proof.node q81 q23))) => have q471 := (Cash.Proof.hadd _ _ _ _ _ q79 q470 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
         (@Cash.Proof.both ℝ _ q80 q63 q73 q49 _ _ _ (@Cash.Proof.both ℝ _ q62 q22 q51 q14 _ _ _ q201 q69 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q43 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
         (@Cash.Proof.both ℝ _ q81 q23 q56 q16 _ _ _ (@Cash.Proof.cLeaf ℝ _ q55 _ _ (@Eq.refl Bool true)) q70 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q471 :)
       have q475 := fun (q1 : ¬q5 = q6) => have q473 := (Or.resolve_left (Or.imp q67 q78 (Cash.Proof.neCases _ _ _ q1)) q472 :); have q474 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q473 q462 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
         (@Cash.Proof.both ℝ _ q73 q49 q80 q63 _ _ _ (@Cash.Proof.both ℝ _ q51 q14 q62 q22 _ _ _ q60 q20 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q61 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q56 q16 q81 q23 _ _ _ q59 q21
         (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q474 :)
       exact Classical.byContradiction q475)⟩
  simp only [sub_mul, one_mul]
  exact (hl.sub (entropy n)).reval (by (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        let q3 : ℝ := Nat.cast n + 2
                                        let q4 : ℝ := Nat.cast n + 1
                                        let q5 := -(q3 / q4) - -(q4 / q3)
                                        let q6 := -(1 / q4 + 1 / q3)
                                        let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                        let q9 := q4⁻¹
                                        let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
                                        have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q10) (@Eq.refl Bool true)
                                        have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (@Cash.Proof.normAtom ℝ q8 q9) q11
                                        let q13 := q3⁻¹
                                        let q14 := Cash.Proof.pre q13 1 Cash.Proof.eps
                                        have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q14) (@Eq.refl Bool true)
                                        have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (@Cash.Proof.normAtom ℝ q8 q13) q15
                                        have q17 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 1 q4) q12) (Eq.trans (@Cash.Rules.div_rule ℝ q8 1 q3) q16) (@Cash.Proof.ajs ℝ _ _ _)
                                        have q18 := @Cash.Proof.cLeaf ℝ q8 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q19 := @Cash.Proof.cLeaf ℝ q8 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                        let q21 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
                                        let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
                                        have q23 := @Cash.Proof.ajs ℝ q8 q22 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                        have q24 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Nat.cast n)) (@Cash.Proof.normNat ℝ q8 2) q23
                                        have q25 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q10) rfl
                                        have q26 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q10)
                                        have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                                        let q28 := Cash.Proof.pre (Nat.cast n) 1 q10
                                        let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                                        have q30 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨2, 0, 0⟩ q10) q29
                                        have q31 := Cash.Proof.normMul _ _ _ _ _ q24 (@Cash.Proof.normAtom ℝ q8 q9) (Cash.Proof.mulL _ _ _ _ _ _ q25 q27 q30)
                                        have q32 := @Cash.Proof.cLeaf ℝ q8 q10 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                        have q33 := @Cash.Proof.cLeaf ℝ q8 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                        have q35 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 q3 q4) q31) q34
                                        have q36 := @Cash.Proof.ajs ℝ q8 q22 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                        have q37 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Nat.cast n)) (@Cash.Proof.normOne ℝ q8) q36
                                        have q38 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q14)
                                        have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                                        let q40 := Cash.Proof.pre (Nat.cast n) 1 q14
                                        let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                                        have q42 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) q41
                                        have q43 := Cash.Proof.normMul _ _ _ _ _ q37 (@Cash.Proof.normAtom ℝ q8 q13) (Cash.Proof.mulL _ _ _ _ _ _ q15 q39 q42)
                                        have q44 := @Cash.Proof.cLeaf ℝ q8 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q45 := Cash.Proof.both _ _ _ _ _ _ _ q18 q44 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                        have q46 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 q4 q3) q43) q45
                                        have q47 := @Cash.Proof.cLeaf ℝ q8 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q48 := @Cash.Proof.cLeaf ℝ q8 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q49 := Cash.Proof.both _ _ _ _ _ _ _ q47 q48 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                        have q50 := Cash.Proof.normSub _ _ _ _ _ q35 (Cash.Proof.normNeg _ _ _ q46 q49) (@Cash.Proof.both ℝ _ _ _ _ q41 _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q41) (@Cash.Proof.aj ℝ _ _ _))
                                        have q51 := @Cash.Proof.cLeaf ℝ q8 q10 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q52 := Cash.Proof.both _ _ _ _ _ _ _ q18 q51 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                        have q53 := @Cash.Proof.cLeaf ℝ q8 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q54 := Cash.Proof.both _ _ _ _ _ _ _ q53 q44 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                        have q55 := Cash.Proof.both _ _ _ _ _ _ _ q52 q54 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                        have q56 := @Cash.Proof.aLeaf ℝ q8 q14 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                        have q57 := @Cash.Proof.aLeaf ℝ q8 q10 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q58 := Cash.Proof.both _ _ _ _ _ _ _ q56 q57 (@Cash.Proof.aj ℝ _ _ _)
                                        let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                        let q60 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q14) q59
                                        let q61 := Cash.Proof.node q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
                                        have q62 := Cash.Proof.right0 _ _ _ _ _ q58 (@Cash.Proof.aj ℝ q8 q60 q61)
                                        have q63 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q17 q20) (Cash.Proof.normNeg _ _ _ q50 q55) q62
                                        have q64 := fun (q7 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q6) => Cash.Proof.certify _ _ _ _ q63 q7
                                        have q66 := @Cash.Proof.cLeaf ℝ q8 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q67 := Cash.Proof.both _ _ _ _ _ _ _ q47 q66 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                        have q68 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q17 q20) q67
                                        have q69 := @Cash.Proof.aLeaf ℝ q8 q14 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q70 := @Cash.Proof.aLeaf ℝ q8 q10 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q71 := Cash.Proof.both _ _ _ _ _ _ _ q69 q70 (@Cash.Proof.aj ℝ _ _ _)
                                        let q72 := Cash.Proof.leaf ⟨2, 0, 0⟩ q14
                                        let q73 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                        let q74 := Cash.Proof.node q72 q73
                                        let q75 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
                                        let q76 := Cash.Proof.node q75 q41
                                        have q77 := Cash.Proof.left0 _ _ _ _ _ q71 (@Cash.Proof.aj ℝ q8 q74 q76)
                                        have q79 := fun (q65 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q5) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q50 q68 q77) q65
                                        have q82 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q83 := @Cash.Proof.cLeaf ℝ q8 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q84 := Cash.Proof.both _ _ _ _ _ _ _ q82 q83 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                        let q85 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
                                        have q86 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (Cash.Proof.normNeg _ _ _ q37 q84) (@Cash.Proof.azl ℝ q8 q85)
                                        have q88 := fun (q81 : q4 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q86 q81
                                        have q90 := Cash.Proof.both _ _ _ _ _ _ _ q19 q33 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                        have q91 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ q4 q9 _ q59 _ q37 (@Cash.Proof.normAtom ℝ q8 q9) (@Cash.Proof.mulL ℝ _ _ q22 q59 q59 q29 _ q11 q27 (@Cash.Proof.aj ℝ _ q59 q29))) q90
                                        have q92 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) q91 (@Cash.Proof.right0 ℝ _ q73 q75 _ _ _ (@Cash.Proof.aj ℝ _ _ q73) (@Cash.Proof.aj ℝ _ _ q75))
                                        have q94 := fun (q89 : q4 * q9 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q92 q89
                                        have q95 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q4))
                                        have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                        have q98 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q97
                                        have q99 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                        have q100 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q8) (@Cash.Proof.normOne ℝ q8) q99
                                        have q101 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q100 q82
                                        have q102 := @Cash.Proof.ajs ℝ q8 q22 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                        have q103 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Nat.cast n)) q101 q102
                                        have q104 := @Cash.Proof.sendGap ℝ q8 ℕ (Cash.embeddingNat ℝ) 0 n rfl hn
                                        have q105 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q106 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q22
                                        have q107 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q98 (Cash.Proof.certify _ _ _ _ q103 q104) (Cash.Proof.right0 _ _ _ _ _ q105 q106)
                                        have q108 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q109 := @Cash.Proof.cLeaf ℝ q8 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q110 := Cash.Proof.both _ _ _ _ _ _ _ q108 q109 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                        have q112 := fun (q96 : Cash.Proof.Holds Cash.Proof.Kind.eq q85) => have q111 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q96 q107 q110 :); (Cash.Proof.hfalse q111 :)
                                        have q113 := Or.resolve_left (Or.imp q88 q94 (And.right (And.right q95))) q112
                                        have q115 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                        have q116 := Cash.Proof.both _ _ _ _ _ _ _ q115 q83 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                        let q117 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
                                        have q118 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (Cash.Proof.normNeg _ _ _ q24 q116) (@Cash.Proof.azl ℝ q8 q117)
                                        have q120 := fun (q114 : q3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q118 q114
                                        have q122 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q14) rfl
                                        have q123 := Cash.Proof.mulL _ _ _ _ _ _ q122 q39 (@Cash.Proof.aj ℝ q8 q72 q41)
                                        have q124 := Cash.Proof.normMul _ _ _ _ _ q24 (@Cash.Proof.normAtom ℝ q8 q13) q123
                                        have q125 := @Cash.Proof.cLeaf ℝ q8 q14 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                        have q126 := Cash.Proof.both _ _ _ _ _ _ _ q125 q44 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                        have q127 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (Cash.Proof.normNeg _ _ _ q124 q126) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                        have q129 := fun (q121 : q3 * q13 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q127 q121
                                        have q130 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q3))
                                        have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                        have q133 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 1⟩) rfl) q132
                                        have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                        have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q21) rfl
                                        have q136 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q21)
                                        have q137 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify _ _ _ _ q103 q104) (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q134 q135 q136)
                                        have q138 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨3, 0, 1⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) rfl
                                        have q139 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q21)
                                        have q140 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q133 q137 (Cash.Proof.right0 _ _ _ _ _ q138 q139)
                                        have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q21) rfl
                                        have q142 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q22
                                        have q143 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q140 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q97 q141 q142)
                                        have q144 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q145 := Cash.Proof.both _ _ _ _ _ _ _ q144 q109 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                        have q147 := fun (q131 : Cash.Proof.Holds Cash.Proof.Kind.eq q117) => have q146 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q131 q143 q145 :); (Cash.Proof.hfalse q146 :)
                                        have q148 := Or.resolve_left (Or.imp q120 q129 (And.right (And.right q130))) q147
                                        have q149 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q40) rfl
                                        have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                        have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q14) rfl
                                        have q152 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q72
                                        have q153 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q72) q41
                                        have q154 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q150 q151 q152) q149 q153
                                        have q155 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q59
                                        have q156 := @Cash.Proof.cLeaf ℝ q8 q14 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q157 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                        have q158 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q156 q157) q155
                                        have q159 := @Cash.Proof.left1 ℝ _ q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40) q41 Cash.Proof.z q29 q48 (@Cash.Proof.azr ℝ q8 q29)
                                        have q160 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q59) q29
                                        have q163 := fun (q80 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q60 q61)) => have q161 := (Cash.Proof.hadd _ _ _ _ _ q80 (Cash.Proof.heqMul _ _ _ q148 q154)
                                          (Cash.Proof.both _ _ _ _ _ _ _ q158 q159 q160) :); have q162 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q113 q161 (@Cash.Proof.both ℝ _ _ q75 _ q29 _ _ _
                                          (@Cash.Proof.both ℝ _ _ q73 _ q59 _ _ _ q82 q66 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q53 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q162 :)
                                        have q165 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q28) rfl
                                        have q166 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q10) rfl
                                        have q167 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q150 q166 q155) q165 q160
                                        have q168 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q73
                                        have q169 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                        have q170 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q125 q169) q168
                                        have q171 := @Cash.Proof.left1 ℝ _ q75 q41 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40) Cash.Proof.z q75 q44 (@Cash.Proof.azr ℝ q8 q75)
                                        have q172 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q73) q75
                                        have q175 := fun (q164 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q74 q76)) => have q173 := (Cash.Proof.hadd _ _ _ _ _ q164 q148 (Cash.Proof.both _ _ _ _ _ _ _ q170 q171 q172) :);
                                          have q174 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q113 q167) q173 (@Cash.Proof.both ℝ _ _ q29 _ q75 _ _ _ (@Cash.Proof.both ℝ _ _ q59 _ q73 _ _ _ q108 q19
                                          (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q33 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q174 :)
                                        have q177 := fun (q1 : ¬q5 = q6) => Or.elim (Or.imp q64 q79 (Cash.Proof.neCases _ _ _ q1)) q163 q175
                                        exact Classical.byContradiction q177))

lemma ramp (n : ℕ) {c : ℝ} (hc : c ∈ I) :
    Moment n (fun x ↦ max (c-x) 0) (c^(n+2)) := by
  have h : Continuous (fun x ↦ x^n * max (c-x) 0) := by fun_prop
  refine ⟨h.continuousOn,?_⟩
  have h0 : (∫ x in c..1, x^n * max (c-x) 0) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) ?_]
    · simp
    rw [uIcc_of_le hc.2]; exact fun x hx ↦ by simp [hx.1]
  have hi (m : ℕ) : IntervalIntegrable (fun x ↦ x^m) volume 0 c :=
    (continuous_id'.pow m).intervalIntegrable 0 c
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable 0 c) (h.intervalIntegrable c 1), h0, add_zero,
    intervalIntegral.integral_congr (g := fun x ↦ c*x^n - x^(n+1)) ?_,
    intervalIntegral.integral_sub ((hi _).const_mul _) (hi _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  · simp
    field_simp
    ring
  · rw [uIcc_of_le hc.1]
    intro x hx
    simp only [max_eq_left (sub_nonneg.mpr hx.2)]
    ring

open Complex in
lemma cpow (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Moment n (fun x ↦ (x:ℂ)^z) (((n:ℂ)+2)*((n:ℂ)+1)/(n+z+1)) := by
  have hn : 0 < ((n:ℂ)+z).re := by simp; (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := @Cash.Rules.natNonneg ℝ ({ f := Real.instField, o := linearOrder, h := instIsStrictOrderedRing }) n
                                          have q6 := fun (q1 : ¬0 < Nat.cast n + z.re) => have q3 : (0 : ℝ) ≤ (Nat.cast n) := (q2 :); have q4 : ((Nat.cast n + z.re) : ℝ) ≤ 0 := ((not_lt.mp q1) :);
                                            (lt_irrefl _ (by linear_combination q3 + hz + q4 : (0 : ℝ) < 0) :)
                                          exact Classical.byContradiction q6)
  have he (x : ℝ) : (x:ℂ)^n * (x:ℂ)^z = (x:ℂ)^((n:ℂ)+z) := by
    by_cases hx : x = 0
    · simp only [hx, ofReal_zero, zero_cpow (show z ≠ 0 from fun e ↦ by simp [e] at hz),
        zero_cpow (show (n:ℂ)+z ≠ 0 from fun e ↦ by simp [e] at hn), mul_zero]
    rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr hx), Complex.cpow_natCast]
  have hn' : (n:ℂ)+z+1 ≠ 0 := by intro e; rw [eq_neg_of_add_eq_zero_left e, neg_re, one_re] at hn; (set_option backward.isDefEq.respectTransparency false in
                                                                                                    have q2 := lt_irrefl _ (by linear_combination hn : (0 : ℝ) < 0)
                                                                                                    exact Classical.byContradiction (fun (q1 : ¬False) => q2))
  constructor <;> simp only [RCLike.ofReal_eq_complex_ofReal, he]
  · exact (continuous_ofReal_cpow_const hn).continuousOn
  · rw [integral_cpow (.inl (by (set_option backward.isDefEq.respectTransparency false in
                                 have q4 := fun (q1 : ¬-1 < (Nat.cast n + z).re) => have q2 : (((Nat.cast n + z).re) : ℝ) ≤ (-1) := ((not_lt.mp q1) :); (lt_irrefl _ (by linear_combination hn + q2 : (0 : ℝ) < 0) :)
                                 exact Classical.byContradiction q4)))]
    rw [ofReal_zero, ofReal_one, zero_cpow hn', Complex.one_cpow, sub_zero, ← mul_div_assoc,
      mul_one]

end OAI.NumberTheory.RankCircuits.Zeta.Moments
