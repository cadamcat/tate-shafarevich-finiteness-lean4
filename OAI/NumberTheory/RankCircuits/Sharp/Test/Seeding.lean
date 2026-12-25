-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Test.Routing
public import OAI.NumberTheory.RankCircuits.Sharp.Test.Frozen

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open NumberField Encoder Real

namespace Radio

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S : Scene} {p : Nat.Primes} {α : Type} [Finite α]
  (u : Radio K S p α)

variable {ϖ : 𝓞 K} {m L : ℕ} {a ε : ℝ} {b c : Band}

open Crown.Fuel (seedPrecision)

/-- Per lane, abstract postcondition of the seed gate
localized at one radio. -/
def Seeded (ϖ : 𝓞 K) (m : ℕ) (ε : ℝ)
    (x msg : Fin L → α → 𝓞 K) (y : α → 𝓞 K) :=
  Crown.Prefix m (seedPrecision ε) (ϖ:K) (fun _ => 1)
    (fun i => u.hear (x i)) (fun i => u.hear (msg i)) (u.hear y)

/-- Slack makes the narrow frequency window cheap. -/
lemma seed_slack (ha : 0 < a) (fb : Fit a b) (fc : Fit a c)
    (hε : 0 < ε) (h1 : ε ≤ 1) (lo : c.a + ε*a ≤ b.a) (hi : b.b + ε*a ≤ c.b)
    {w : ℝ} (hw : 0 < w) (h : |log w| ≤ exp (-4*seedPrecision ε)) :
    (b.scale w).Inside c ∧ w * (a*c.mu) ≤ a*c.mu + ε := by
  have near := h.trans (Crown.Fuel.seed_small hε h1)
  have e : |w-1| ≤ ε/4 := by
    have lt := log_le_sub_one_of_pos hw
    have gt := log_le_sub_one_of_pos (inv_pos.mpr hw)
    rw [log_inv] at gt
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := w - 1
     let q3 := |q2|
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
     have q7 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q8 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 100) q7
     let q9 := Cash.Proof.pre ε 1 Cash.Proof.eps
     have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
     have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 ε) q8 q10
     let q12 := Cash.Proof.pre |log w| 1 Cash.Proof.eps
     have q13 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (|log w|)) q13
     let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
     have q16 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 99⟩ q9) q15
     have q17 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 ε 100) q11) q14 q16
     have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 near
     let q19 := Cash.Proof.pre (log w) 1 Cash.Proof.eps
     have q20 := @Cash.Proof.cLeaf ℝ q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log w)) q20
     have q22 := @Cash.Proof.cLeaf ℝ q5 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q23 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q23
     let q25 := Cash.Proof.pre w⁻¹ 1 Cash.Proof.eps
     let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
     have q27 := @Cash.Proof.ajs ℝ q5 q26 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (w⁻¹)) q24 q27
     let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
     have q30 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q29
     have q31 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q29) q26
     have q32 := Cash.Proof.normSub _ _ _ _ _ q28 (Cash.Proof.normNeg _ _ _ q21 q22) (Cash.Proof.left0 _ _ _ _ _ q30 q31)
     have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 gt
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q35 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 4) q34
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
     have q37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 ε) q35 q36
     have q38 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
     have q39 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 ε 4) q37) q38
     have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q39 (@Cash.Proof.aj ℝ _ _ _)
     have q42 := Cash.Proof.preR ε _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q12)
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) q42 rfl
     have q44 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q12)
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q44 rfl
     let q46 := Cash.Proof.pre q3 1 q12
     let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
     let q48 := Cash.Proof.pre ε 1 q12
     let q49 := Cash.Proof.leaf ⟨1, 0, 3⟩ q48
     have q50 := Cash.Proof.mulR _ _ _ _ _ _ q45 q43 (@Cash.Proof.aj ℝ q5 q47 q49)
     have q51 := Cash.Proof.preB ε _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
     have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 99⟩) (⟨0, 1, 3⟩) (⟨0, 1, 399⟩) q51 rfl
     let q53 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q54 := Cash.Proof.preL ε _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q53)
     have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) q54 rfl
     let q56 := Cash.Proof.pre ε 1 q53
     let q57 := Cash.Proof.pre ε 2 Cash.Proof.eps
     have q58 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 99⟩ q56) (Cash.Proof.leaf ⟨0, 1, 399⟩ q57)
     have q59 := Cash.Proof.mulL _ _ _ _ _ _ q50 (Cash.Proof.mulR _ _ _ _ _ _ q55 q52 q58) (@Cash.Proof.both ℝ _ q47 q49 _ _ _ _ _ (@Cash.Proof.aj ℝ _ q47 _) (@Cash.Proof.aj ℝ _ q49 _) (@Cash.Proof.aj ℝ _ _ _))
     have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨75, 0, 0⟩) (⟨0, 75, 0⟩) (@Cash.Proof.epsR ℝ q5 q46) (@Eq.refl Bool true)
     have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 399⟩) (⟨75, 0, 0⟩) (⟨0, 3, 15⟩) (@Cash.Proof.epsR ℝ q5 q57) rfl
     let q62 := Cash.Proof.leaf ⟨0, 75, 0⟩ q46
     let q63 := Cash.Proof.leaf ⟨0, 3, 15⟩ q57
     have q64 := Cash.Proof.mulL _ _ _ _ _ _ q60 q61 (@Cash.Proof.aj ℝ q5 q62 q63)
     have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨75, 0, 0⟩) (⟨75, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q48) rfl
     have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 99⟩) (⟨75, 0, 0⟩) (⟨3, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q56) (@Eq.refl Bool true)
     let q67 := Cash.Proof.leaf ⟨75, 0, 3⟩ q48
     let q68 := Cash.Proof.leaf ⟨3, 0, 3⟩ q56
     have q69 := Cash.Proof.mulL _ _ _ _ _ _ q65 q66 (@Cash.Proof.aj ℝ q5 q67 q68)
     let q70 := Cash.Proof.node q67 q68
     have q71 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q62 q63) q70
     have q73 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q62
     let q74 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q62
     have q75 := Cash.Proof.left0 _ _ _ _ _ q73 (@Cash.Proof.aj ℝ q5 q74 q29)
     let q76 := Cash.Proof.node q74 q29
     have q77 := Cash.Proof.right0 _ _ _ _ _ q75 (@Cash.Proof.aj ℝ q5 q76 q63)
     have q78 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q76 q63) (Cash.Proof.node q70 q26)
     have q79 := Cash.Proof.both _ _ _ _ _ _ _ q77 (@Cash.Proof.ajs ℝ q5 q26 q70) q78
     have q81 := And.left (And.right (@Cash.Rules.abs_rule ℝ q5 (log w)))
     have q82 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (|log w|)) q21 (@Cash.Proof.ajs ℝ _ _ _)) q81
     have q83 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     let q84 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
     have q85 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q84
     have q86 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q20 q83) q85
     have q87 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q84) q26
     have q88 := Cash.Proof.hadd _ _ _ _ _ q33 q82 (Cash.Proof.left0 _ _ _ _ _ q86 q87)
     let q90 := Cash.Proof.pre w 1 Cash.Proof.eps
     have q91 := @Cash.Proof.cLeaf ℝ q5 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q92 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 w) q91
     let q93 := Cash.Proof.leaf ⟨0, 1, 0⟩ q90
     have q94 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q92 (@Cash.Proof.azl ℝ q5 q93)
     have q96 := fun (q89 : w = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q94 q89
     have q98 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q5 w) (@Cash.Proof.normAtom ℝ q5 w) (@Cash.Proof.normAtom ℝ q5 (w⁻¹))
     have q99 := Cash.Proof.preL w _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q25)
     have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 rfl
     have q101 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 w) q98 q100
     let q102 := Cash.Proof.pre w 1 q25
     have q103 := @Cash.Proof.cLeaf ℝ q5 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q104 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q101 q103) (@Cash.Proof.aj ℝ _ _ _)
     have q106 := fun (q97 : w * w⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q104 q97
     have q107 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 w))
     have q109 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     let q110 := Cash.Proof.leaf ⟨1, 0, 0⟩ q90
     have q111 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 w) q109 (@Cash.Proof.azr ℝ q5 q110)
     have q112 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q111 hw
     have q113 := @Cash.Proof.cLeaf ℝ q5 q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q115 := fun (q108 : Cash.Proof.Holds Cash.Proof.Kind.eq q93) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q108 q112 q113)
     have q116 := Or.resolve_left (Or.imp q96 q106 (And.right (And.right q107))) q115
     have q117 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q88 q116 (@Cash.Proof.left0 ℝ _ _ q26 _ _ _ (@Cash.Proof.both ℝ _ _ q84 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ q84 _)
       (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ q26))
     let q118 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
     have q119 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 ε) q109 (@Cash.Proof.azr ℝ q5 q118)
     have q120 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q119 hε
     have q121 := Cash.Proof.hmul _ _ _ _ _ q120 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) q36
     have q123 := @Cash.Proof.ajs ℝ q5 q110 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q124 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 w) q24 q123
     have q125 := @Cash.Proof.cLeaf ℝ q5 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q126 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q125
     let q127 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
     have q128 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q127
     have q129 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q127) q110
     have q130 := Cash.Proof.normSub _ _ _ _ _ q124 q126 (Cash.Proof.left0 _ _ _ _ _ q128 q129)
     have q132 := fun (q122 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q130 q122
     have q134 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q135 := Cash.Proof.both _ _ _ _ _ _ _ q134 q91 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q136 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q127
     let q137 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q127
     have q138 := Cash.Proof.left0 _ _ _ _ _ q136 (@Cash.Proof.aj ℝ q5 q137 q93)
     have q139 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q124 q135) q126 q138
     have q141 := fun (q133 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q139 q133
     have q142 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q2))
     have q144 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 (log w)))
     have q145 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q84 q29 _ (@Cash.Proof.normAtom ℝ q5 (|log w|)) (@Cash.Proof.normNeg ℝ _ _ _ q29 q21 q22) (@Cash.Proof.ajs ℝ _ q84 q29)) (And.left q144)
     have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 24⟩) (⟨6, 0, 24⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
     have q148 := Cash.Proof.hmul _ _ _ _ _ q120 (@Cash.Proof.hpos ℝ q5 (⟨6, 0, 24⟩) rfl) q147
     have q149 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ q124 q21 (@Cash.Proof.left0 ℝ _ _ q110 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q110))) lt
     have q150 := Cash.Proof.hadd _ _ _ _ _ q149 q18 (@Cash.Proof.both ℝ _ _ q110 q15 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q15) (@Cash.Proof.ajs ℝ _ q110 _) (@Cash.Proof.aj ℝ _ _ _))
     have q151 := @Cash.Proof.aLeaf ℝ q5 q9 (⟨6, 0, 24⟩) (⟨1, 0, 99⟩) (⟨1, 0, 3⟩) rfl
     let q152 := Cash.Proof.leaf ⟨1, 0, 3⟩ q9
     have q153 := Cash.Proof.right0 _ _ _ _ _ q151 (@Cash.Proof.aj ℝ q5 q152 q110)
     let q154 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
     let q155 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q154
     have q156 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q155 q15) (Cash.Proof.node q152 q110)
     have q157 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q148 q150 (Cash.Proof.right1 _ _ _ _ _ q153 q156)
     have q158 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
     have q159 := Cash.Proof.right0 _ _ _ _ _ q158 (@Cash.Proof.azl ℝ q5 q110)
     let q160 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
     have q161 := Cash.Proof.left0 _ _ _ _ _ q13 (@Cash.Proof.azl ℝ q5 q160)
     have q162 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q160
     have q163 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q20 q83) q161 q162
     have q164 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q160) q110
     have q172 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q173 := Cash.Proof.normSub _ _ _ _ _ q98 q172 (@Cash.Proof.azr ℝ q5 q26)
     have q175 := fun (q171 : 0 < w⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q173 q171
     have q178 := fun (q176 : w ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q94 q176
     have q181 := fun (q179 : Cash.Proof.Holds Cash.Proof.Kind.ge q93) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q179 q112 q113)
     have q182 := Or.resolve_right (Or.imp q175 q178 (And.left q107)) q181
     have q183 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q25) rfl
     have q184 := Cash.Proof.mulL _ _ _ _ _ _ q183 q100 (@Cash.Proof.ajs ℝ _ _ _)
     have q187 := Cash.Proof.preB (|log w|) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
     have q188 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q187 rfl
     let q190 := Cash.Proof.pre |log w| 2 Cash.Proof.eps
     have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1775, 0, 0⟩) (⟨1775, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q190) rfl
     have q193 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q90) rfl
     have q194 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q195 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q53) rfl
     have q196 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q160
     let q197 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q160
     have q198 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q194 q195 q196) q193 (@Cash.Proof.aj ℝ q5 q197 q93)
     have q199 := Cash.Proof.preR ε _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q90)
     have q200 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q199 rfl
     have q201 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q9) rfl
     have q202 := Cash.Proof.preR ε _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q53)
     have q203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q202 rfl
     let q204 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
     have q205 := Cash.Proof.mulL _ _ _ _ _ _ q201 q203 (@Cash.Proof.ajs ℝ q5 q118 q204)
     let q206 := Cash.Proof.pre ε 1 q90
     have q207 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node q204 q118) (Cash.Proof.leaf ⟨0, 1, 0⟩ q206)
     have q209 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q206) rfl
     have q210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q56) rfl
     let q211 := Cash.Proof.leaf ⟨1, 0, 3⟩ q56
     have q212 := Cash.Proof.mulL _ _ _ _ _ _ q210 q36 (@Cash.Proof.aj ℝ q5 q211 q152)
     let q213 := Cash.Proof.leaf ⟨0, 1, 3⟩ q206
     have q214 := @Cash.Proof.aj ℝ q5 q213 (Cash.Proof.node q211 q152)
     let q217 := Cash.Proof.leaf ⟨1775, 0, 0⟩ q190
     let q218 := Cash.Proof.node q217 q29
     have q219 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q29 q217) (@Cash.Proof.aj ℝ q5 q74 q218)
     let q220 := Cash.Proof.node q74 q218
     let q221 := Cash.Proof.node q63 q213
     have q222 := Cash.Proof.both _ _ _ _ _ _ _ q219 (@Cash.Proof.aj ℝ q5 q63 q213) (@Cash.Proof.aj ℝ q5 q220 q221)
     have q223 := @Cash.Proof.aLeaf ℝ q5 q56 (⟨3, 0, 3⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) rfl
     let q224 := Cash.Proof.node q67 q204
     have q225 := @Cash.Proof.left1 ℝ _ q67 q68 q211 q204 q224 q223 (@Cash.Proof.aj ℝ q5 q67 q204)
     let q226 := Cash.Proof.node q152 q26
     have q227 := Cash.Proof.both _ _ _ _ _ _ _ q225 (@Cash.Proof.ajs ℝ q5 q26 q152) (@Cash.Proof.aj ℝ q5 q224 q226)
     have q228 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q220 q221) (Cash.Proof.node q224 q226)
     have q230 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q53) rfl
     have q231 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q19)
     have q232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q231 rfl
     let q233 := Cash.Proof.pre q3 1 q19
     let q234 := Cash.Proof.leaf ⟨1, 0, 0⟩ q233
     have q235 := Cash.Proof.mulR _ _ _ _ _ _ q230 q232 (@Cash.Proof.ajs ℝ q5 q127 q234)
     have q236 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q19) rfl
     have q237 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q154
     let q238 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q154
     let q239 := Cash.Proof.node q234 q127
     have q240 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q194 q236 q237) q235 (@Cash.Proof.aj ℝ q5 q238 q239)
     have q241 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q25)
     have q242 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q241 rfl
     let q243 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
     let q244 := Cash.Proof.pre q3 1 q25
     let q245 := Cash.Proof.leaf ⟨1, 0, 0⟩ q244
     have q246 := Cash.Proof.mulL _ _ _ _ _ _ q183 q242 (@Cash.Proof.ajs ℝ q5 q243 q245)
     have q247 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q238 q239) (Cash.Proof.node q245 q243)
     have q248 := Cash.Proof.preR (log w) _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q90)
     have q249 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q248 rfl
     have q250 := Cash.Proof.mulR _ _ _ _ _ _ q193 q249 (@Cash.Proof.ajs ℝ _ q93 _)
     let q251 := Cash.Proof.pre (log w) 1 q90
     let q252 := Cash.Proof.leaf ⟨1, 0, 0⟩ q251
     let q253 := Cash.Proof.leaf ⟨1, 0, 0⟩ q102
     have q254 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node q252 q93) q253
     let q255 := Cash.Proof.node q127 q253
     have q256 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q127 q253) (@Cash.Proof.aj ℝ q5 q234 q255)
     let q257 := Cash.Proof.node q234 q255
     have q258 := Cash.Proof.left1 _ _ _ _ _ q256 (@Cash.Proof.aj ℝ q5 q238 q257)
     let q259 := Cash.Proof.node q93 q243
     have q260 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q243 q93) (@Cash.Proof.aj ℝ q5 q252 q259)
     let q261 := Cash.Proof.node q252 q259
     have q262 := Cash.Proof.left1 _ _ _ _ _ q260 (@Cash.Proof.aj ℝ q5 q245 q261)
     have q263 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q238 q257) (Cash.Proof.node q245 q261)
     have q264 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q240 q246 q247) (Cash.Proof.mulR _ _ _ _ _ _ q250 q100 q254) (Cash.Proof.both _ _ _ _ _ _ _ q258 q262 q263)
     have q266 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q233) (@Eq.refl Bool true)
     have q267 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q53) rfl
     have q268 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q102) rfl
     have q269 := Cash.Proof.mulL _ _ _ _ _ _ q267 q268 (@Cash.Proof.aj ℝ _ _ _)
     let q270 := Cash.Proof.leaf ⟨1, 0, 1⟩ q233
     let q271 := Cash.Proof.leaf ⟨0, 1, 1⟩ q53
     let q272 := Cash.Proof.leaf ⟨1, 0, 1⟩ q102
     let q273 := Cash.Proof.node q271 q272
     have q274 := Cash.Proof.mulL _ _ _ _ _ _ q266 q269 (@Cash.Proof.aj ℝ q5 q270 q273)
     have q275 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q276 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q19) rfl
     let q277 := Cash.Proof.leaf ⟨0, 1, 1⟩ q19
     have q278 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q277
     have q279 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q277) (Cash.Proof.node q270 q273)
     have q280 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q275 q276 q278) q274 q279
     have q281 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q244) (@Eq.refl Bool true)
     have q282 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q251) rfl
     have q283 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q90) rfl
     have q284 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q25) rfl
     let q285 := Cash.Proof.leaf ⟨0, 1, 1⟩ q90
     let q286 := Cash.Proof.leaf ⟨0, 1, 1⟩ q25
     have q287 := Cash.Proof.mulL _ _ _ _ _ _ q283 q284 (@Cash.Proof.aj ℝ q5 q285 q286)
     let q288 := Cash.Proof.leaf ⟨1, 0, 1⟩ q251
     let q289 := Cash.Proof.node q285 q286
     have q290 := Cash.Proof.mulL _ _ _ _ _ _ q282 q287 (@Cash.Proof.aj ℝ q5 q288 q289)
     let q291 := Cash.Proof.leaf ⟨1, 0, 1⟩ q244
     have q292 := @Cash.Proof.aj ℝ q5 q291 (Cash.Proof.node q288 q289)
     have q293 := Cash.Proof.mulL _ _ _ _ _ _ q280 (Cash.Proof.mulL _ _ _ _ _ _ q281 q290 q292) (@Cash.Proof.aj ℝ _ _ _)
     have q295 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q296 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 ε) q295
     have q297 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
     have q298 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q296 q297
     have q299 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q298 h1
     have q300 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q53) rfl
     have q301 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsL ℝ q5 q9) rfl
     let q302 := Cash.Proof.leaf ⟨0, 1, 3⟩ q9
     have q303 := Cash.Proof.mulR _ _ _ _ _ _ q300 q301 (@Cash.Proof.aj ℝ q5 q160 q302)
     have q304 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q54 rfl
     have q305 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) q51 rfl
     let q306 := Cash.Proof.leaf ⟨0, 1, 0⟩ q56
     let q307 := Cash.Proof.leaf ⟨1, 0, 3⟩ q57
     have q308 := Cash.Proof.mulR _ _ _ _ _ _ q304 q305 (@Cash.Proof.ajs ℝ q5 q306 q307)
     have q309 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q160 q307) (Cash.Proof.node q306 q302)
     have q310 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q160 q307) (@Cash.Proof.ajs ℝ q5 q302 q306) q309
     have q312 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
     have q313 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) q42 rfl
     let q314 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
     let q315 := Cash.Proof.leaf ⟨0, 1, 3⟩ q48
     have q316 := Cash.Proof.mulR _ _ _ _ _ _ q312 q313 (@Cash.Proof.aj ℝ q5 q314 q315)
     have q318 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨74, 0, 0⟩) (⟨74, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q46) rfl
     have q319 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨74, 0, 0⟩) (⟨0, 37, 1⟩) (@Cash.Proof.epsR ℝ q5 q48) rfl
     let q320 := Cash.Proof.leaf ⟨74, 0, 0⟩ q46
     let q321 := Cash.Proof.leaf ⟨0, 37, 1⟩ q48
     have q322 := Cash.Proof.mulL _ _ _ _ _ _ q318 q319 (@Cash.Proof.aj ℝ q5 q320 q321)
     have q326 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 6, 24⟩) (⟨6, 0, 24⟩) rfl
     have q327 := Cash.Proof.right0 _ _ _ _ _ q326 (@Cash.Proof.azl ℝ q5 q110)
     have q328 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q329 := Cash.Proof.both _ _ _ _ _ _ _ q328 q125 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q330 := @Cash.Proof.right1 ℝ _ q155 (Cash.Proof.node q84 q127) (Cash.Proof.node q15 q160) Cash.Proof.z q155 q329 (@Cash.Proof.azr ℝ q5 q155)
     have q331 := Cash.Proof.both _ _ _ _ _ _ _ q330 q327 (@Cash.Proof.aj ℝ q5 q155 q110)
     have q332 := @Cash.Proof.aLeaf ℝ q5 q9 (⟨1, 0, 99⟩) (⟨0, 1, 3⟩) (⟨0, 6, 24⟩) rfl
     have q333 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q15 q160) (Cash.Proof.leaf ⟨0, 6, 24⟩ q9)
     have q334 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q15 q160) q332 q333
     have q336 := Cash.Proof.preR w _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q12)
     have q337 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q336 rfl
     have q338 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q12) rfl
     have q339 := Cash.Proof.preR (log w) _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q12)
     have q340 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q339 rfl
     let q341 := Cash.Proof.pre (log w) 1 q12
     let q342 := Cash.Proof.leaf ⟨1, 0, 0⟩ q341
     have q343 := Cash.Proof.mulR _ _ _ _ _ _ q338 q340 (@Cash.Proof.aj ℝ q5 q84 q342)
     let q344 := Cash.Proof.pre w 1 q12
     have q345 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q84 q342) (Cash.Proof.leaf ⟨0, 1, 0⟩ q344)
     have q346 := Cash.Proof.preL ε _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q90)
     have q347 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) q346 rfl
     have q348 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 99⟩) (⟨0, 1, 0⟩) (⟨0, 1, 99⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
     have q349 := Cash.Proof.preL ε _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q19)
     have q350 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 99⟩) (⟨0, 1, 0⟩) (⟨0, 1, 99⟩) q349 rfl
     have q351 := Cash.Proof.mulR _ _ _ _ _ _ q348 q350 (@Cash.Proof.ajs ℝ _ _ _)
     let q352 := Cash.Proof.pre ε 1 q19
     let q353 := Cash.Proof.leaf ⟨0, 1, 99⟩ q9
     have q354 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 99⟩ q352) q353) (Cash.Proof.leaf ⟨1, 0, 99⟩ q206)
     have q355 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q343 q337 q345) (Cash.Proof.mulR _ _ _ _ _ _ q351 q347 q354) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q84 q342 _ _ _ (@Cash.Proof.aj ℝ _ q342 _)
       (@Cash.Proof.aj ℝ _ q84 _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q357 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨25, 0, 0⟩) (⟨25, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q12) rfl
     have q358 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨25, 0, 0⟩) (⟨25, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q341) (@Eq.refl Bool true)
     have q359 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 99⟩) (⟨25, 0, 0⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q206) rfl
     let q360 := Cash.Proof.leaf ⟨25, 0, 0⟩ q341
     let q361 := Cash.Proof.leaf ⟨1, 0, 3⟩ q206
     have q362 := Cash.Proof.mulL _ _ _ _ _ _ q358 q359 (@Cash.Proof.aj ℝ q5 q360 q361)
     let q363 := Cash.Proof.leaf ⟨25, 0, 0⟩ q12
     have q364 := @Cash.Proof.aj ℝ q5 q363 (Cash.Proof.node q360 q361)
     have q365 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨25, 0, 0⟩) (⟨0, 25, 0⟩) (@Cash.Proof.epsR ℝ q5 q344) rfl
     have q366 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 99⟩) (⟨25, 0, 0⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q352) rfl
     have q367 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 99⟩) (⟨25, 0, 0⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
     have q368 := Cash.Proof.mulL _ _ _ _ _ _ q366 q367 (@Cash.Proof.aj ℝ _ _ q302)
     let q369 := Cash.Proof.leaf ⟨0, 25, 0⟩ q344
     let q370 := Cash.Proof.leaf ⟨0, 1, 3⟩ q352
     let q371 := Cash.Proof.node q370 q302
     have q372 := Cash.Proof.mulL _ _ _ _ _ _ q365 q368 (@Cash.Proof.aj ℝ q5 q369 q371)
     have q373 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q357 q362 q364) q372 (@Cash.Proof.aj ℝ _ _ _)
     have q376 := @Cash.Proof.ajs ℝ q5 q320 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     let q377 := Cash.Proof.leaf ⟨0, 1, 0⟩ q102
     let q378 := Cash.Proof.node q360 q377
     have q379 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q360 q377) (@Cash.Proof.aj ℝ q5 q378 q361)
     let q380 := Cash.Proof.node q378 q361
     have q381 := Cash.Proof.left1 _ _ _ _ _ q379 (@Cash.Proof.aj ℝ q5 q363 q380)
     let q382 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q320
     let q383 := Cash.Proof.node q363 q380
     have q384 := Cash.Proof.both _ _ _ _ _ _ _ q376 q381 (@Cash.Proof.aj ℝ q5 q382 q383)
     let q385 := Cash.Proof.node q369 q321
     have q386 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q382 q383) (Cash.Proof.node q385 q371)
     let q388 := Cash.Proof.node q307 q360
     have q389 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q307 q360) (@Cash.Proof.aj ℝ q5 q388 q377)
     let q390 := Cash.Proof.node q388 q377
     have q391 := Cash.Proof.right0 _ _ _ _ _ q389 (@Cash.Proof.aj ℝ q5 q390 q361)
     let q392 := Cash.Proof.node q390 q361
     have q393 := Cash.Proof.left1 _ _ _ _ _ q391 (@Cash.Proof.aj ℝ q5 q160 q392)
     let q394 := Cash.Proof.node q160 q392
     have q395 := Cash.Proof.right1 _ _ _ _ _ q393 (@Cash.Proof.aj ℝ q5 q363 q394)
     let q396 := Cash.Proof.node q363 q394
     have q397 := Cash.Proof.right1 _ _ _ _ _ q395 (@Cash.Proof.aj ℝ q5 q382 q396)
     have q398 := @Cash.Proof.aLeaf ℝ q5 q9 (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) (⟨0, 1, 1⟩) rfl
     let q399 := Cash.Proof.leaf ⟨0, 1, 1⟩ q9
     let q400 := Cash.Proof.node q370 q399
     have q401 := @Cash.Proof.right1 ℝ _ q370 q302 q302 q399 q400 q398 (@Cash.Proof.aj ℝ q5 q370 q399)
     let q402 := Cash.Proof.node q385 q306
     have q403 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q306 q385) q401 (@Cash.Proof.aj ℝ q5 q402 q400)
     have q404 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q382 q396) (Cash.Proof.node q402 q400)
     have q406 := @Cash.Proof.aLeaf ℝ q5 q53 (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) rfl
     have q407 := @Cash.Proof.aLeaf ℝ q5 q102 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
     let q408 := Cash.Proof.leaf ⟨0, 1, 1⟩ q102
     have q409 := Cash.Proof.right1 _ _ _ _ _ q407 (@Cash.Proof.aj ℝ q5 q388 q408)
     let q410 := Cash.Proof.node q388 q408
     have q411 := Cash.Proof.right0 _ _ _ _ _ q409 (@Cash.Proof.aj ℝ q5 q410 q361)
     let q412 := Cash.Proof.leaf ⟨1, 0, 1⟩ q53
     let q413 := Cash.Proof.node q410 q361
     have q414 := Cash.Proof.both _ _ _ _ _ _ _ q406 q411 (@Cash.Proof.aj ℝ q5 q412 q413)
     let q415 := Cash.Proof.node q270 q363
     let q416 := Cash.Proof.node q412 q413
     have q417 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q270 q363) q414 (@Cash.Proof.aj ℝ q5 q415 q416)
     have q418 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) rfl
     have q419 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨3, 0, 1⟩ Cash.Proof.eps) q320
     let q420 := Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 1⟩ Cash.Proof.eps) q320
     have q421 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q320 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨3, 0, 1⟩ Cash.Proof.eps) q420 q418 q419
     have q422 := Cash.Proof.left0 _ _ _ _ _ q421 (@Cash.Proof.aj ℝ q5 q420 q277)
     let q423 := Cash.Proof.node q420 q277
     let q424 := Cash.Proof.node q415 q416
     have q425 := Cash.Proof.both _ _ _ _ _ _ _ q422 q417 (@Cash.Proof.aj ℝ q5 q423 q424)
     let q426 := Cash.Proof.node q291 q306
     have q427 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q291 q306) (@Cash.Proof.aj ℝ q5 q385 q426)
     let q428 := Cash.Proof.node q288 q370
     let q429 := Cash.Proof.node q399 q289
     have q430 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q288 q370) (@Cash.Proof.ajs ℝ q5 q289 q399) (@Cash.Proof.aj ℝ q5 q428 q429)
     let q431 := Cash.Proof.node q385 q426
     let q432 := Cash.Proof.node q428 q429
     have q433 := Cash.Proof.both _ _ _ _ _ _ _ q427 q430 (@Cash.Proof.aj ℝ q5 q431 q432)
     have q434 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q423 q424) (Cash.Proof.node q431 q432)
     have q436 := @Cash.Proof.cLeaf ℝ q5 q206 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
     have q437 := @Cash.Proof.aLeaf ℝ q5 q57 (⟨0, 3, 15⟩) (⟨1, 0, 3⟩) (⟨1, 0, 15⟩) rfl
     have q438 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 15⟩ q57) q360
     let q439 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 15⟩ q57) q360
     have q440 := @Cash.Proof.right0 ℝ _ q307 q360 q63 (Cash.Proof.leaf ⟨1, 0, 15⟩ q57) q439 q437 q438
     have q441 := Cash.Proof.right0 _ _ _ _ _ q440 (@Cash.Proof.aj ℝ q5 q439 q408)
     let q442 := Cash.Proof.node q439 q408
     have q443 := Cash.Proof.both _ _ _ _ _ _ _ q441 q436 (@Cash.Proof.azr ℝ q5 q442)
     let q444 := Cash.Proof.node q412 q442
     have q445 := @Cash.Proof.right1 ℝ _ q412 q413 q221 q442 q444 q443 (@Cash.Proof.aj ℝ q5 q412 q442)
     have q446 := @Cash.Proof.right1 ℝ _ q415 q416 q221 q444 (Cash.Proof.node q415 q444) q445 (@Cash.Proof.aj ℝ q5 q415 q444)
     have q447 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨3, 0, 1⟩) (⟨1, 0, 1⟩) rfl
     have q448 := @Cash.Proof.aLeaf ℝ q5 q46 (⟨0, 75, 0⟩) (⟨74, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q449 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q47
     let q450 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q47
     have q451 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q62 (Cash.Proof.leaf ⟨3, 0, 1⟩ Cash.Proof.eps) q320 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q47 q450 q447 q448 q449
     have q452 := @Cash.Proof.aLeaf ℝ q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     let q453 := Cash.Proof.leaf ⟨1, 0, 1⟩ q19
     let q454 := Cash.Proof.node q217 q453
     have q455 := @Cash.Proof.left1 ℝ _ q217 q29 q277 q453 q454 q452 (@Cash.Proof.aj ℝ q5 q217 q453)
     have q456 := Cash.Proof.both _ _ _ _ _ _ _ q451 q455 (@Cash.Proof.aj ℝ q5 q450 q454)
     have q457 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q450 q454) (Cash.Proof.node q415 q444)
     have q458 := @Cash.Proof.aLeaf ℝ q5 q9 (⟨1, 0, 3⟩) (⟨0, 1, 1⟩) (⟨0, 1, 3⟩) rfl
     have q459 := @Cash.Proof.aLeaf ℝ q5 q25 (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     let q460 := Cash.Proof.leaf ⟨1, 0, 1⟩ q25
     have q461 := Cash.Proof.right1 _ _ _ _ _ q459 (@Cash.Proof.aj ℝ q5 q285 q460)
     let q462 := Cash.Proof.node q285 q460
     have q463 := Cash.Proof.both _ _ _ _ _ _ _ q458 q461 (@Cash.Proof.aj ℝ q5 q302 q462)
     let q464 := Cash.Proof.node q302 q462
     have q465 := Cash.Proof.right1 _ _ _ _ _ q463 (@Cash.Proof.aj ℝ q5 q428 q464)
     have q466 := @Cash.Proof.cLeaf ℝ q5 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q467 := @Cash.Proof.right1 ℝ _ q291 q306 q204 Cash.Proof.z q291 q466 (@Cash.Proof.azr ℝ q5 q291)
     have q468 := @Cash.Proof.aLeaf ℝ q5 q48 (⟨75, 0, 3⟩) (⟨0, 37, 1⟩) (⟨1, 0, 3⟩) rfl
     let q469 := Cash.Proof.node q369 q49
     have q470 := @Cash.Proof.right1 ℝ _ q369 q321 q67 q49 q469 q468 (@Cash.Proof.aj ℝ q5 q369 q49)
     have q471 := Cash.Proof.both _ _ _ _ _ _ _ q470 q467 (@Cash.Proof.aj ℝ q5 q469 q291)
     have q472 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q469 q291) (Cash.Proof.node q428 q464)
     have q473 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q456 q446 q457) (Cash.Proof.both _ _ _ _ _ _ _ q471 q465 q472) (@Cash.Proof.aj ℝ _ _ _)
     have q475 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q336 rfl
     have q476 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q12) rfl
     have q477 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q339 rfl
     let q478 := Cash.Proof.leaf ⟨0, 1, 0⟩ q341
     have q479 := Cash.Proof.mulR _ _ _ _ _ _ q476 q477 (@Cash.Proof.aj ℝ q5 q15 q478)
     have q480 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q15 q478) (Cash.Proof.leaf ⟨1, 0, 0⟩ q344)
     have q482 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨25, 0, 0⟩) (⟨25, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q344) rfl
     have q483 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨25, 0, 0⟩) (⟨0, 25, 0⟩) (@Cash.Proof.epsR ℝ q5 q12) rfl
     have q484 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨25, 0, 0⟩) (⟨0, 25, 0⟩) (@Cash.Proof.epsR ℝ q5 q341) rfl
     let q485 := Cash.Proof.leaf ⟨0, 25, 0⟩ q12
     let q486 := Cash.Proof.leaf ⟨0, 25, 0⟩ q341
     have q487 := Cash.Proof.mulL _ _ _ _ _ _ q483 q484 (@Cash.Proof.aj ℝ q5 q485 q486)
     let q488 := Cash.Proof.leaf ⟨25, 0, 0⟩ q344
     have q489 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q485 q486) q488
     have q491 := Cash.Proof.preL ε _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q12)
     have q492 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q491 rfl
     have q493 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) q51 rfl
     have q494 := Cash.Proof.mulR _ _ _ _ _ _ q492 q493 (@Cash.Proof.ajs ℝ _ _ _)
     have q495 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 99⟩) (⟨71, 0, 3⟩) (⟨71, 0, 399⟩) (@Cash.Proof.epsR ℝ q5 q57) rfl
     have q496 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨71, 0, 3⟩) (⟨0, 71, 3⟩) (@Cash.Proof.epsR ℝ q5 q48) rfl
     have q497 := Cash.Proof.mulL _ _ _ _ _ _ q495 q496 (@Cash.Proof.aj ℝ _ _ _)
     have q498 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q120 q18 q494) (@Cash.Proof.hpos ℝ q5 (⟨71, 0, 3⟩) rfl) q497
     have q500 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q501 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q53) rfl
     have q502 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q25) rfl
     have q503 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q241 rfl
     let q504 := Cash.Proof.leaf ⟨0, 1, 0⟩ q244
     have q505 := Cash.Proof.mulL _ _ _ _ _ _ q502 q503 (@Cash.Proof.ajs ℝ q5 q243 q504)
     let q506 := Cash.Proof.node q504 q243
     have q507 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q500 q501 q196) q505 (@Cash.Proof.aj ℝ q5 q197 q506)
     have q508 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q90) rfl
     have q509 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q99 rfl
     have q510 := Cash.Proof.mulR _ _ _ _ _ _ q508 q509 (@Cash.Proof.ajs ℝ q5 q93 q253)
     let q511 := Cash.Proof.node q160 q253
     have q512 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q511
     have q513 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q160 q253) q512
     have q514 := @Cash.Proof.left1 ℝ _ q504 q243 q93 q259 (Cash.Proof.node q504 q259) (@Cash.Proof.ajs ℝ q5 q243 q93) (@Cash.Proof.aj ℝ q5 q504 q259)
     have q515 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q511) (Cash.Proof.node q504 q259)
     have q516 := Cash.Proof.mulL _ _ _ _ _ _ q507 q510 (Cash.Proof.both _ _ _ _ _ _ _ q513 q514 q515)
     have q518 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q19) rfl
     have q519 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q231 rfl
     let q520 := Cash.Proof.leaf ⟨0, 1, 0⟩ q233
     have q521 := Cash.Proof.mulR _ _ _ _ _ _ q501 q519 (@Cash.Proof.ajs ℝ q5 q160 q520)
     let q522 := Cash.Proof.node q520 q160
     have q523 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q500 q518 q237) q521 (@Cash.Proof.aj ℝ q5 q238 q522)
     have q524 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q238 q522) q506
     let q525 := Cash.Proof.node q520 q511
     have q526 := @Cash.Proof.left1 ℝ _ q520 q160 q253 q511 q525 (@Cash.Proof.aj ℝ q5 q160 q253) (@Cash.Proof.aj ℝ q5 q520 q511)
     have q527 := Cash.Proof.left1 _ _ _ _ _ q526 (@Cash.Proof.aj ℝ q5 q238 q525)
     have q528 := @Cash.Proof.left1 ℝ _ q504 q243 (Cash.Proof.node q252 q93) q261 (Cash.Proof.node q504 q261) q260 (@Cash.Proof.aj ℝ q5 q504 q261)
     have q529 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q238 q525) (Cash.Proof.node q504 q261)
     have q530 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q248 rfl
     have q531 := Cash.Proof.mulR _ _ _ _ _ _ q508 q530 (@Cash.Proof.ajs ℝ q5 q93 q252)
     have q532 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q523 q505 q524) (Cash.Proof.mulR _ _ _ _ _ _ q531 q509 q254) (Cash.Proof.both _ _ _ _ _ _ _ q527 q528 q529)
     have q534 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q535 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q19) rfl
     have q536 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q453
     have q537 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q233) rfl
     have q538 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q53) rfl
     have q539 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q102) rfl
     have q540 := Cash.Proof.mulL _ _ _ _ _ _ q538 q539 (@Cash.Proof.aj ℝ q5 q271 q408)
     let q541 := Cash.Proof.node q271 q408
     have q542 := Cash.Proof.mulL _ _ _ _ _ _ q537 q540 (@Cash.Proof.aj ℝ q5 q270 q541)
     have q543 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q453) (Cash.Proof.node q270 q541)
     have q544 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q534 q535 q536) q542 q543
     have q545 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q244) rfl
     have q546 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q251) rfl
     have q547 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q90) rfl
     have q548 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q25) rfl
     let q549 := Cash.Proof.leaf ⟨1, 0, 1⟩ q90
     have q550 := Cash.Proof.mulL _ _ _ _ _ _ q547 q548 (@Cash.Proof.aj ℝ q5 q549 q460)
     let q551 := Cash.Proof.leaf ⟨0, 1, 1⟩ q251
     let q552 := Cash.Proof.node q549 q460
     have q553 := Cash.Proof.mulL _ _ _ _ _ _ q546 q550 (@Cash.Proof.aj ℝ q5 q551 q552)
     have q554 := @Cash.Proof.aj ℝ q5 q291 (Cash.Proof.node q551 q552)
     have q555 := Cash.Proof.mulL _ _ _ _ _ _ q544 (Cash.Proof.mulL _ _ _ _ _ _ q545 q553 q554) (@Cash.Proof.aj ℝ _ _ _)
     have q556 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q557 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q453
     have q558 := @Cash.Proof.aLeaf ℝ q5 q53 (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q559 := @Cash.Proof.aLeaf ℝ q5 q102 (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q560 := Cash.Proof.both _ _ _ _ _ _ _ q558 q559 (@Cash.Proof.aj ℝ q5 q412 q272)
     let q561 := Cash.Proof.node q412 q272
     have q562 := Cash.Proof.right1 _ _ _ _ _ q560 (@Cash.Proof.aj ℝ q5 q270 q561)
     let q563 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q453
     have q564 := @Cash.Proof.aj ℝ q5 q563 (Cash.Proof.node q270 q561)
     have q565 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q556 q557) q562 q564
     have q566 := @Cash.Proof.aLeaf ℝ q5 q244 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q567 := @Cash.Proof.aLeaf ℝ q5 q90 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q568 := @Cash.Proof.aLeaf ℝ q5 q25 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q569 := Cash.Proof.both _ _ _ _ _ _ _ q567 q568 (@Cash.Proof.aj ℝ q5 q285 q286)
     let q570 := Cash.Proof.node q551 q289
     have q571 := @Cash.Proof.right1 ℝ _ q551 q552 q259 q289 q570 q569 (@Cash.Proof.aj ℝ q5 q551 q289)
     let q572 := Cash.Proof.leaf ⟨0, 1, 1⟩ q244
     have q573 := Cash.Proof.both _ _ _ _ _ _ _ q566 q571 (@Cash.Proof.aj ℝ q5 q572 q570)
     have q574 := Cash.Proof.both _ _ _ _ _ _ _ q565 q573 (@Cash.Proof.aj ℝ _ _ _)
     let q576 := Cash.Proof.node (Cash.Proof.leaf ⟨71, 0, 399⟩ q57) q486
     let q577 := Cash.Proof.node q576 q272
     have q578 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q576 q272) (@Cash.Proof.aj ℝ q5 q412 q577)
     let q579 := Cash.Proof.node q270 q485
     let q580 := Cash.Proof.node q412 q577
     have q581 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q485 q270) q578 (@Cash.Proof.aj ℝ q5 q579 q580)
     let q582 := Cash.Proof.node q579 q580
     have q583 := Cash.Proof.right1 _ _ _ _ _ q581 (@Cash.Proof.aj ℝ q5 q563 q582)
     let q584 := Cash.Proof.node q488 (Cash.Proof.leaf ⟨0, 71, 3⟩ q48)
     let q585 := Cash.Proof.node q584 q572
     have q586 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q584 q572) (@Cash.Proof.aj ℝ q5 q585 q570)
     have q587 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q563 q582) (Cash.Proof.node q585 q570)
     have q589 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q51 rfl
     have q590 := @Cash.Proof.ajs ℝ q5 q118 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57)
     have q591 := Cash.Proof.hmul _ _ _ _ _ q299 q120 (Cash.Proof.mulL _ _ _ _ _ _ q201 q589 q590)
     have q592 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 24⟩) (⟨0, 6, 24⟩) (@Cash.Proof.epsR ℝ q5 q57) rfl
     let q593 := Cash.Proof.leaf ⟨0, 6, 24⟩ q57
     let q594 := Cash.Proof.leaf ⟨6, 0, 24⟩ q9
     have q595 := Cash.Proof.mulL _ _ _ _ _ _ q592 q147 (@Cash.Proof.aj ℝ q5 q593 q594)
     have q596 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q591 (@Cash.Proof.hpos ℝ q5 (⟨6, 0, 24⟩) rfl) q595
     have q599 := fun (q597 : |log w| = log w) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q29 q15 _ (@Cash.Proof.normAtom ℝ q5 (log w)) q14 (@Cash.Proof.aj ℝ _ q29 q15)) q597
     have q602 := fun (q600 : |log w| = -log w) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q154 q15 _ q21 q14 (@Cash.Proof.aj ℝ _ q154 q15)) q600
     have q604 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q25) rfl
     have q605 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q606 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q19) rfl
     have q607 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q19)
     let q608 := Cash.Proof.leaf ⟨2, 0, 0⟩ q25
     have q609 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q19)) q608
     have q610 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q605 q606 q607) q604 q609
     have q611 := Cash.Proof.hmul _ _ _ _ _ q33 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q610
     have q612 := @Cash.Proof.aLeaf ℝ q5 q19 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q613 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q29
     let q614 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q29
     have q615 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q612 q613) (@Cash.Proof.aj ℝ q5 q614 q84)
     have q616 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q614 q84) q608
     have q617 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q611 q82 (Cash.Proof.left0 _ _ _ _ _ q615 q616)
     have q618 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q619 := Cash.Proof.left0 _ _ _ _ _ q618 (@Cash.Proof.azl ℝ q5 q29)
     let q620 := Cash.Proof.leaf ⟨0, 2, 0⟩ q102
     let q621 := Cash.Proof.node q84 q620
     have q622 := Cash.Proof.both _ _ _ _ _ _ _ q619 (@Cash.Proof.aj ℝ q5 q84 q620) (@Cash.Proof.aj ℝ q5 q29 q621)
     have q623 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q29 q621) q608
     have q624 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q625 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q102) rfl
     have q626 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q620
     have q627 := Cash.Proof.heqMul _ _ _ q116 (Cash.Proof.mulL _ _ _ _ _ _ q624 q625 q626)
     have q628 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q617 q627 (Cash.Proof.left0 _ _ _ _ _ q622 q623)
     have q629 := @Cash.Proof.cLeaf ℝ q5 q25 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q630 := @Cash.Proof.cLeaf ℝ q5 q102 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q631 := Cash.Proof.left1 _ _ _ _ _ q630 (@Cash.Proof.azr ℝ q5 q84)
     have q632 := Cash.Proof.left1 _ _ _ _ _ q631 (@Cash.Proof.aj ℝ q5 q29 q84)
     have q633 := Cash.Proof.both _ _ _ _ _ _ _ q632 q629 (@Cash.Proof.azr ℝ q5 (Cash.Proof.node q29 q84))
     have q634 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q102) rfl
     have q635 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q25) rfl
     have q636 := Cash.Proof.mulL _ _ _ _ _ _ q634 q635 (@Cash.Proof.aj ℝ _ _ _)
     have q639 := Cash.Proof.both _ _ _ _ _ _ _ q22 q328 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q643 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q19) rfl
     have q644 := Cash.Proof.mulL _ _ _ _ _ _ q643 q338 (@Cash.Proof.aj ℝ q5 q154 q84)
     have q646 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q19)
     have q647 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q646 rfl
     have q648 := @Cash.Proof.mulL ℝ _ q29 q15 q160 q234 q47 (Cash.Proof.node q47 q234) q647 q45 (@Cash.Proof.ajs ℝ q5 q234 q47)
     have q649 := Cash.Proof.preR ε _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q19)
     have q650 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) q649 rfl
     have q651 := Cash.Proof.mulL _ _ _ _ _ _ q650 q43 (@Cash.Proof.ajs ℝ q5 q370 q49)
     have q652 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q47 q234) (Cash.Proof.node q49 q370)
     have q654 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q46) rfl
     have q655 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q233) rfl
     have q656 := @Cash.Proof.mulL ℝ _ q47 q234 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q314 q520 (Cash.Proof.node q314 q520) q654 q655 (@Cash.Proof.aj ℝ q5 q314 q520)
     have q657 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q48) rfl
     have q658 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q352) rfl
     have q659 := Cash.Proof.mulL _ _ _ _ _ _ q657 q658 (@Cash.Proof.aj ℝ _ q315 _)
     let q660 := Cash.Proof.leaf ⟨1, 0, 3⟩ q352
     have q661 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q314 q520) (Cash.Proof.node q315 q660)
     have q663 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q187 rfl
     have q664 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) q42 rfl
     have q665 := Cash.Proof.mulR _ _ _ _ _ _ q663 q664 (@Cash.Proof.aj ℝ _ _ _)
     have q667 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1775, 0, 0⟩) (⟨0, 1775, 0⟩) (@Cash.Proof.epsR ℝ q5 q190) rfl
     have q668 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 99⟩) (⟨1775, 0, 0⟩) (⟨71, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q48) rfl
     have q669 := Cash.Proof.mulL _ _ _ _ _ _ q667 q668 (@Cash.Proof.aj ℝ _ _ _)
     have q672 := @Cash.Proof.ajs ℝ q5 q314 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     let q673 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q314
     let q674 := Cash.Proof.leaf ⟨0, 1775, 0⟩ q190
     have q675 := Cash.Proof.right0 _ _ _ _ _ q672 (@Cash.Proof.aj ℝ q5 q673 q674)
     let q676 := Cash.Proof.node q673 q674
     let q677 := Cash.Proof.node q520 q127
     have q678 := Cash.Proof.both _ _ _ _ _ _ _ q675 (@Cash.Proof.aj ℝ q5 q520 q127) (@Cash.Proof.aj ℝ q5 q676 q677)
     have q679 := @Cash.Proof.aLeaf ℝ q5 q48 (⟨0, 1, 3⟩) (⟨71, 0, 3⟩) (⟨35, 0, 1⟩) rfl
     let q680 := Cash.Proof.leaf ⟨35, 0, 1⟩ q48
     let q681 := Cash.Proof.node q660 q110
     have q682 := Cash.Proof.both _ _ _ _ _ _ _ q679 (@Cash.Proof.aj ℝ q5 q660 q110) (@Cash.Proof.aj ℝ q5 q680 q681)
     have q683 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q676 q677) (Cash.Proof.node q680 q681)
     let q685 := Cash.Proof.node q674 q154
     have q686 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q154 q674) (@Cash.Proof.aj ℝ q5 q673 q685)
     let q687 := Cash.Proof.node q520 q84
     let q688 := Cash.Proof.node q127 q593
     have q689 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q84 q520) (@Cash.Proof.ajs ℝ q5 q593 q127) (@Cash.Proof.aj ℝ q5 q687 q688)
     let q690 := Cash.Proof.node q673 q685
     let q691 := Cash.Proof.node q687 q688
     have q692 := Cash.Proof.both _ _ _ _ _ _ _ q686 q689 (@Cash.Proof.aj ℝ q5 q690 q691)
     let q693 := Cash.Proof.node q594 q110
     have q694 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q594 q110) (@Cash.Proof.aj ℝ q5 q660 q693)
     let q695 := Cash.Proof.node q660 q693
     have q696 := Cash.Proof.right1 _ _ _ _ _ q694 (@Cash.Proof.aj ℝ q5 q680 q695)
     have q697 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q690 q691) (Cash.Proof.node q680 q695)
     have q699 := @Cash.Proof.aLeaf ℝ q5 q53 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
     have q700 := @Cash.Proof.aLeaf ℝ q5 q57 (⟨71, 0, 399⟩) (⟨0, 6, 24⟩) (⟨0, 1, 15⟩) rfl
     have q701 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 15⟩ q57) q486
     let q702 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 15⟩ q57) q486
     have q703 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨71, 0, 399⟩ q57) q486 q593 (Cash.Proof.leaf ⟨0, 1, 15⟩ q57) q702 q700 q701
     have q704 := Cash.Proof.left0 _ _ _ _ _ q703 (@Cash.Proof.aj ℝ q5 q702 q272)
     let q705 := Cash.Proof.node q702 q272
     have q706 := Cash.Proof.both _ _ _ _ _ _ _ q699 q704 (@Cash.Proof.aj ℝ q5 q271 q705)
     have q707 := @Cash.Proof.aLeaf ℝ q5 q233 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
     have q708 := @Cash.Proof.aLeaf ℝ q5 q12 (⟨0, 25, 0⟩) (⟨1, 0, 0⟩) (⟨0, 24, 0⟩) rfl
     let q709 := Cash.Proof.leaf ⟨0, 1, 1⟩ q233
     have q710 := @Cash.Proof.aj ℝ q5 q709 (Cash.Proof.leaf ⟨0, 24, 0⟩ q12)
     let q711 := Cash.Proof.node q709 (Cash.Proof.leaf ⟨0, 24, 0⟩ q12)
     let q712 := Cash.Proof.node q271 q705
     have q713 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q707 q708 q710) q706 (@Cash.Proof.aj ℝ q5 q711 q712)
     have q714 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
     have q715 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q314
     let q716 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q314
     have q717 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q314 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q716 q714 q715
     have q718 := @Cash.Proof.aLeaf ℝ q5 q19 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
     let q719 := Cash.Proof.node q674 q277
     have q720 := @Cash.Proof.right1 ℝ _ q674 q154 q453 q277 q719 q718 (@Cash.Proof.aj ℝ q5 q674 q277)
     have q721 := Cash.Proof.both _ _ _ _ _ _ _ q717 q720 (@Cash.Proof.aj ℝ q5 q716 q719)
     have q722 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q716 q719) (Cash.Proof.node q711 q712)
     have q723 := @Cash.Proof.aLeaf ℝ q5 q90 (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) rfl
     have q724 := Cash.Proof.left0 _ _ _ _ _ q723 (@Cash.Proof.aj ℝ q5 q549 q286)
     let q725 := Cash.Proof.node q549 q286
     have q726 := Cash.Proof.right1 _ _ _ _ _ q724 (@Cash.Proof.aj ℝ q5 q594 q725)
     let q727 := Cash.Proof.node q551 q660
     let q728 := Cash.Proof.node q594 q725
     have q729 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q551 q660) q726 (@Cash.Proof.aj ℝ q5 q727 q728)
     have q730 := @Cash.Proof.aLeaf ℝ q5 q48 (⟨0, 71, 3⟩) (⟨35, 0, 1⟩) (⟨0, 1, 3⟩) rfl
     let q731 := Cash.Proof.node q488 q315
     have q732 := @Cash.Proof.left1 ℝ _ q488 (Cash.Proof.leaf ⟨0, 71, 3⟩ q48) q680 q315 q731 q730 (@Cash.Proof.aj ℝ q5 q488 q315)
     have q733 := Cash.Proof.left0 _ _ _ _ _ q732 (@Cash.Proof.aj ℝ q5 q731 q572)
     have q734 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q731 q572) (Cash.Proof.node q727 q728)
     have q735 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q721 q713 q722) (Cash.Proof.both _ _ _ _ _ _ _ q733 q729 q734) (@Cash.Proof.aj ℝ _ _ _)
     have q737 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q738 := @Cash.Proof.cLeaf ℝ q5 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q739 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q47 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q314 Cash.Proof.z Cash.Proof.z Cash.Proof.z q737 q738 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q740 := @Cash.Proof.cLeaf ℝ q5 q190 (⟨1775, 0, 0⟩) (⟨0, 1775, 0⟩) rfl
     have q741 := @Cash.Proof.cLeaf ℝ q5 q19 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q742 := Cash.Proof.both _ _ _ _ _ _ _ q740 q741 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q743 := @Cash.Proof.both ℝ _ q450 q454 q716 q719 Cash.Proof.z Cash.Proof.z Cash.Proof.z q739 q742 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q744 := @Cash.Proof.cLeaf ℝ q5 q53 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q745 := @Cash.Proof.cLeaf ℝ q5 q57 (⟨1, 0, 15⟩) (⟨0, 1, 15⟩) rfl
     have q746 := @Cash.Proof.cLeaf ℝ q5 q341 (⟨25, 0, 0⟩) (⟨0, 25, 0⟩) rfl
     have q747 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 15⟩ q57) q360 (Cash.Proof.leaf ⟨0, 1, 15⟩ q57) q486 Cash.Proof.z Cash.Proof.z Cash.Proof.z q745 q746 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q748 := @Cash.Proof.cLeaf ℝ q5 q102 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q749 := @Cash.Proof.both ℝ _ q439 q408 q702 q272 Cash.Proof.z Cash.Proof.z Cash.Proof.z q747 q748 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q750 := @Cash.Proof.both ℝ _ q412 q442 q271 q705 Cash.Proof.z Cash.Proof.z Cash.Proof.z q744 q749 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q751 := @Cash.Proof.cLeaf ℝ q5 q233 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q752 := @Cash.Proof.aLeaf ℝ q5 q12 (⟨25, 0, 0⟩) (⟨0, 24, 0⟩) (⟨1, 0, 0⟩) rfl
     have q753 := @Cash.Proof.both ℝ _ q270 q363 q709 (Cash.Proof.leaf ⟨0, 24, 0⟩ q12) Cash.Proof.z q84 q84 q751 q752 (@Cash.Proof.azl ℝ q5 q84)
     have q754 := Cash.Proof.both _ _ _ _ _ _ _ q753 q750 (@Cash.Proof.azr ℝ q5 q84)
     have q755 := @Cash.Proof.both ℝ _ (Cash.Proof.node q450 q454) (Cash.Proof.node q415 q444) (Cash.Proof.node q716 q719) (Cash.Proof.node q711 q712) Cash.Proof.z q84 q84 q743 q754 (@Cash.Proof.azl ℝ q5 q84)
     have q756 := @Cash.Proof.cLeaf ℝ q5 q344 (⟨0, 25, 0⟩) (⟨25, 0, 0⟩) rfl
     have q757 := @Cash.Proof.cLeaf ℝ q5 q48 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
     have q758 := Cash.Proof.both _ _ _ _ _ _ _ q756 q757 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q759 := @Cash.Proof.cLeaf ℝ q5 q244 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q760 := @Cash.Proof.both ℝ _ q469 q291 q731 q572 Cash.Proof.z Cash.Proof.z Cash.Proof.z q758 q759 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q761 := @Cash.Proof.cLeaf ℝ q5 q251 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q762 := @Cash.Proof.cLeaf ℝ q5 q352 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
     have q763 := Cash.Proof.both _ _ _ _ _ _ _ q761 q762 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q764 := @Cash.Proof.aLeaf ℝ q5 q9 (⟨0, 1, 3⟩) (⟨6, 0, 24⟩) (⟨0, 1, 99⟩) rfl
     have q765 := @Cash.Proof.cLeaf ℝ q5 q90 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q766 := @Cash.Proof.cLeaf ℝ q5 q25 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q767 := Cash.Proof.both _ _ _ _ _ _ _ q765 q766 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q768 := Cash.Proof.both _ _ _ _ _ _ _ q764 q767 (@Cash.Proof.azr ℝ q5 q353)
     have q769 := @Cash.Proof.both ℝ _ q428 q464 q727 q728 Cash.Proof.z q353 q353 q763 q768 (@Cash.Proof.azl ℝ q5 q353)
     have q770 := @Cash.Proof.both ℝ _ (Cash.Proof.node q469 q291) (Cash.Proof.node q428 q464) (Cash.Proof.node q731 q572) (Cash.Proof.node q727 q728) Cash.Proof.z q353 q353 q760 q769 (@Cash.Proof.azl ℝ q5 q353)
     have q771 := Cash.Proof.both _ _ _ _ _ _ _ q755 q770 (@Cash.Proof.aj ℝ q5 q84 q353)
     have q773 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 99⟩) (⟨0, 1, 99⟩) rfl
     have q774 := Cash.Proof.both _ _ _ _ _ _ _ q328 q773 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q776 := fun (q1 : ¬q3 ≤ ε / 4) => have q41 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q40 (Cash.Proof.negLE _ _ _ q1) :); have q72 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q18 q41 q59)
       (@Cash.Proof.hpos ℝ q5 (⟨75, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q64 q69 q71) :); have q80 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q33 q72 q79 :); have q146 := (Cash.Proof.hadd _ _ _ _ _ q145 q41
       (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q29 q84 _ _ _ (@Cash.Proof.aj ℝ _ q84 _) (@Cash.Proof.aj ℝ _ q29 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q165 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q146 q157 (Cash.Proof.both _ _ _ _ _ _ _ q163 q159 q164) :); have q167 := (fun (q143 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q137 q93)) =>
       have q166 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q143 q165 (@Cash.Proof.both ℝ _ q137 q93 _ q110 _ _ _ (@Cash.Proof.both ℝ _ _ q127 _ q160 _ _ _ q23 (@Cash.Proof.cLeaf ℝ _ q53 _ _ (@Eq.refl Bool true))
       (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q113 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q166 :) :); have q168 := (Or.resolve_right (Or.imp q132 q141 (And.right q142)) q167 :);
       have q169 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q121 q168 (@Cash.Proof.right1 ℝ _ _ q110 q152 _ _ (@Cash.Proof.aj ℝ q5 q152 q110) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q170 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q41 q169 (@Cash.Proof.both ℝ _ q160 _ _ _ _ q110 _ (@Cash.Proof.right1 ℝ _ _ q127 q160 _ _ q125 q83) q159 (@Cash.Proof.aj ℝ _ _ q110)) :);
       have q185 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q170 q182 q184 :); have q186 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q117 q185 (@Cash.Proof.both ℝ _ _ q26 _ _ q84 _ q84
       (@Cash.Proof.left1 ℝ _ q84 _ _ _ q84 (@Cash.Proof.cLeaf ℝ _ q102 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q84)) (@Cash.Proof.cLeaf ℝ _ q25 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q84)) :);
       have q189 := (Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q186 q186 q188 :); have q192 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q189 (@Cash.Proof.hpos ℝ q5 (⟨1775, 0, 0⟩) rfl) q191 :);
       have q208 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q168 q198) (Cash.Proof.mulL _ _ _ _ _ _ q205 q200 q207) :); have q215 := (Cash.Proof.heqMul _ _ _ q208 (Cash.Proof.mulL _ _ _ _ _ _ q209 q212 q214) :);
       have q216 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q192 q215 (@Cash.Proof.right0 ℝ _ q213 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q213) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q229 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q80 q216 (Cash.Proof.both _ _ _ _ _ _ _ q222 q227 q228) :); have q265 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q165 q33 q264 :);
       have q294 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q265 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q293 :); have q311 := (Cash.Proof.hmul _ _ _ _ _ q299 q41 (Cash.Proof.mulL _ _ _ _ _ _ q303 q308 q310) :);
       have q317 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q186 q41 q316 :); have q323 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q317 (@Cash.Proof.hpos ℝ q5 (⟨74, 0, 0⟩) rfl) q322 :);
       have q324 := (Cash.Proof.hadd _ _ _ _ _ q168 q82 (@Cash.Proof.left0 ℝ _ _ q110 _ _ _ (@Cash.Proof.both ℝ _ _ q127 q154 q84 q155 _ _ (@Cash.Proof.aj ℝ _ _ q154) (@Cash.Proof.ajs ℝ _ q127 q84) (@Cash.Proof.aj ℝ _ q155 _))
       (@Cash.Proof.aj ℝ _ _ q110)) :); have q325 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q148 q324 (@Cash.Proof.right1 ℝ _ _ q110 _ _ _ (@Cash.Proof.aj ℝ _ _ q110) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q335 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hadd _ _ _ _ _ q18 q41 q334) q325 q331 :); have q356 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q18 q335 q355 :);
       have q374 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q356 (@Cash.Proof.hpos ℝ q5 (⟨25, 0, 0⟩) rfl) q373 :); have q375 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q323 q374
       (@Cash.Proof.both ℝ _ q320 q321 _ _ _ _ _ (@Cash.Proof.aj ℝ _ q320 _) (@Cash.Proof.right0 ℝ _ q369 q371 q321 _ _ (@Cash.Proof.ajs ℝ _ q321 q369) (@Cash.Proof.aj ℝ _ _ q371)) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q387 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q375 q116 (Cash.Proof.left0 _ _ _ _ _ q384 q386) :); have q405 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q311 q387
       (Cash.Proof.both _ _ _ _ _ _ _ q397 q403 q404) :); have q435 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q294 q405 (Cash.Proof.both _ _ _ _ _ _ _ q425 q433 q434) :);
       have q474 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q229 q435 q473 :); have q481 := (Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q186 q335 (Cash.Proof.mulR _ _ _ _ _ _ q479 q475 q480) :);
       have q490 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q481 (@Cash.Proof.hpos ℝ q5 (⟨25, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q487 q482 q489) :);
       have q499 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q490 q498 (@Cash.Proof.both ℝ _ _ q488 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q485 q486 _ _ _ (@Cash.Proof.ajs ℝ _ q486 _) (@Cash.Proof.aj ℝ _ q485 _))
       (@Cash.Proof.aj ℝ _ q488 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q517 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q168 q198) q516 :); have q533 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q168 q198) q532 :);
       have q575 := (Cash.Proof.hadd _ _ _ _ _ q517 (Cash.Proof.heqMul _ _ _ q533 q555) q574 :); have q588 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q499 q575 (Cash.Proof.both _ _ _ _ _ _ _ q583 q586 q587) :);
       have q637 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q185 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q636 :); have q638 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q628 q637 q633 :); have q641 := (fun
       (q603 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q154 q15)) => have q640 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q603 q638 q639 :); (Cash.Proof.hfalse q640 :) :); have q642 := (Or.resolve_right (Or.imp q599 q602
       (And.right q144)) q641 :); have q645 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q596 (Cash.Proof.heqMul _ _ _ q642 q644) (@Cash.Proof.left0 ℝ _ q593 q594 _ _ _ (@Cash.Proof.right1 ℝ _ q154 q84 q593 _ _
       (@Cash.Proof.ajs ℝ _ q593 q84) (@Cash.Proof.aj ℝ _ q154 _)) (@Cash.Proof.aj ℝ _ _ q594)) :); have q653 := (Cash.Proof.heqMul _ _ _ q642 (Cash.Proof.mulR _ _ _ _ _ _ q648 q651 q652) :); have q662 := (Cash.Proof.heqMul _ _ _ q653
       (Cash.Proof.mulL _ _ _ _ _ _ q656 q659 q661) :); have q666 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q186 q18 q665 :); have q670 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q666 (@Cash.Proof.hpos ℝ q5
       (⟨1775, 0, 0⟩) rfl) q669 :); have q671 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q168 q670 (@Cash.Proof.both ℝ _ _ q110 _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ q127 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q127))
       (@Cash.Proof.ajs ℝ _ q110 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q684 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q662 q671 (Cash.Proof.both _ _ _ _ _ _ _ q678 q682 q683) :);
       have q698 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q645 q684 (Cash.Proof.both _ _ _ _ _ _ _ q692 q696 q697) :); have q736 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q588 q698 q735 :);
       have q772 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q474 q736 q771 :); have q775 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q18 q772 q774 :); (Cash.Proof.hfalse q775 :)
     exact Classical.byContradiction q776)

  constructor
  · rw [Band.Inside,b.a_scale hw,b.b_scale hw]
    constructor <;> (first
                     | (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        have q4 := @Cash.Rules.abs_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (w - 1)
                        have q15 := fun (q1 : ¬c.a < w * b.a) => have q3 : (b.b : ℝ) ≤ (2 * a) := ((Fit.upper fb) :); have q5 : ((-(w - 1)) : ℝ) ≤ (|w - 1|) := ((And.left (And.right (And.right q4))) :);
                          have q6 : (0 : ℝ) < b.a := ((Band.pos b) :); have q7 : ((w * b.a) : ℝ) ≤ c.a := ((not_lt.mp q1) :); have q8 : (b.a : ℝ) < b.b := ((Band.lt b) :); have q9 : ((-(w - 1)) : ℝ) ≤ (|w - 1|) := ((And.left (And.right
                          (And.right q4))) :); have q10 : (b.a : ℝ) < b.b := ((Band.lt b) :); have q11 : (0 : ℝ) < b.a := ((Band.pos b) :); have q12 : ((w - 1) : ℝ) ≤ (|w - 1|) := ((And.left (And.right q4)) :);
                          have q13 : (b.a : ℝ) < b.b := ((Band.lt b) :); (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr q3) (le_of_lt (sub_pos.mpr hε))) + 4 * (mul_nonneg (sub_nonneg.mpr q5) (le_of_lt
                                                                                            (sub_pos.mpr q6))) + 4 * q7 + 2 * (mul_pos (sub_pos.mpr hε) (sub_pos.mpr ha)) + 4 * (mul_nonneg (sub_nonneg.mpr e) (le_of_lt
                                                                                            (sub_pos.mpr q8))) + 2 * (mul_nonneg (sub_nonneg.mpr q9) (le_of_lt (sub_pos.mpr q10))) + 4 * (mul_nonneg (sub_nonneg.mpr e) (le_of_lt
                                                                                            (sub_pos.mpr q11))) + 2 * (mul_nonneg (sub_nonneg.mpr q12) (le_of_lt (sub_pos.mpr q13))) + 4 * lo : (0 : ℝ) < 0) :)
                        exact Classical.byContradiction q15)
                     | (set_option backward.isDefEq.respectTransparency false in
                        have q3 := @Cash.Rules.abs_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (w - 1)
                        have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        have q13 := fun (q1 : ¬w * b.b < c.b) => have q2 : (c.b : ℝ) ≤ (w * b.b) := ((not_lt.mp q1) :); have q4 : ((w - 1) : ℝ) ≤ (|w - 1|) := ((And.left (And.right q3)) :); have q5 : (0 : ℝ) < b.a := ((Band.pos b) :);
                          have q6 : (b.a : ℝ) < b.b := ((Band.lt b) :); have q7 : ((w - 1) : ℝ) ≤ (|w - 1|) := ((And.left (And.right q3)) :); have q9 : (b.b : ℝ) ≤ (2 * a) := ((Fit.upper fb) :);
                          have q10 : ((-(w - 1)) : ℝ) ≤ (|w - 1|) := ((And.left (And.right (And.right q3))) :); have q11 : (b.b : ℝ) ≤ (2 * a) := ((Fit.upper fb) :);
                          (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (sub_pos.mpr ha)) (sub_nonneg.mpr e)) + (1 / 2) * q2 + (1 / 2) * hi + (1 / 2) * (mul_nonneg (sub_nonneg.mpr q4) (le_of_lt (add_pos (sub_pos.mpr q5)
                                             (sub_pos.mpr q6)))) + (1 / 4) * (mul_nonneg (sub_nonneg.mpr q7) (sub_nonneg.mpr q9)) + (1 / 4) * (mul_nonneg (sub_nonneg.mpr q10) (sub_nonneg.mpr q11)) + (1 / 4) * (mul_pos (sub_pos.mpr hε)
                                             (sub_pos.mpr ha)) : (0 : ℝ) < 0) :)
                        exact Classical.byContradiction q13))
  · have : a*c.mu ≤ 2 := by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                             have q4 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                             have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
                             let q6 := Cash.Proof.pre a 1 Cash.Proof.eps
                             have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                             have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q5 q7
                             have q9 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                             have q10 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 a 2) q8) q9
                             let q11 := Cash.Proof.pre c.a 1 Cash.Proof.eps
                             have q12 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 1⟩ q6)
                             have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 c.a) q10 q12
                             have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (Fit.lower fc)
                             have q17 := fun (q15 : 0 < c.a⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 c.a)
                               (@Cash.Proof.normAtom ℝ q3 c.a) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q15
                             have q19 := @Cash.Proof.cLeaf ℝ q3 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 c.a) q19
                             let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                             have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q20 (@Cash.Proof.azl ℝ q3 q21)
                             have q24 := fun (q18 : c.a ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 q18
                             have q25 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 c.a))
                             have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                             have q28 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                             have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q27 q28
                             have q30 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 ha
                             have q31 := Cash.Proof.hmul _ _ _ _ _ q30 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q7
                             have q32 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                             have q33 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
                             have q34 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q14 q31 (Cash.Proof.left1 _ _ _ _ _ q32 q33)
                             have q35 := @Cash.Proof.cLeaf ℝ q3 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q37 := fun (q26 : Cash.Proof.Holds Cash.Proof.Kind.ge q21) => have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 q34 q35 :); (Cash.Proof.hfalse q36 :)
                             have q38 := Or.resolve_right (Or.imp q17 q24 (And.left q25)) q37
                             have q39 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre c.a⁻¹ 1 Cash.Proof.eps)
                             have q40 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (Cash.Proof.preL a _ _ _ 1 q39) rfl
                             have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL c.a _ _ _ 1 q39) rfl
                             have q42 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c.a 1 (Cash.Proof.pre c.a⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre a 1 (Cash.Proof.pre c.a⁻¹ 1 Cash.Proof.eps)))
                             have q43 := Cash.Proof.hmul _ _ _ _ _ q14 q38 (Cash.Proof.mulL _ _ _ _ _ _ q41 q40 q42)
                             have q46 := fun (q44 : c.a = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q22 q44
                             have q48 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 c.a) (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 c.a) (@Cash.Proof.normAtom ℝ q3 c.a) (@Cash.Proof.normAtom ℝ _ _)) q41
                             have q49 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre c.a 1 (Cash.Proof.pre c.a⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q48 q49) (@Cash.Proof.aj ℝ _ _ _)
                             have q52 := fun (q47 : c.a * c.a⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q50 q47
                             have q55 := fun (q53 : Cash.Proof.Holds Cash.Proof.Kind.eq q21) => have q54 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q53 q34 q35 :); (Cash.Proof.hfalse q54 :)
                             have q56 := Or.resolve_left (Or.imp q46 q52 (And.right (And.right q25))) q55
                             have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q39) rfl
                             have q58 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre c.b⁻¹ 1 Cash.Proof.eps)
                             have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL a _ _ _ 1 q58) rfl
                             have q60 := Cash.Proof.mulR _ _ _ _ _ _ q57 q59 (@Cash.Proof.ajs ℝ _ _ _)
                             have q61 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                               (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _)) q60
                             have q62 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                             have q63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q62
                             have q64 := Cash.Proof.normSub _ _ _ _ _ q61 q63 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                             have q66 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre a 1 (Cash.Proof.pre c.a⁻¹ 1 Cash.Proof.eps))
                             have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q66 rfl
                             have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                             have q69 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre a 1 (Cash.Proof.pre c.b⁻¹ 1 Cash.Proof.eps))
                             have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q69 rfl
                             have q71 := Cash.Proof.mulL _ _ _ _ _ _ q68 q70 (@Cash.Proof.aj ℝ _ _ _)
                             have q72 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre a 1 (Cash.Proof.pre c.b⁻¹ 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨1, 0, 1⟩
                               (Cash.Proof.pre a 1 (Cash.Proof.pre c.a⁻¹ 1 Cash.Proof.eps)))
                             have q77 := fun (q75 : 0 < c.b⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)
                               (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q75
                             let q79 := Cash.Proof.pre c.b 1 Cash.Proof.eps
                             have q80 := @Cash.Proof.cLeaf ℝ q3 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q81 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 c.b) q80
                             have q82 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q79)
                             have q83 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q81 q82
                             have q85 := fun (q78 : c.b ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q83 q78
                             have q86 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 c.b))
                             have q88 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q79)
                             have q89 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 c.b) q27 q88
                             have q90 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q89 (Band.pos' c)
                             have q91 := @Cash.Proof.cLeaf ℝ q3 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q93 := fun (q87 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q79)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q87 q90 q91)
                             have q94 := Or.resolve_right (Or.imp q77 q85 (And.left q86)) q93
                             have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q58) rfl
                             have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q69 rfl
                             have q97 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q30 q94 q95) (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q96
                             have q100 := fun (q1 : ¬a * Band.mu c ≤ 2) => have q65 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q64 (Cash.Proof.negLE _ _ _ q1) :); have q73 := (Cash.Proof.hmul _ _ _ _ _ q65 (@Cash.Proof.hpos ℝ q3
                               (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q71 q67 q72) :); have q74 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q56 q73 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                               (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q98 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q74 q97
                               (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                               have q99 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q43 q98 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q49 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :);
                               (Cash.Proof.hfalse q99 :)
                             exact Classical.byContradiction q100)
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Cash.Rules.abs_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (w - 1)
     have q9 := fun (q1 : ¬w * (a * Band.mu c) ≤ a * Band.mu c + ε) => have q3 : ((w - 1) : ℝ) ≤ (|w - 1|) := ((And.left (And.right q2)) :); have q4 : ((-(w - 1)) : ℝ) ≤ (|w - 1|) := ((And.left (And.right (And.right q2))) :);
       have q5 : (0 : ℝ) < (Band.mu c) := ((Band.mu_pos c) :); have q6 : ((w - 1) : ℝ) ≤ (|w - 1|) := ((And.left (And.right q2)) :); have q7 : ((a * Band.mu c + ε) : ℝ) < (w * (a * Band.mu c)) := ((not_le.mp q1) :);
       (lt_irrefl _ (by linear_combination q3 + (1 / 2) * (mul_nonneg (sub_nonneg.mpr this) (sub_nonneg.mpr q4)) + (1 / 2) * (mul_nonneg (le_of_lt (mul_pos (sub_pos.mpr ha) (sub_pos.mpr q5)))
                          (sub_nonneg.mpr q6)) + q7 + (1 / 2) * hε + 2 * e : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q9)

variable {u} {x msg : Fin L → α → 𝓞 K} {y : α → 𝓞 K}

lemma Seeded.routed (h : u.Seeded ϖ m ε x msg y)
    (hs : Scale m L a) (fb : Fit a b) (fc : Fit a c)
    (hε : 0 < ε) (h1 : ε ≤ 1) (lo : c.a + ε*a ≤ b.a) (hi : b.b + ε*a ≤ c.b) :
    u.Routed true m L a b c ε msg (fun _ => c) x y :=
  ⟨hs,hε.le,fun T o hm sensor =>
    Crown.Prefix.track h T o (by
      intro i s near
      refine (Routed.routing (slot := 1) (hs.pos.trans_le hs.lower) o.pos s.pos
        (by simpa using near) ?_).elim (sensor i s)
      intro w hw small
      exact (seed_slack hs.freq fb fc hε h1 lo hi hw (by simpa using small)).imp_right
        (fun g _ => g)) hm⟩

/-- Collapse both sources if output vanishes in the test and the two
sources are tied (also in the local noise sense). -/
lemma Seeded.collapse {u : Radio K S two α} {r : ℕ} (d : u.Decoder ϖ r)
    (h : u.Seeded ϖ m ε x msg y)
    (tie : ∀ i, u.Frozen d.hue (x i - msg i)) (gone : u.Frozen d.hue y)
    (i : Fin L) :
    u.Frozen d.hue (msg i) ∧ u.Frozen d.hue (x i) := by
  have e : d.hue.Like (u.hear y) 0 := by
    rw [Stage.Hue.Like,sub_zero]
    exact (u.frozen_oa _ _).mp gone
  have key : u.Frozen d.hue (msg i) := by
    rw [d.frozen_quiet]
    refine d.quiet_of_level _ fun n => Crown.Prefix.decode h d.decoding
      (fun j => by simp only [one_smul]; exact (u.like ..).mpr (tie j))
      (fun _ => d.level_zero _) e (Stage.Port.On.zero) i
  refine ⟨key,fun a b blind => ?_⟩
  simpa [key blind] using tie i blind

end Radio

end OAI.NumberTheory.RankCircuits.Sharp
