-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Flying
public import OAI.NumberTheory.RankCircuits.Analytic.Calibration

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

open Analytic Filter

theorem debit (K : Type) [Field K] [NumberField K] {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ w in atTop, 4 * HR.rad K / exp w ≤ ε := by
  filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop (4*HR.rad K/ε))]
    with w h using (by (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 qi2
                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                        let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                        let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log ε) 1 Cash.Proof.eps)
                        let q6 := Cash.Proof.pre (rexp w)⁻¹ 1 Cash.Proof.eps
                        let q7 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q6))) 1 Cash.Proof.eps
                        have q8 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 ε) (@Cash.Proof.normAtom ℝ q4 (log ε))
                        have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        have q10 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                        have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ε) q9 q10
                        have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 p
                        have q13 := @Cash.Rules.div_rule ℝ q4 (4 * HR.rad K) (rexp w)
                        let q14 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                        have q15 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q14) rfl
                        have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 4) (@Cash.Proof.normAtom ℝ q4 (HR.rad K)) q15
                        have q17 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
                        have q18 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q17 rfl
                        have q19 := Cash.Proof.normMul _ _ _ _ _ q16 (@Cash.Proof.normAtom ℝ q4 ((rexp w)⁻¹)) q18
                        have q20 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 ε) q20
                        have q22 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans q13 q19) q21 (@Cash.Proof.aj ℝ _ _ _)
                        have q24 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre ε 1 Cash.Proof.eps)
                        have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) q24 rfl
                        have q26 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (HR.rad K) 1 q6)
                        have q27 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) q26 (@Eq.refl Bool true)
                        let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q6)
                        have q29 := @Cash.Proof.aj ℝ q4 q28 (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                        have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) q24 rfl
                        have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q26 rfl
                        have q33 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q6)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                        have q35 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q6))
                        have q36 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q37 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q6))
                        have q38 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log ε) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                        have q40 := Cash.Proof.left0 _ _ _ _ _ q38 (@Cash.Proof.azl ℝ q4 q39)
                        have q41 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q32 (@Cash.L.topD ℝ q4 q28)
                        have q42 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log ε) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q43 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q44 := Cash.Proof.both _ _ _ _ _ _ _ q42 q43 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        let q49 := Cash.Proof.pre ε⁻¹ 1 Cash.Proof.eps
                        let q50 := Cash.Proof.pre (HR.rad K) 1 q49
                        let q51 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q50)) 1 Cash.Proof.eps
                        let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
                        let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q14)) 1 Cash.Proof.eps)
                        let q54 := Cash.Proof.node q52 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log ε⁻¹) 1 Cash.Proof.eps)) q53)
                        have q55 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨4, 0, 0⟩ q14)
                        have q56 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q49)
                        have q57 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q56 rfl
                        have q58 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ε) (@Cash.Proof.normAtom ℝ q4 ε) (@Cash.Proof.normAtom ℝ q4 (ε⁻¹))
                        have q59 := Cash.L.linkGiven _ _ _ q58 (@Cash.Proof.normAtom ℝ q4 (log ε⁻¹))
                        have q60 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨4, 0, 0⟩ q50)
                        have q61 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q14)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log ε⁻¹) 1 Cash.Proof.eps))
                        have q62 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log ε⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q63 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q14)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q64 := Cash.Proof.both _ _ _ _ _ _ _ q62 q63 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        have q65 := Cash.Proof.left1 _ _ _ _ _ q64 (@Cash.Proof.azr ℝ q4 q52)
                        have q66 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q55 q59 q60 q57 q61 q65
                        have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q50) rfl
                        let q69 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
                        have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                        let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                        have q73 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q74 := Cash.Proof.left0 _ _ _ _ _ q73 (@Cash.Proof.azl ℝ q4 q72)
                        have q75 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                        have q76 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q77 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q78 := Cash.Proof.both _ _ _ _ _ _ _ q76 q77 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        have q79 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q80 := Cash.Proof.both _ _ _ _ _ _ _ q73 q79 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        have q81 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q72 _ _ (@Cash.Proof.normAtom ℝ q4 (HR.rad K)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q76)
                          (@Cash.Proof.ajs ℝ _ q72 _)) (@HR.one_le_rad _ _ qi2)
                        have q82 := Cash.L.negD _ _ 6 q78 (Cash.L.negD _ _ 5 q80 (Cash.L.packD _ _ q81))
                        have q84 := fun (q71 : Cash.L.D q72 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q72) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q74
                          (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q71 q75 q82 (@Cash.L.topD ℝ _ _) rfl
                        have q86 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 ε))
                        have q88 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        have q89 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q49)
                        have q90 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (ε⁻¹)) q88 q89
                        have q95 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                        have q96 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q21 q95
                        have q99 := fun (q94 : ε ≤ 0) => have q97 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q96 q94 :); have q98 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q97) (Cash.L.negD _ _ 1 q20 (Cash.L.packD _ _ q12)) :);
                          (Cash.L.botD _ q98 :)
                        have q100 := fun (q85 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) 6) => have q93 := (fun (q87 : 0 < ε⁻¹) => have q91 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q90 q87 :); have q92 := (Cash.L.intersect _ 1 _
                          (Cash.L.packD _ _ q91) q85 :); (Cash.L.botD _ q92 :) :); (Or.elim (And.left q86) q93 q99 :)
                        have q102 := fun (q68 : Cash.L.D q69 6) => Cash.L.Product.conflict _ _ _ q70 _ _ _ (Cash.L.refute _ _ q84) (Cash.L.refute _ _ q100) q68 rfl
                        have q103 := @Cash.L.weaken ℝ _ q69 1 3 rfl (Cash.L.refute _ _ q102)
                        have q104 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q67 q103
                        have q105 := fun (q48 : Cash.L.D q54 3) => Cash.L.orClash _ _ _ _ q66 q104 q48
                        have q106 := @Cash.L.unpackD ℝ q4 q54 Cash.Proof.Kind.eq (Cash.L.refute _ _ q105)
                        have q107 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log ε)) q42
                        have q108 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log ε⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q109 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log ε⁻¹)) q108
                        have q110 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log ε) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log ε⁻¹) 1 Cash.Proof.eps))
                        have q111 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q107 q109 q110) (And.right (And.right (Cash.L.Rules.inv ε)))
                        have q112 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ q5 _ _ _ _ q38 q62 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (Cash.L.packD _ _ q111)
                        have q113 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log ε⁻¹) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq q112
                        have q114 := And.right (And.right (Cash.L.Rules.inv (rexp w)))
                        let q115 := Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps
                        have q116 := @Cash.Proof.cLeaf ℝ q4 q115 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q117 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp w))) q116
                        have q118 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q119 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp w)⁻¹)) q118
                        have q120 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q115) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps))
                        have q121 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q117 q119 q120) q114
                        have q122 := @Cash.Proof.cLeaf ℝ q4 q115 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q123 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q124 := Cash.Proof.both _ _ _ _ _ _ _ q122 q123 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        have q125 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q115) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q124
                          (Cash.L.packD _ _ q121))
                        have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q115) rfl
                        have q127 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps)
                        have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q127 rfl
                        have q129 := Cash.Proof.heqMul _ _ _ q125 (Cash.Proof.mulL _ _ _ _ _ _ q126 q128 q120)
                        have q130 := Cash.Proof.hadd _ _ _ _ _ q113 q129 (@Cash.Proof.both ℝ _ q5 _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ q5 _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                        have q131 := @Cash.Proof.aj ℝ q4 q52 (Cash.Proof.node q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q115))
                        have q132 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps))
                        have q133 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps)) q53
                        have q134 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q62 q132) q133
                        have q135 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q52 (Cash.Proof.node q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q115))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps)) q53)
                        have q136 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q106 q130 (Cash.Proof.both _ _ _ _ _ _ _ q131 q134 q135)
                        let q138 := Cash.Proof.node q39 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps)) q53)
                        have q139 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q55 (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q4 ((rexp w)⁻¹)))
                          (@Cash.Proof.normAtom ℝ q4 (log (rexp w)⁻¹))) q35 q18 (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.left1 ℝ _ q39 _ _ _ q39 (@Cash.Proof.both ℝ _ _ q53 _ _ _ _ _ q123 q63 (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
                          (@Cash.Proof.azr ℝ _ q39))
                        have q142 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 (rexp w)))
                        let q148 := Cash.Proof.pre (rexp w) 1 Cash.Proof.eps
                        have q149 := @Cash.Proof.cLeaf ℝ q4 q148 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q150 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) q149
                        have q151 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q148)
                        have q152 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q150 q151
                        have q154 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q148)
                        have q155 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) q9 q154
                        have q156 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q155 (And.left (Cash.L.Rules.exp w))
                        have q158 := fun (q147 : rexp w ≤ 0) => have q153 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q152 q147 :); have q157 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q153) (Cash.L.negD _ _ 1 q149
                          (Cash.L.packD _ _ q156)) :); (Cash.L.botD _ q157 :)
                        have q159 := fun (q141 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) 6) => have q146 := (fun (q143 : 0 < (rexp w)⁻¹) => have q144 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _
                          (@Cash.Proof.normAtom ℝ q4 ((rexp w)⁻¹)) q88 (@Cash.Proof.azr ℝ _ _)) q143 :); have q145 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q144) q141 :); (Cash.L.botD _ q145 :) :); (Or.elim (And.left q142) q146 q158 :)
                        have q160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                        have q162 := fun (q140 : Cash.L.D q28 6) => Cash.L.Product.conflict _ _ _ q160 _ _ _ (Cash.L.refute _ _ q84) (Cash.L.refute _ _ q159) q140 (@Eq.refl Bool true)
                        have q163 := @Cash.L.weaken ℝ _ q28 1 3 rfl (Cash.L.refute _ _ q162)
                        have q164 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q32 q163
                        have q165 := fun (q137 : Cash.L.D q138 3) => Cash.L.orClash _ _ _ _ q139 q164 q137
                        have q166 := @Cash.L.unpackD ℝ q4 q138 Cash.Proof.Kind.eq (Cash.L.refute _ _ q165)
                        have q167 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                        have q168 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q127 rfl
                        have q169 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q14)) 1 Cash.Proof.eps)
                        have q170 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q169 (@Eq.refl Bool true)
                        have q171 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                          ⟨4, 0, 0⟩ q14)) 1 Cash.Proof.eps))
                        have q172 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                          (Cash.Proof.leaf ⟨4, 0, 0⟩ q14)) 1 Cash.Proof.eps)))
                        have q173 := Cash.Proof.mulL _ _ _ _ _ _ q167 (Cash.Proof.mulL _ _ _ _ _ _ q168 q170 q171) q172
                        have q175 := @Cash.L.topD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q148)
                        have q176 := @Cash.Proof.cLeaf ℝ q4 q50 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                        have q177 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ _ ε) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ q16 (@Cash.Proof.normAtom ℝ q4 (ε⁻¹)) q57)) q176
                        have q178 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q148) (Cash.Proof.leaf ⟨0, 4, 0⟩ q50)
                        have q179 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) q177 q178
                        have q180 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q179 h
                        have q181 := @Cash.Proof.cLeaf ℝ q4 q50 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                        have q182 := Cash.Proof.both _ _ _ _ _ _ _ q149 q181 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        have q183 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) (@Cash.Proof.normAtom ℝ q4 (log (rexp w)))
                        have q184 := @Cash.Proof.cLeaf ℝ q4 q148 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q185 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨4, 0, 0⟩ q50)
                        have q186 := Cash.Proof.left1 _ _ _ _ _ q122 (@Cash.Proof.azr ℝ q4 q52)
                        have q187 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q67 (Cash.L.refute _ _ q102)
                        have q189 := fun (q174 : Cash.L.D (Cash.Proof.node q52 (Cash.Proof.leaf ⟨0, 1, 0⟩ q115)) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q60 q183 (Cash.Proof.left0 _ _ _ _ _ q184 q185) q186 _ _ 6 _ q187 q175
                          (Cash.L.negD _ _ 5 q182 (Cash.L.packD _ _ q180)) q174 (@Eq.refl Bool true)
                        have q190 := @Cash.Proof.cLeaf ℝ q4 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q191 := Cash.Proof.both _ _ _ _ _ _ _ q190 q122 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        have q192 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q51) (Cash.Proof.leaf ⟨1, 0, 0⟩ q115)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q191 (Cash.L.refute _ _ q189))
                        have q193 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q166 q173) q192 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                          (@Cash.Proof.aj ℝ _ _ _))
                        have q194 := Cash.Proof.left1 _ _ _ _ _ q122 (@Cash.Proof.azr ℝ q4 q5)
                        have q195 := @Cash.Proof.aj ℝ q4 q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                        have q196 := @Cash.Proof.azl ℝ q4 (Cash.Proof.node q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7))
                        have q197 := Cash.Proof.both _ _ _ _ _ _ _ q190 (Cash.Proof.right0 _ _ _ _ _ q194 q195) q196
                        have q198 := Cash.Proof.both _ _ _ _ _ _ _ q197 (@Cash.Proof.both ℝ _ _ q53 _ _ _ _ _ q123 q63 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)
                        have q199 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q136 q193 q198
                        have q201 := fun (q1 : ¬4 * HR.rad K / rexp w ≤ ε) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q22 (Cash.Proof.negLE _ _ _ q1) :); have q30 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4
                          (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q27 q25 q29) (Cash.L.packD _ _ q23) :); have q34 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q32 q31 q33) q30 :);
                          have q46 := (fun (q3 : Cash.L.D (Cash.Proof.node q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q35 q8 (Cash.Proof.left1 _ _ _ _ _ q36 q37) q40 _ 1 _ 6 q41 (Cash.L.packD _ _ q12) q34
                          (Cash.L.negD _ _ _ q44 q3) (@Eq.refl Bool true) :); have q47 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log ε) 1 Cash.Proof.eps)) q39) Cash.Proof.Kind.gt
                          (Cash.L.negD _ _ _ q44 (Cash.L.refute _ _ q46)) :); have q200 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q47 q199 (@Cash.Proof.both ℝ _ _ q39 q5 _ _ _ _ q38 (@Cash.Proof.cLeaf ℝ _ q7 _ _ (@Eq.refl Bool true))
                          (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q200 :)
                        exact Classical.byContradiction q201))

theorem broad (K : Type) [Field K] [NumberField K] :
    ∀ᶠ w in atTop, 4 * HR.rad K ≤ exp w :=
  tendsto_exp_atTop.eventually (eventually_ge_atTop _)

theorem eventually_small (T : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ w in atTop, T * exp (-w) ≤ ε := by
  filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop (T/ε))]
    with w h using (by (set_option backward.isDefEq.respectTransparency false in
                        let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                        let q4 := Cash.Proof.pre ε⁻¹ 1 Cash.Proof.eps
                        let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre T 1 q4)
                        let q6 := Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps
                        let q7 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                        have q8 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q9 := Cash.Proof.left1 _ _ _ _ _ q8 (@Cash.Proof.azr ℝ q3 q5)
                        have q11 := Cash.Proof.preL T _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q4)
                        have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                        let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre T 1 Cash.Proof.eps)
                        have q15 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (rexp (-w)) 1 Cash.Proof.eps)
                        have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL T _ _ _ 1 q15) rfl
                        have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                          (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-w)))
                        let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre T 1 (Cash.Proof.pre (rexp (-w)) 1 Cash.Proof.eps))
                        have q20 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) (@Cash.Proof.normAtom ℝ q3 (log ε))
                        have q21 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q22 := Cash.Proof.left1 _ _ _ _ _ q21 (@Cash.Proof.azr ℝ q3 q19)
                        have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                        have q24 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                        have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q23 q24
                        have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 p
                        have q27 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q27
                        have q29 := @Cash.Proof.aj ℝ q3 q19 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                        have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normMul ℝ _ T _ q14 _ q19 (@Cash.Proof.normAtom ℝ _ T) (@Cash.Proof.normAtom ℝ _ _) q16) q28 q29
                        have q32 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log ε) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q33 := Cash.Proof.pre (Cash.L.Lg q19) 1 Cash.Proof.eps
                        have q34 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q33)
                        have q35 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log ε) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q36 := @Cash.Proof.cLeaf ℝ q3 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                        let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log ε) 1 Cash.Proof.eps)
                        let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
                        have q40 := Cash.L.negD _ _ _ q37 (@Cash.L.topD ℝ q3 (Cash.Proof.node q38 q39))
                        have q46 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 ε))
                        have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                        have q49 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                        have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (ε⁻¹)) q48 q49
                        have q55 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                        have q56 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q28 q55
                        have q59 := fun (q54 : ε ≤ 0) => have q57 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q56 q54 :); have q58 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q57) (Cash.L.negD _ _ 1 q27 (Cash.L.packD _ _ q26)) :);
                          (Cash.L.botD _ q58 :)
                        have q60 := fun (q45 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) 6) => have q53 := (fun (q47 : 0 < ε⁻¹) => have q51 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q50 q47 :); have q52 := (Cash.L.intersect _ 1 _
                          (Cash.L.packD _ _ q51) q45 :); (Cash.L.botD _ q52 :) :); (Or.elim (And.left q46) q53 q59 :)
                        have q63 := @Cash.L.topD ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps))
                        have q64 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 T) (@Cash.Proof.normAtom ℝ q3 (ε⁻¹)) q12
                        have q65 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre T 1 q4) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q66 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 T ε) q64) q65
                        have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp w)) q66 (@Cash.Proof.ajs ℝ _ _ _)
                        have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q67 h
                        have q69 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre T 1 q4) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q70 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q71 := Cash.Proof.both _ _ _ _ _ _ _ q69 q70 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                        have q72 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp w)) (@Cash.Proof.normAtom ℝ q3 (log (rexp w)))
                        have q73 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q74 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                        have q75 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q76 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q77 := Cash.Proof.both _ _ _ _ _ _ _ q75 q76 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                        let q82 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp (-w))) 1 Cash.Proof.eps)
                        let q83 := Cash.Proof.pre (Cash.L.Lg q14) 1 Cash.Proof.eps
                        let q84 := Cash.Proof.node (Cash.Proof.node q82 (Cash.Proof.leaf ⟨1, 0, 0⟩ q83)) q39
                        have q85 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp (-w))) (@Cash.Proof.normAtom ℝ q3 (log (rexp (-w))))
                        have q86 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q83) q82
                        have q87 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (rexp (-w))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q88 := @Cash.Proof.cLeaf ℝ q3 q83 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q89 := Cash.Proof.both _ _ _ _ _ _ _ q87 q88 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                        have q90 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q14) q85 (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q19) q16 q86 (Cash.Proof.left0 _ _ _ _ _ q89 q34)
                        have q92 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (rexp (-w))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q93 := @Cash.Proof.cLeaf ℝ q3 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q94 := Cash.Proof.both _ _ _ _ _ _ _ q92 q93 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                        have q95 := Cash.Proof.both _ _ _ _ _ _ _ q94 q36 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                        have q99 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (log ε)) q35
                        have q100 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log ε⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q101 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (log ε⁻¹)) q100
                        have q102 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log ε) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log ε⁻¹) 1 Cash.Proof.eps))
                        have q103 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q99 q101 q102) (And.right (And.right (Cash.L.Rules.inv ε)))
                        have q104 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log ε⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q105 := Cash.Proof.both _ _ _ _ _ _ _ q104 q32 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                        have q106 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log ε⁻¹) 1 Cash.Proof.eps)) q38) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q105 (Cash.L.packD _ _ q103))
                        have q107 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ w _ _ _ _ (@Cash.Proof.normAtom ℝ _ w) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (log (rexp w))) q75)
                          (@Cash.Proof.ajs ℝ _ _ _)) (And.right (Cash.L.Rules.exp w))
                        have q108 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre w 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q109 := Cash.Proof.both _ _ _ _ _ _ _ q73 q108 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                        have q110 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))) Cash.Proof.Kind.eq
                          (Cash.L.negD _ _ 4 q109 (Cash.L.packD _ _ q107))
                        have q111 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps)
                        have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q111 rfl
                        have q113 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre w 1 Cash.Proof.eps)
                        have q114 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q113 rfl
                        have q115 := Cash.Proof.mulL _ _ _ _ _ _ q112 q114 (@Cash.Proof.aj ℝ _ _ _)
                        have q116 := Cash.Proof.hadd _ _ _ _ _ q106 (Cash.Proof.heqMul _ _ _ q110 q115) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                        let q119 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ q83)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log ε⁻¹) 1 Cash.Proof.eps))
                        have q120 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q14) (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ ε ε _ _ (@Cash.Proof.normAtom ℝ q3 ε)
                          (@Cash.Proof.normAtom ℝ q3 ε) (@Cash.Proof.normAtom ℝ q3 (ε⁻¹))) (@Cash.Proof.normAtom ℝ q3 (log ε⁻¹))) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5) q12 (@Cash.Proof.aj ℝ _ _ _)
                          (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q88 (@Cash.Proof.azr ℝ _ _)) q104 (@Cash.Proof.azr ℝ _ _))
                        have q124 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ w _ _ (@Cash.Proof.normAtom ℝ _ w) q108) (@Cash.Proof.normNeg ℝ _ _ q82 _
                          (@Cash.Proof.normAtom ℝ q3 (log (rexp (-w)))) q92) (@Cash.Proof.ajs ℝ _ _ _)) (And.right (Cash.L.Rules.exp (-w)))
                        have q125 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre w 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q126 := Cash.Proof.both _ _ _ _ _ _ _ q87 q125 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                        have q127 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q82 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q126 (Cash.L.packD _ _ q124))
                        have q128 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (log (rexp (-w))) 1 Cash.Proof.eps)
                        have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q128 rfl
                        have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q113 rfl
                        have q131 := Cash.Proof.mulL _ _ _ _ _ _ q129 q130 (@Cash.Proof.aj ℝ _ _ _)
                        have q138 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps))
                        have q139 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                        have q140 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                        have q141 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q92 q138) (Cash.Proof.right1 _ _ _ _ _ q93 q139) q140
                        have q142 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q38 _ _ _ _ _ q100 q35 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.both ℝ _ _ q39 _ _ _ _ _ q108 q36 (@Cash.Proof.azl ℝ q3 Cash.Proof.z))
                          (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                        have q143 := @Cash.Proof.azr ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q6))
                        have q146 := fun (q1 : ¬T * rexp (-w) ≤ ε) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 (Cash.Proof.negLE _ _ _ q1) :); have q42 := (fun (q18 : Cash.L.D q19 6) =>
                          Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q19) q20 q22 (Cash.Proof.left0 _ _ _ _ _ q32 q34) _ 1 1 7 q18 (Cash.L.packD _ _ q26) (Cash.L.packD _ _ q31) q40
                          (@Eq.refl Bool true) :); have q44 := (fun (q13 : Cash.L.D q14 6) => Cash.L.Product.conflict _ _ _ q16 _ 1 _ q13 (Cash.L.packD _ _ q17) (Cash.L.refute _ _ q42) rfl :); have q62 := (fun (q10 : Cash.L.D q5 6) =>
                          Cash.L.Product.conflict _ _ _ q12 _ _ _ (Cash.L.refute _ _ q44) (Cash.L.refute _ _ q60) q10 rfl :); have q79 := (fun (q2 : Cash.L.D q7 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                          (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5) q72 q9 (Cash.Proof.left0 _ _ _ _ _ q73 q74) _ _ 6 1 (Cash.L.refute _ _ q62) q63 (Cash.L.negD _ _ 5 q71 (Cash.L.packD _ _ q68)) (Cash.L.negD _ _ _ q77 q2)
                          (@Eq.refl Bool true) :); have q80 := (@Cash.L.unpackD ℝ q3 q7 Cash.Proof.Kind.ge (Cash.L.refute _ _ q79) :); have q91 := (@Cash.L.weaken ℝ _ q19 1 3 rfl (Cash.L.refute _ _ q42) :); have q97 := (fun
                          (q81 : Cash.L.D q84 3) => Cash.L.orClash _ _ _ _ q90 q91 (Cash.L.negD _ _ _ q95 q81) :); have q98 := (@Cash.L.unpackD ℝ q3 q84 Cash.Proof.Kind.eq (Cash.L.refute _ _ q97) :);
                          have q117 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q98 q116 (@Cash.Proof.both ℝ _ _ q39 _ _ _ _ _ (@Cash.Proof.left0 ℝ _ q82 _ _ _ _ (@Cash.Proof.ajs ℝ _ q82 _) (@Cash.Proof.aj ℝ _ _ _))
                          (@Cash.Proof.right1 ℝ _ _ _ q39 _ _ (@Cash.Proof.ajs ℝ _ q39 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q121 := (@Cash.L.weaken ℝ _ q5 1 3 rfl (Cash.L.refute _ _ q62) :); have q122 := (fun
                          (q118 : Cash.L.D q119 3) => Cash.L.orClash _ _ _ _ q120 q121 q118 :); have q123 := (@Cash.L.unpackD ℝ q3 q119 Cash.Proof.Kind.eq (Cash.L.refute _ _ q122) :); have q134 := (fun (q132 : Cash.L.D
                          (Cash.Proof.node q38 q39) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q19) q20 q22 (Cash.Proof.left0 _ _ _ _ _ q32 q34) _ 1 1 6 (@Cash.L.topD ℝ q3 q19)
                          (Cash.L.packD _ _ q26) (Cash.L.packD _ _ q31) (@Cash.L.negD ℝ _ _ _ 5 q37 q132) rfl :); have q135 := (@Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log ε) 1 Cash.Proof.eps))
                          (Cash.Proof.leaf ⟨1, 0, 0⟩ q33)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q37 (Cash.L.refute _ _ q134)) :); have q136 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q127 q131) q135
                          (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q137 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q123 q136
                          (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                          have q144 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q117 q137 (Cash.Proof.both _ _ _ _ _ _ _ q141 q142 q143) :); have q145 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q80 q144 q77 :);
                          (Cash.Proof.hfalse q145 :)
                        exact Classical.byContradiction q146))

namespace Wing
variable (P)

theorem floor [IsGalois ℚ K] [Destruction P]
    (ι : K →+* F) (m : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ w in atTop, ∀ t : Wing, t.m = m → ∀ x : Batch P K,
      t.Fly ι w x → -ε ≤ t.deficit w x := by
  obtain ⟨T,_,c⟩ := Destruction.caps (P := P) ι m
  filter_upwards [eventually_small T p] with w h t rfl x f
  have e := c.cube x _ t.high_ratio f.tagged w f.cube
  rw [high_ell] at e
  unfold deficit fuel Wing.e
  have d : 0 < dimℚ K := by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 qi2 _ _ _
                             have q2 := @NumberField.to_charZero _ _ qi2
                             let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                             have q4 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                               (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q3 (finrank ℚ K))
                             have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q6 := @Cash.Proof.normAtom ℝ q3 (Nat.cast (finrank ℚ K))
                             have q7 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q8 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps))
                             have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q6 q7) q8
                             have q12 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                             have q13 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q13
                             have q15 := Cash.Proof.normSub _ _ _ _ _ q6 q14 (@Cash.Proof.ajs ℝ _ _ _)
                             have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 (@deg_one _ _ qi2)
                             have q17 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q18 := Cash.Proof.both _ _ _ _ _ _ _ q17 q7 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                             have q19 := Cash.Proof.both _ _ _ _ _ _ _ q13 q5 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                             have q20 := Cash.L.negD _ _ 6 q19 (Cash.L.negD _ _ 5 q18 (Cash.L.packD _ _ q16))
                             have q22 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast (finrank ℚ K)))) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (Cash.Proof.negLT _ _ _ q1) :); have q11 := (Cash.L.intersect _ 5 6
                               (Cash.L.packD _ _ q4) (Cash.L.negD _ _ 5 q5 (Cash.L.packD _ _ q10)) :);
                               (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                  (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q11 q12 q20 (@Cash.L.topD ℝ _ _) rfl :)
                             exact Classical.byContradiction q22)
  field_simp
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 _ _ _
   have q2 := @NumberField.to_charZero _ _ qi4
   let q3 : ℝ := Nat.cast (finrank ℚ K)
   let q4 := rdLog K
   let q5 : ℝ := Nat.cast t.m
   let q6 := Band.ell t.b
   let q7 : ℝ := Nat.cast t.L
   let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q10 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q11 := Cash.Proof.pre q4 1 q10
   let q12 := Cash.Proof.pre (Batch.e x) 1 Cash.Proof.eps
   let q13 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨2, 0, 0⟩ q12)
   let q14 := Cash.Proof.pre q7⁻¹ 1 Cash.Proof.eps
   let q15 := Cash.Proof.pre q7 1 q14
   let q16 := Cash.Proof.pre (Batch.e x) 1 q15
   let q17 := Cash.Proof.pre q3 1 q15
   let q18 := Cash.Proof.pre q4 1 q17
   let q19 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q16) (Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
   let q20 := Cash.Proof.pre q5 1 (Cash.Proof.pre q6 1 q15)
   let q21 := Cash.Proof.pre q5 1 (Cash.Proof.pre q6 1 Cash.Proof.eps)
   let q22 := Cash.Proof.leaf ⟨2, 0, 0⟩ q21
   let q23 := Cash.Proof.node (Cash.Proof.node q13 q19) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q20) q22)
   let q24 := Cash.Proof.pre w 1 q10
   let q25 := Cash.Proof.leaf ⟨0, 2, 0⟩ q24
   let q26 := Cash.Proof.pre w 1 q17
   let q27 := Cash.Proof.node q25 (Cash.Proof.leaf ⟨2, 0, 0⟩ q26)
   let q28 := Cash.Proof.node q23 q27
   have q29 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q15)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q29) rfl
   have q31 := Cash.Proof.preL (Batch.e x) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q15)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q31 rfl
   have q33 := Cash.Proof.mulL _ _ _ _ _ _ q30 q32 (@Cash.Proof.ajs ℝ _ _ _)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q11) rfl
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q12) rfl
   have q36 := Cash.Proof.mulL _ _ _ _ _ _ q34 q35 (@Cash.Proof.aj ℝ _ _ _)
   have q37 := Cash.Proof.mulR _ _ _ _ _ _ q36 q33 (@Cash.Proof.aj ℝ q9 q13 q19)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q21) rfl
   have q39 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q15)
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preL q5 _ _ _ 1 q39) (@Eq.refl Bool true)
   have q41 := Cash.Proof.mulR _ _ _ _ _ _ q38 q40 (@Cash.Proof.ajs ℝ _ q22 _)
   have q42 := Cash.Proof.mulL _ _ _ _ _ _ q37 q41 (@Cash.Proof.aj ℝ _ _ _)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q24) rfl
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL w _ _ _ 1 q29) rfl
   have q45 := Cash.Proof.mulR _ _ _ _ _ _ q43 q44 (@Cash.Proof.aj ℝ _ q25 _)
   have q46 := Cash.Proof.mulL _ _ _ _ _ _ q42 q45 (@Cash.Proof.aj ℝ q9 q23 q27)
   have q48 := And.right (And.right (@Cash.Rules.inv_rule ℝ q9 q7))
   let q50 := Cash.Proof.pre q7 1 Cash.Proof.eps
   have q51 := @Cash.Proof.cLeaf ℝ q9 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q7) q51
   have q53 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q50)
   have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q9) q52 q53
   let q58 := Cash.Proof.pre q5 1 Cash.Proof.eps
   let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
   have q60 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q61 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q59 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q59 q60 (@Cash.Proof.azl ℝ q9 q59)
   have q62 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 0⟩) rfl)
   have q63 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q9) q63
   have q65 := @Cash.Proof.ajs ℝ q9 q59 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) q64 q65
   have q67 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q66 (And.left (mL t))
   have q68 := @Cash.Proof.cLeaf ℝ q9 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q69 := Cash.Proof.both _ _ _ _ _ _ _ q60 q68 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q70 := @Cash.Proof.cLeaf ℝ q9 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q71 := Cash.Proof.both _ _ _ _ _ _ _ q63 q70 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q72 := Cash.L.negD _ _ 6 q71 (Cash.L.negD _ _ 5 q69 (Cash.L.packD _ _ q67))
   let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q59) 1 Cash.Proof.eps)
   have q75 := fun (q57 : Cash.L.D q59 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q59) (@Cash.L.linkOne ℝ q9 Cash.L.Rules.realLaw) q61 (@Cash.Proof.azr ℝ q9 q73) _ 1 5 _ q57 q62 q72
     (@Cash.L.topD ℝ q9 q73) (@Eq.refl Bool true)
   have q76 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q7 q5 _ _ _ (@Cash.Proof.normAtom ℝ q9 q7) (@Cash.Proof.normNeg ℝ _ q5 q59 _ (@Cash.Proof.normAtom ℝ q9 q5) q68) (@Cash.Proof.aj ℝ _ _ _)) (And.left
     (And.right (mL t)))
   have q77 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ q59 _ _ _ q51 q70 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (Cash.L.packD _ _ q76)
   have q78 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q9 q7) (@Cash.Proof.normAtom ℝ q9 (log q7))
   have q79 := @Cash.Proof.cLeaf ℝ q9 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q80 := Cash.Proof.left0 _ _ _ _ _ q79 (@Cash.Proof.azl ℝ q9 q59)
   have q81 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (log q7) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q82 := Cash.Proof.left1 _ _ _ _ _ q81 (@Cash.Proof.azr ℝ q9 q73)
   have q83 := @Cash.L.topD ℝ q9 (Cash.Proof.node q73 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q7) 1 Cash.Proof.eps)))
   have q85 := fun (q56 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q50) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q59) q78 q80 q82 _ _ 6 _ (Cash.L.refute _ _ q75) q56 q77 q83 (@Eq.refl Bool true)
   have q86 := @Cash.L.weaken ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q50) 1 3 rfl (Cash.L.refute _ _ q85)
   have q88 := fun (q49 : q7 = 0) => have q55 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q54 q49 :); have q87 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q55) (Cash.L.negD _ _ _ q51 q86) :); (Cash.L.botD _ q87 :)
   have q90 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q14)
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q90 rfl
   have q92 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q7) (@Cash.Proof.normAtom ℝ q9 (q7⁻¹)) q91
   have q93 := @Cash.Proof.cLeaf ℝ q9 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q94 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q9) (Cash.Proof.normNeg _ _ _ q92 q93) (@Cash.Proof.aj ℝ _ _ _)
   have q98 := fun (q47 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)) 3) => have q97 := (fun (q89 : q7 * q7⁻¹ = 1) =>
     have q95 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q94 q89 :); have q96 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ _ q95) q47 :); (Cash.L.botD _ q96 :) :); (Or.elim (And.right (And.right q48)) q88 q97 :)
   have q100 := fun (q8 : Cash.L.D q28 3) => Cash.L.Product.conflict _ _ _ q46 _ _ _ (@Cash.L.topD ℝ _ _) (Cash.L.refute _ _ q98) q8 rfl
   have q101 := @Cash.L.unpackD ℝ q9 q28 Cash.Proof.Kind.eq (Cash.L.refute _ _ q100)
   let q102 := Cash.Proof.pre q3 1 (Cash.Proof.pre ε 1 Cash.Proof.eps)
   have q103 := @Cash.Proof.cLeaf ℝ q9 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q104 := Cash.Proof.pre q5 1 (Cash.Proof.pre q6 1 q14)
   have q105 := @Cash.Proof.cLeaf ℝ q9 q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q106 := Cash.Proof.pre q3 1 q14
   let q107 := Cash.Proof.pre q4 1 q106
   have q108 := @Cash.Proof.cLeaf ℝ q9 q107 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   let q109 := Cash.Proof.pre (Batch.e x) 1 q14
   have q110 := @Cash.Proof.cLeaf ℝ q9 q109 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q111 := Cash.Proof.both _ _ _ _ _ _ _ q108 q110 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q112 := Cash.Proof.both _ _ _ _ _ _ _ q105 q111 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q113 := Cash.Proof.both _ _ _ _ _ _ _ q103 q112 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   let q114 := Cash.Proof.pre w 1 q106
   have q115 := @Cash.Proof.cLeaf ℝ q9 q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q116 := Cash.Proof.both _ _ _ _ _ _ _ q115 q113 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q114) rfl
   have q118 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q102) rfl
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q104) rfl
   have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q107) rfl
   have q121 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q109) rfl
   have q122 := Cash.Proof.mulL _ _ _ _ _ _ q120 q121 (@Cash.Proof.aj ℝ _ _ _)
   let q123 := Cash.Proof.leaf ⟨0, 1, 0⟩ q104
   let q124 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q107) (Cash.Proof.leaf ⟨0, 1, 0⟩ q109)
   have q125 := Cash.Proof.mulL _ _ _ _ _ _ q119 q122 (@Cash.Proof.aj ℝ q9 q123 q124)
   have q126 := Cash.Proof.mulL _ _ _ _ _ _ q118 q125 (@Cash.Proof.aj ℝ _ _ _)
   have q127 := Cash.Proof.mulL _ _ _ _ _ _ q117 q126 (@Cash.Proof.aj ℝ _ _ _)
   have q128 := @Cash.Proof.cLeaf ℝ q9 q114 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q129 := @Cash.Proof.cLeaf ℝ q9 q102 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q130 := @Cash.Proof.cLeaf ℝ q9 q104 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q131 := @Cash.Proof.cLeaf ℝ q9 q107 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q132 := @Cash.Proof.cLeaf ℝ q9 q109 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q133 := Cash.Proof.both _ _ _ _ _ _ _ q131 q132 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q134 := Cash.Proof.both _ _ _ _ _ _ _ q130 q133 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q135 := Cash.Proof.both _ _ _ _ _ _ _ q129 q134 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q136 := Cash.Proof.both _ _ _ _ _ _ _ q128 q135 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q137 := @Cash.Proof.epsR ℝ q9 (Cash.Proof.pre ε 1 Cash.Proof.eps)
   have q138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q137 rfl
   have q139 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 ε) (@Cash.Proof.normNat ℝ q9 2) q138
   have q140 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q137) rfl
   have q141 := Cash.Proof.normMul _ _ _ _ _ q139 (@Cash.Proof.normAtom ℝ q9 q3) q140
   have q142 := @Cash.Proof.cLeaf ℝ q9 q102 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q143 := @Cash.Proof.epsR ℝ q9 (Cash.Proof.pre w 1 Cash.Proof.eps)
   have q144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q143 rfl
   have q145 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 w) (@Cash.Proof.normNat ℝ q9 2) q144
   let q146 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q147 := @Cash.Proof.cLeaf ℝ q9 q146 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q148 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q4) q147
   have q149 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q146)
   have q150 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q10)
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q150 rfl
   have q152 := Cash.Proof.preL w _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q10)
   have q153 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q152 rfl
   have q154 := Cash.Proof.mulL _ _ _ _ _ _ q151 q153 (@Cash.Proof.aj ℝ _ _ _)
   have q155 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q145 q148 q149) (@Cash.Proof.normAtom ℝ q9 q3) q154
   have q156 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre q6 1 Cash.Proof.eps)
   have q157 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL q5 _ _ _ 1 q156) rfl
   have q158 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q58) rfl
   have q159 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q9 2) (@Cash.Proof.normAtom ℝ q9 q5) q158
   have q160 := Cash.Proof.normMul _ _ _ _ _ q159 (@Cash.Proof.normAtom ℝ q9 q6) q157
   have q161 := @Cash.Proof.cLeaf ℝ q9 q21 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q162 := Cash.Proof.normSub _ _ _ _ _ q155 (Cash.Proof.normNeg _ _ _ q160 q161) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q163 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q12) rfl
   have q164 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q9 2) (@Cash.Proof.normAtom ℝ q9 (Batch.e x)) q163
   have q165 := @Cash.Proof.cLeaf ℝ q9 q12 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q166 := Cash.Proof.normSub _ _ _ _ _ q162 (Cash.Proof.normNeg _ _ _ q164 q165) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q167 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q14)
   have q168 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q167) rfl
   have q169 := Cash.Proof.preL (Batch.e x) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q14)
   have q170 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q169 rfl
   have q171 := Cash.Proof.mulL _ _ _ _ _ _ q168 q170 (@Cash.Proof.aj ℝ _ _ _)
   have q172 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q14)
   have q173 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preL q5 _ _ _ 1 q172) (@Eq.refl Bool true)
   have q174 := Cash.Proof.mulL _ _ _ _ _ _ q171 q173 (@Cash.Proof.ajs ℝ _ _ _)
   have q175 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL w _ _ _ 1 q167) rfl
   have q176 := Cash.Proof.mulL _ _ _ _ _ _ q174 q175 (@Cash.Proof.ajs ℝ _ _ _)
   have q177 := Cash.Proof.normMul _ _ _ _ _ q166 (@Cash.Proof.normAtom ℝ q9 (q7⁻¹)) q176
   have q178 := @Cash.Proof.cLeaf ℝ q9 q114 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q179 := @Cash.Proof.cLeaf ℝ q9 q104 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q180 := @Cash.Proof.cLeaf ℝ q9 q107 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q181 := @Cash.Proof.cLeaf ℝ q9 q109 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q182 := Cash.Proof.both _ _ _ _ _ _ _ q180 q181 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q183 := Cash.Proof.both _ _ _ _ _ _ _ q179 q182 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q184 := Cash.Proof.both _ _ _ _ _ _ _ q178 q183 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q185 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ q7) q177) q184
   have q186 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q141 q142) q185 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q190 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q114) rfl
   have q191 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q102) rfl
   have q192 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q104) rfl
   have q193 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q107) rfl
   have q194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q109) rfl
   have q195 := Cash.Proof.mulL _ _ _ _ _ _ q193 q194 (@Cash.Proof.aj ℝ _ _ _)
   let q196 := Cash.Proof.leaf ⟨2, 0, 0⟩ q104
   let q197 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q107) (Cash.Proof.leaf ⟨2, 0, 0⟩ q109)
   have q198 := Cash.Proof.mulL _ _ _ _ _ _ q192 q195 (@Cash.Proof.aj ℝ q9 q196 q197)
   have q199 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 2, 0⟩ q102) (Cash.Proof.node q196 q197)
   have q200 := Cash.Proof.mulL _ _ _ _ _ _ q190 (Cash.Proof.mulL _ _ _ _ _ _ q191 q198 q199) (@Cash.Proof.aj ℝ _ _ _)
   let q203 := Cash.Proof.leaf ⟨1, 0, 0⟩ q102
   let q204 := Cash.Proof.pre (rexp (-w)) 1 Cash.Proof.eps
   let q205 := Cash.Proof.pre T 1 q204
   let q206 := Cash.Proof.pre q3 1 q205
   let q207 := Cash.Proof.node q203 (Cash.Proof.leaf ⟨0, 1, 0⟩ q206)
   have q208 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre ε 1 Cash.Proof.eps)
   have q209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q208) rfl
   have q210 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q205)
   have q211 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q210 rfl
   have q212 := Cash.Proof.mulR _ _ _ _ _ _ q209 q211 (@Cash.Proof.aj ℝ _ q203 _)
   have q214 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q3) q64 (@Cash.Proof.ajs ℝ _ _ _)) (@deg_one _ _ qi4)
   have q215 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q216 := Cash.Proof.both _ _ _ _ _ _ _ q60 q215 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q217 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q218 := Cash.Proof.both _ _ _ _ _ _ _ q63 q217 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q219 := Cash.L.negD _ _ 6 q218 (Cash.L.negD _ _ 5 q216 (Cash.L.packD _ _ q214))
   have q221 := fun (q213 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q9 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q60
     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q213 q62 q219 (@Cash.L.topD ℝ _ _) rfl
   have q222 := Cash.Proof.preL T _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q204)
   have q223 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q222 rfl
   have q224 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 T) (@Cash.Proof.normAtom ℝ q9 (rexp (-w))) q223
   have q225 := @Cash.Proof.cLeaf ℝ q9 q205 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q226 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 ε) (Cash.Proof.normNeg _ _ _ q224 q225) (@Cash.Proof.aj ℝ _ _ _)
   have q227 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q226 h
   have q229 := fun (q202 : Cash.L.D q207 2) => Cash.L.Product.conflict _ _ _ q212 _ 5 _ (Cash.L.refute _ _ q221) (Cash.L.packD _ _ q227) q202 rfl
   have q230 := @Cash.L.unpackD ℝ q9 q207 Cash.Proof.Kind.ge (Cash.L.refute _ _ q229)
   have q231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q102) rfl
   have q232 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q206) rfl
   have q233 := Cash.Proof.mulL _ _ _ _ _ _ q231 q232 (@Cash.Proof.aj ℝ _ _ _)
   have q234 := Cash.Proof.hmul _ _ _ _ _ q230 (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q233
   have q235 := @Cash.Proof.cLeaf ℝ q9 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q236 := Cash.Proof.both _ _ _ _ _ _ _ q235 q165 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q237 := Cash.Proof.both _ _ _ _ _ _ _ q236 q161 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q238 := @Cash.Proof.cLeaf ℝ q9 q24 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q239 := @Cash.Proof.cLeaf ℝ q9 q206 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q240 := Cash.Proof.both _ _ _ _ _ _ _ q238 q239 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q241 := Cash.Proof.both _ _ _ _ _ _ _ q237 q240 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q242 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q21) rfl
   have q243 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q11) rfl
   have q244 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q12) rfl
   have q245 := Cash.Proof.mulL _ _ _ _ _ _ q243 q244 (@Cash.Proof.aj ℝ _ _ _)
   have q246 := Cash.Proof.mulL _ _ _ _ _ _ q245 q242 (@Cash.Proof.aj ℝ q9 q13 q22)
   have q247 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q24) rfl
   have q248 := Cash.Proof.mulL _ _ _ _ _ _ q247 q232 (@Cash.Proof.aj ℝ _ q25 _)
   have q249 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q13 q22) (Cash.Proof.node q25 (Cash.Proof.leaf ⟨0, 2, 0⟩ q206))
   have q250 := @Cash.Proof.cLeaf ℝ q9 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q251 := @Cash.Proof.cLeaf ℝ q9 q11 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q252 := @Cash.Proof.cLeaf ℝ q9 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q253 := Cash.Proof.both _ _ _ _ _ _ _ q251 q252 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q254 := Cash.Proof.both _ _ _ _ _ _ _ q253 q250 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q255 := @Cash.Proof.cLeaf ℝ q9 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q256 := @Cash.Proof.cLeaf ℝ q9 q206 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q257 := Cash.Proof.both _ _ _ _ _ _ _ q255 q256 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q258 := Cash.Proof.both _ _ _ _ _ _ _ q254 q257 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q259 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q260 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
   have q261 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q9 2) q260
   have q262 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q146) rfl
   have q263 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q4) q261 q262
   have q264 := @Cash.Proof.cLeaf ℝ q9 q146 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q265 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q9 q4 2) q263) q264
   have q266 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ w _ _ _ _ (@Cash.Proof.normAtom ℝ q9 w) q224 (@Cash.Proof.ajs ℝ _ _ _)) q265 (@Cash.Proof.ajs ℝ _ _ _)
   have q267 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q10)
   have q268 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q267 rfl
   have q269 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q210 rfl
   have q270 := Cash.Proof.preR w _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q10)
   have q271 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q270 rfl
   have q272 := Cash.Proof.mulR _ _ _ _ _ _ q269 q271 (@Cash.Proof.ajs ℝ _ _ _)
   let q273 := Cash.Proof.leaf ⟨0, 1, 1⟩ q11
   let q274 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (Cash.Proof.leaf ⟨1, 0, 0⟩ q206)
   have q275 := Cash.Proof.mulR _ _ _ _ _ _ q268 q272 (@Cash.Proof.aj ℝ q9 q273 q274)
   have q276 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q3) q266 q275
   have q277 := @Cash.Proof.cLeaf ℝ q9 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q278 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q5 _ _ _ 1 q156) rfl
   have q279 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) (@Cash.Proof.normAtom ℝ q9 q6) q278
   let q280 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
   have q281 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q273 q280) q274
   have q282 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q273 q280) q281
   have q283 := Cash.Proof.normSub _ _ _ _ _ q276 (Cash.Proof.normNeg _ _ _ q279 q277) q282
   have q284 := @Cash.Proof.cLeaf ℝ q9 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q285 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 (Batch.e x)) q284
   have q286 := Cash.Proof.normSub _ _ _ _ _ q283 q285 (@Cash.Proof.left0 ℝ _ _ q274 _ _ _ (@Cash.Proof.left0 ℝ _ q273 q280 _ _ _ (@Cash.Proof.aj ℝ _ q273 _) (@Cash.Proof.aj ℝ _ _ q280)) (@Cash.Proof.aj ℝ _ _ q274))
   have q287 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q286 e
   have q288 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q246 q248 q249) (Cash.L.negD _ _ 5 q258 (Cash.L.packD _ _ q287))
   let q289 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) (Cash.Proof.leaf ⟨0, 2, 0⟩ q12)
   let q290 := Cash.Proof.leaf ⟨0, 2, 0⟩ q21
   let q291 := Cash.Proof.node q289 q290
   let q292 := Cash.Proof.leaf ⟨2, 0, 0⟩ q24
   have q293 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q291 (Cash.Proof.node q292 (Cash.Proof.leaf ⟨2, 0, 0⟩ q206))) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q241 q288)
   have q294 := @Cash.Proof.right1 ℝ _ q292 (Cash.Proof.leaf ⟨2, 0, 0⟩ q206) (Cash.Proof.leaf ⟨0, 2, 0⟩ q206) Cash.Proof.z q292 q239 (@Cash.Proof.azr ℝ q9 q292)
   let q295 := Cash.Proof.leaf ⟨2, 0, 0⟩ q102
   have q296 := Cash.Proof.left1 _ _ _ _ _ q294 (@Cash.Proof.aj ℝ q9 q295 q292)
   have q297 := @Cash.Proof.aj ℝ q9 q291 (Cash.Proof.node q295 q292)
   have q298 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q234 q293 (Cash.Proof.right1 _ _ _ _ _ q296 q297)
   let q300 := Cash.Proof.leaf ⟨1, 0, 0⟩ q114
   let q301 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.leaf ⟨1, 0, 1⟩ q18)
   let q302 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
   let q303 := Cash.Proof.node (Cash.Proof.node q300 (Cash.Proof.node q301 q302)) (Cash.Proof.node (Cash.Proof.node q123 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26)) q124)
   have q304 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q114) rfl
   have q305 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q9 q104) rfl
   have q306 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q9 q107) rfl
   have q307 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q9 q109) rfl
   have q308 := Cash.Proof.mulR _ _ _ _ _ _ q306 q307 (@Cash.Proof.aj ℝ _ _ _)
   have q309 := Cash.Proof.mulR _ _ _ _ _ _ q305 q308 (@Cash.Proof.aj ℝ q9 q123 q124)
   have q310 := Cash.Proof.mulR _ _ _ _ _ _ q304 q309 (@Cash.Proof.aj ℝ _ q300 _)
   have q311 := Cash.Proof.preR w _ _ _ 1 (Cash.Proof.preR q3 _ _ _ 1 q90)
   have q312 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q311 rfl
   have q313 := Cash.Proof.preR q5 _ _ _ 1 (Cash.Proof.preR q6 _ _ _ 1 q90)
   have q314 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q313 (@Eq.refl Bool true)
   have q315 := Cash.Proof.preR q4 _ _ _ 1 (Cash.Proof.preR q3 _ _ _ 1 q90)
   have q316 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) q315 rfl
   have q317 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (Batch.e x) _ _ _ 1 q90) rfl
   have q318 := Cash.Proof.mulR _ _ _ _ _ _ q316 q317 (@Cash.Proof.ajs ℝ _ _ _)
   have q319 := Cash.Proof.mulR _ _ _ _ _ _ q314 q318 (@Cash.Proof.ajs ℝ q9 q302 q301)
   have q320 := Cash.Proof.mulR _ _ _ _ _ _ q312 q319 (@Cash.Proof.ajs ℝ _ _ _)
   have q321 := Cash.Proof.mulL _ _ _ _ _ _ q310 q320 (@Cash.Proof.both ℝ _ q300 _ _ _ _ _ q303 (@Cash.Proof.aj ℝ _ q300 _) (@Cash.Proof.left0 ℝ _ q123 q124 _ _ _ (@Cash.Proof.aj ℝ _ q123 _) (@Cash.Proof.aj ℝ _ _ q124))
     (@Cash.Proof.aj ℝ _ _ _))
   have q326 := fun (q323 : q7 = 0) => have q324 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q7 _ _ _ (@Cash.Proof.normZero ℝ q9) q52 q53) q323 :); have q325 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q324)
     (Cash.L.negD _ _ _ q51 q86) :); (Cash.L.botD _ q325 :)
   have q331 := fun (q322 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q50)) 1) => have q330 := (fun (q327 : 1 ≤ q7) => have q328 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _
     (@Cash.Proof.normSub ℝ _ q7 _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q7) q64 (@Cash.Proof.ajs ℝ _ _ _)) q327 :); have q329 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q328) (@Cash.L.negD ℝ _ _ _ 1 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q63 q79
     (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) q322) :); (Cash.L.botD _ q329 :) :); (Or.elim (Cash.L.Rules.natGap t.L) q326 q330 :)
   have q334 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q137) rfl
   have q335 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q9) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q336 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
   have q337 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 ε) q335 q336
   have q338 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q337 p
   have q340 := fun (q333 : Cash.L.D q203 6) => Cash.L.Product.conflict _ _ _ q334 1 _ _ (Cash.L.packD _ _ q338) (Cash.L.refute _ _ q221) q333 rfl
   have q341 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q231 (Cash.L.refute _ _ q340)
   have q342 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q114) rfl
   have q343 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q104) rfl
   have q344 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q107) rfl
   have q345 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q109) rfl
   have q346 := Cash.Proof.mulL _ _ _ _ _ _ q344 q345 (@Cash.Proof.aj ℝ _ _ _)
   let q347 := Cash.Proof.leaf ⟨0, 2, 0⟩ q104
   let q348 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q107) (Cash.Proof.leaf ⟨0, 2, 0⟩ q109)
   have q349 := Cash.Proof.mulL _ _ _ _ _ _ q343 q346 (@Cash.Proof.aj ℝ q9 q347 q348)
   let q350 := Cash.Proof.node q347 q348
   have q351 := Cash.Proof.mulL _ _ _ _ _ _ q231 q349 (@Cash.Proof.aj ℝ q9 q295 q350)
   have q352 := Cash.Proof.mulL _ _ _ _ _ _ q342 q351 (@Cash.Proof.aj ℝ _ _ _)
   have q354 := Cash.L.linkNeg _ _ _ (@Cash.L.linkAtom ℝ _ _ _) q184
   have q355 := @Cash.Proof.left1 ℝ _ q295 q350 (Cash.Proof.node q196 q197) Cash.Proof.z q295 q183 (@Cash.Proof.azr ℝ q9 q295)
   have q356 := Cash.Proof.both _ _ _ _ _ _ _ q178 q355 (@Cash.Proof.azl ℝ q9 q295)
   let q357 := Cash.Proof.leaf ⟨2, 0, 0⟩ q114
   let q358 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.node q357 q350)) 1 Cash.Proof.eps
   have q359 := @Cash.Proof.cLeaf ℝ q9 q358 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q360 := Cash.Proof.pre (Cash.L.Lg q295) 1 Cash.Proof.eps
   have q361 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q360)
   have q363 := @Cash.Proof.cLeaf ℝ q9 q358 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q364 := @Cash.Proof.cLeaf ℝ q9 q360 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q365 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q358) (Cash.Proof.leaf ⟨0, 1, 0⟩ q360) (Cash.Proof.leaf ⟨0, 1, 0⟩ q358) (Cash.Proof.leaf ⟨1, 0, 0⟩ q360) Cash.Proof.z Cash.Proof.z Cash.Proof.z q363 q364
     (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q366 := @Cash.L.topD ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q358) (Cash.Proof.leaf ⟨0, 1, 0⟩ q360))
   have q372 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q20) rfl
   have q373 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q16) rfl
   have q374 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q18) rfl
   have q375 := Cash.Proof.mulL _ _ _ _ _ _ q373 q374 (@Cash.Proof.aj ℝ _ _ _)
   let q376 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q16) (Cash.Proof.leaf ⟨1, 0, 0⟩ q18)
   let q377 := Cash.Proof.leaf ⟨2, 0, 0⟩ q20
   have q378 := Cash.Proof.mulL _ _ _ _ _ _ q375 q372 (@Cash.Proof.aj ℝ q9 q376 q377)
   have q379 := Cash.Proof.mulL _ _ _ _ _ _ q342 q378 (@Cash.Proof.aj ℝ _ q357 _)
   have q380 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q26) rfl
   have q381 := Cash.Proof.mulL _ _ _ _ _ _ q343 q380 (@Cash.Proof.aj ℝ _ q347 _)
   let q382 := Cash.Proof.leaf ⟨0, 2, 0⟩ q26
   have q383 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q347 q382) q348
   have q384 := Cash.Proof.mulL _ _ _ _ _ _ q379 (Cash.Proof.mulL _ _ _ _ _ _ q381 q346 q383) (@Cash.Proof.aj ℝ _ _ _)
   let q386 := Cash.Proof.node q347 q292
   have q387 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q292 q347) (@Cash.Proof.aj ℝ q9 q386 q382)
   let q388 := Cash.Proof.node q386 q382
   have q389 := Cash.Proof.right0 _ _ _ _ _ q387 (@Cash.Proof.aj ℝ q9 q388 q348)
   let q390 := Cash.Proof.node q388 q348
   have q391 := Cash.Proof.left1 _ _ _ _ _ q389 (@Cash.Proof.aj ℝ q9 q295 q390)
   let q392 := Cash.Proof.node q289 q376
   let q393 := Cash.Proof.node q377 q290
   have q394 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q289 q376) (@Cash.Proof.ajs ℝ q9 q290 q377) (@Cash.Proof.aj ℝ q9 q392 q393)
   let q395 := Cash.Proof.node q392 q393
   have q396 := Cash.Proof.right1 _ _ _ _ _ q394 (@Cash.Proof.aj ℝ q9 q357 q395)
   have q397 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q357 q395) (Cash.Proof.node q295 q390)
   have q399 := @Cash.Proof.right0 ℝ _ q347 q292 q196 Cash.Proof.z q292 q130 (@Cash.Proof.azl ℝ q9 q292)
   let q400 := Cash.Proof.node q292 q382
   have q401 := @Cash.Proof.right0 ℝ _ q386 q382 q196 q292 q400 q399 (@Cash.Proof.aj ℝ q9 q292 q382)
   have q402 := Cash.Proof.both _ _ _ _ _ _ _ q401 q133 (@Cash.Proof.azr ℝ q9 q400)
   have q403 := Cash.Proof.both _ _ _ _ _ _ _ q129 q402 (@Cash.Proof.azl ℝ q9 q400)
   have q404 := @Cash.Proof.right0 ℝ _ q357 q395 (Cash.Proof.leaf ⟨0, 2, 0⟩ q114) Cash.Proof.z q395 q128 (@Cash.Proof.azl ℝ q9 q395)
   have q405 := Cash.Proof.both _ _ _ _ _ _ _ q404 q403 (@Cash.Proof.aj ℝ q9 q395 q400)
   have q407 := @Cash.Proof.cLeaf ℝ q9 q16 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q408 := @Cash.Proof.cLeaf ℝ q9 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q409 := Cash.Proof.both _ _ _ _ _ _ _ q407 q408 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q410 := Cash.Proof.both _ _ _ _ _ _ _ q236 q409 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q411 := @Cash.Proof.cLeaf ℝ q9 q20 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q412 := Cash.Proof.both _ _ _ _ _ _ _ q411 q161 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q413 := Cash.Proof.both _ _ _ _ _ _ _ q410 q412 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q414 := @Cash.Proof.cLeaf ℝ q9 q26 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q415 := Cash.Proof.both _ _ _ _ _ _ _ q238 q414 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q416 := Cash.Proof.both _ _ _ _ _ _ _ q413 q415 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q418 := fun (q1 : ¬-(ε * 2 * q3) ≤ ((w * 2 - q4) * q3 - 2 * q5 * q6 - 2 * Batch.e x) / q7) => have q187 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q186 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q188 := (Cash.L.posScaleD _ _ _ 2
     (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q127 (Cash.L.negD _ _ 1 q136 (Cash.L.packD _ _ q187)) :); have q189 := (@Cash.L.unpackD ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q114) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q102)
     (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q104) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q107) (Cash.Proof.leaf ⟨1, 0, 0⟩ q109))))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q116 q188) :); have q201 := (Cash.Proof.hmul _ _ _ _ _ q189
     (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q200 :); have q353 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q352 q188 :); have q368 := (fun (q332 : Cash.L.D (Cash.Proof.node q300 (Cash.Proof.node q123 q124)) 5) =>
     have q362 := (Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.mulL ℝ _ _ _ _ _ _ _ q190 q198 (@Cash.Proof.aj ℝ _ _ _)) (@Cash.L.negD ℝ _ _ _ 5 (@Cash.Proof.both ℝ _ q300 _ _ _ _ _ _ q115 q112
     (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) q332) :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q295) q354 q356 (Cash.Proof.left0 _ _ _ _ _ q359 q361) _ _ _ 7 q341 q362 q353
     (Cash.L.negD _ _ _ q365 q366) (@Eq.refl Bool true) :) :); have q370 := (fun (q299 : Cash.L.D q303 2) => Cash.L.Product.conflict _ _ _ q321 _ _ _ (Cash.L.refute _ _ q331) (Cash.L.refute _ _ q368) q299 rfl :);
     have q371 := (@Cash.L.unpackD ℝ q9 q303 Cash.Proof.Kind.ge (Cash.L.refute _ _ q370) :); have q385 := (Cash.Proof.hmul _ _ _ _ _ q371 (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q384 :);
     have q398 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q298 q385 (Cash.Proof.both _ _ _ _ _ _ _ q396 q391 q397) :); have q406 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q201 q398 q405 :);
     have q417 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q101 q406 q416 :); (Cash.Proof.hfalse q417 :)
   exact Classical.byContradiction q418)

variable [Laws P]

theorem bounds [IsGalois ℚ K] [Destruction P] [Harvest P] (ι : K →+* F) (m : ℕ) :
    ∀ᶠ w in atTop, ∀ t : Wing, t.m = m → ∀ l ∈ t.lot P ι w,
      0 ≤ l.x ∧ -1 ≤ l.d := by
  filter_upwards [Wing.floor P ι m (by norm_num : (0:ℝ) < 1)] with w h t eq l hl
  obtain ⟨x,f,rfl⟩ := hl
  exact ⟨f.nonneg,h t eq x f⟩

theorem zero (ι : K →+* F) (t : Wing) (w : ℝ) :
    ∃ h ∈ t.lot P ι w, h.x ≤ 0 ∧ h.d ≤ w / t.L := by
  obtain ⟨d,e,h⟩ := Grading.fresh (P := P) Unit
  let x : Batch.On P K Unit :=
    ⟨_,d,fun _ _ => 0,fun _ _ _ => Subsingleton.elim ..⟩
  have c : Cubic w x.signal := by
    intro a i σ
    change |har σ 0| ≤ _
    simp; positivity
  refine ⟨_,⟨x.batch,⟨fun _ => PowerTag.const _ 0, c⟩,rfl⟩,?_⟩
  change t.cost _ ≤ 0 ∧ t.deficit w _ ≤ _
  change x.desk.e = _ at e
  change x.desk.ht = _ at h
  rw [cost,deficit,←t.energy,←t.height,e,h]
  simpa using (t.fuel_bounds (K := K) w).2

end Wing

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
