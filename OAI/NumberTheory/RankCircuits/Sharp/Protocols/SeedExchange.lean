-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.SeedRig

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

variable [Laws P] {t s : Wing} {D ε v : ℝ} {ι : K →+* F} [Fintype N]
variable {z f : Batch.On P K (N × Fin t.L)} {x : Batch.On P K N}

variable [Spectrum.WAPI] [IsGalois ℚ K] [Harvest P]

set_option maxHeartbeats 4000000 in
theorem Wing.discount {x : Batch P K} {w w' d : ℝ} (f : t.Fly ι w' x)
    (p : w ≤ w') (tax : w' - w ≤ t.L * d)
    (big : 4 * HR.rad K ≤ exp w) :
    ∃ h ∈ t.lot P ι w, h.x ≤ t.cost x ∧ h.d ≤ t.deficit w x + d + 4 := by
  obtain ⟨y,r,c,e⟩ := f.descend p big
  refine ⟨_,⟨y,r,rfl⟩,c,e.trans ?_⟩
  have b : (4 * HR.rad K / exp w + 3 * exp (w-w')) / t.L ≤ 4 := by
    have i : 4 * HR.rad K / exp w ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1 qi2 _ _ _ _
                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                             let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                             let q5 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                                             let q6 := Cash.Proof.leaf ⟨4, 0, 0⟩ q5
                                             let q7 := Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps
                                             let q8 := Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps
                                             let q9 := Cash.Proof.pre (rexp w) 1 Cash.Proof.eps
                                             have q10 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q11 := Cash.Proof.left0 _ _ _ _ _ q10 (@Cash.Proof.azl ℝ q4 q6)
                                             have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                             let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                             have q15 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q16 := Cash.Proof.left0 _ _ _ _ _ q15 (@Cash.Proof.azl ℝ q4 q14)
                                             have q17 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                             have q18 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q19 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                             have q21 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q22 := Cash.Proof.both _ _ _ _ _ _ _ q15 q21 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                             have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q14 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q18)
                                               (@Cash.Proof.ajs ℝ _ q14 _)) (@HR.one_le_rad _ _ qi2)
                                             have q24 := Cash.L.negD _ _ 6 q20 (Cash.L.negD _ _ 5 q22 (Cash.L.packD _ _ q23))
                                             have q26 := fun (q13 : Cash.L.D q14 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q14) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q16
                                               (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q13 q17 q24 (@Cash.L.topD ℝ _ _) rfl
                                             have q27 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q12 (Cash.L.refute _ _ q26)
                                             let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                             have q29 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q30 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                             have q31 := Cash.Proof.both _ _ _ _ _ _ _ q29 q30 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                             have q32 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
                                             have q33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 4) (@Cash.Proof.normAtom ℝ q4 (HR.rad K)) q32
                                             have q34 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                             have q35 := @Cash.Proof.aj ℝ q4 q28 (Cash.Proof.leaf ⟨0, 4, 0⟩ q5)
                                             have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) (Cash.Proof.normNeg _ _ _ q33 q34) q35
                                             have q37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q36 big
                                             have q39 := fun (q3 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                               (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) q11 (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                               (@Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ 6 _ q27 (@Cash.L.topD ℝ q4 q28) (Cash.L.negD _ _ 5 q31 (Cash.L.packD _ _ q37)) q3 rfl
                                             have q40 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q41 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q42 := Cash.Proof.both _ _ _ _ _ _ _ q40 q41 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                             let q43 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                             have q44 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q43 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q42 (Cash.L.refute _ _ q39))
                                             let q46 := Cash.Proof.pre (rexp w)⁻¹ 1 Cash.Proof.eps
                                             let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q46))) 1 Cash.Proof.eps)
                                             have q48 := @Cash.Rules.div_rule ℝ q4 (4 * HR.rad K) (rexp w)
                                             have q49 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q46)
                                             have q50 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q49 rfl
                                             have q51 := Cash.Proof.normMul _ _ _ _ _ q33 (@Cash.Proof.normAtom ℝ q4 ((rexp w)⁻¹)) q50
                                             have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q18
                                             have q53 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans q48 q51) q52 (@Cash.Proof.ajs ℝ _ _ _)
                                             have q55 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (HR.rad K) 1 q46) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                             have q56 := Cash.Proof.both _ _ _ _ _ _ _ q15 q55 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                             have q57 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (HR.rad K) 1 q46) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                             have q58 := Cash.Proof.both _ _ _ _ _ _ _ q18 q57 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                             have q60 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q46))
                                             have q61 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q46))
                                             have q62 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (HR.rad K) 1 q46)
                                             have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q62 (@Eq.refl Bool true)
                                             let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q46)
                                             have q65 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q63 (@Cash.L.topD ℝ q4 q64)
                                             let q70 := Cash.Proof.node (Cash.Proof.node q47 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps))) q43
                                             have q71 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ q28 _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) (@Cash.Proof.normAtom ℝ q4 (rexp w)) (@Cash.Proof.normAtom ℝ q4 ((rexp w)⁻¹)))
                                               (@Cash.Proof.normAtom ℝ q4 (log (rexp w)⁻¹))
                                             have q72 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps))
                                             have q73 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q74 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q75 := Cash.Proof.left1 _ _ _ _ _ q74 (@Cash.Proof.azr ℝ q4 q47)
                                             have q76 := Cash.Proof.both _ _ _ _ _ _ _ q75 q73 (@Cash.Proof.azr ℝ q4 q47)
                                             have q77 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) q71 q60 q50 q72 q76
                                             have q80 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 (rexp w)))
                                             have q86 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) q29
                                             have q87 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                             have q88 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q86 q87
                                             have q90 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                             have q91 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) q90 (@Cash.Proof.azr ℝ q4 q28)
                                             have q92 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q91 (And.left (Cash.L.Rules.exp w))
                                             have q94 := fun (q85 : rexp w ≤ 0) => have q89 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q88 q85 :); have q93 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q89) (Cash.L.negD _ _ 1 q29
                                               (Cash.L.packD _ _ q92)) :); (Cash.L.botD _ q93 :)
                                             have q95 := fun (q79 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q46) 6) => have q84 := (fun (q81 : 0 < (rexp w)⁻¹) => have q82 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                               (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ((rexp w)⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
                                               (@Cash.Proof.azr ℝ _ _)) q81 :); have q83 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q82) q79 :); (Cash.L.botD _ q83 :) :); (Or.elim (And.left q80) q84 q94 :)
                                             have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                                             have q98 := fun (q78 : Cash.L.D q64 6) => Cash.L.Product.conflict _ _ _ q96 _ _ _ (Cash.L.refute _ _ q26) (Cash.L.refute _ _ q95) q78 (@Eq.refl Bool true)
                                             have q99 := @Cash.L.weaken ℝ _ q64 1 3 rfl (Cash.L.refute _ _ q98)
                                             have q100 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q63 q99
                                             have q101 := fun (q69 : Cash.L.D q70 3) => Cash.L.orClash _ _ _ _ q77 q100 q69
                                             have q102 := @Cash.L.unpackD ℝ q4 q70 Cash.Proof.Kind.eq (Cash.L.refute _ _ q101)
                                             have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                                             have q104 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps)
                                             have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q104 rfl
                                             have q106 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q46))) 1 Cash.Proof.eps)
                                             have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q106 (@Eq.refl Bool true)
                                             have q108 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q46))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                               (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps))
                                             have q109 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q46))) 1 Cash.Proof.eps))
                                               (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
                                             have q110 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q107 q105 q108) q103 q109
                                             have q112 := And.right (And.right (Cash.L.Rules.inv (rexp w)))
                                             have q113 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q114 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp w))) q113
                                             have q115 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q116 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp w)⁻¹)) q115
                                             have q117 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps))
                                             have q118 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q114 q116 q117) q112
                                             have q119 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q74 q41 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (Cash.L.packD _ _ q118)
                                             have q120 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)) Cash.Proof.Kind.eq q119
                                             have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q104 rfl
                                             have q122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                             have q123 := Cash.Proof.mulL _ _ _ _ _ _ q121 q122 (@Cash.Proof.aj ℝ _ _ _)
                                             have q126 := fun (q1 : ¬4 * HR.rad K / rexp w ≤ 1) => have q54 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q53 (Cash.Proof.negLE _ _ _ q1) :); have q59 := (Cash.L.negD _ _ 2 q58
                                               (Cash.L.negD _ _ 1 q56 (Cash.L.packD _ _ q54)) :); have q67 := (fun (q45 : Cash.L.D q47 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q60 (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw)
                                               (Cash.Proof.left0 _ _ _ _ _ q15 q61) (@Cash.Proof.azr ℝ q4 q47) _ 1 1 _ q65 q17 q59 q45 (@Eq.refl Bool true) :); have q68 := (@Cash.L.unpackD ℝ q4 q47 Cash.Proof.Kind.gt
                                               (Cash.L.refute _ _ q67) :); have q111 := (Cash.Proof.hadd _ _ _ _ _ q68 (Cash.Proof.heqMul _ _ _ q102 q110) (@Cash.Proof.right0 ℝ _ _ _ q47 _ _ (@Cash.Proof.right0 ℝ _ _ _ q47 _ _
                                               (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q124 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q111
                                               (Cash.Proof.heqMul _ _ _ q120 q123) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q115 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) :);
                                               have q125 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q44 q124 (@Cash.Proof.both ℝ _ q43 _ _ _ _ _ _ q73 q113 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q125 :)
                                             exact Classical.byContradiction q126)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _ _ _ _
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
     let q4 := rexp (w - w')
     let q5 : ℝ := Nat.cast t.L
     let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q7 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     let q8 := q5⁻¹
     let q9 := Cash.Proof.pre q8 1 Cash.Proof.eps
     let q10 := Cash.Proof.pre q4 1 q9
     have q11 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 3⟩) (⟨0, 3, 3⟩) (@Cash.Proof.epsR ℝ q6 q10) (@Eq.refl Bool true)
     let q12 := (rexp w)⁻¹
     let q13 := Cash.Proof.pre (HR.rad K) 1 (Cash.Proof.pre q12 1 q9)
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) (@Eq.refl Bool true)
     let q15 := Cash.Proof.leaf ⟨0, 3, 3⟩ q10
     let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
     have q17 := Cash.Proof.mulL _ _ _ _ _ _ q11 q14 (@Cash.Proof.aj ℝ q6 q15 q16)
     let q18 := Cash.Proof.node q15 q16
     have q19 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q18
     have q20 := @Cash.Rules.div_rule ℝ q6 (4 * HR.rad K) (rexp w)
     let q21 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
     have q22 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q21) rfl
     have q23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 4) (@Cash.Proof.normAtom ℝ q6 (HR.rad K)) q22
     let q24 := Cash.Proof.pre q12 1 Cash.Proof.eps
     have q25 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q24)
     have q26 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q25 rfl
     have q27 := Cash.Proof.normMul _ _ _ _ _ q23 (@Cash.Proof.normAtom ℝ q6 q12) q26
     let q28 := Cash.Proof.pre q4 1 Cash.Proof.eps
     have q29 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q28) rfl
     have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 3) (@Cash.Proof.normAtom ℝ q6 q4) q29
     let q31 := Cash.Proof.pre (HR.rad K) 1 q24
     let q32 := Cash.Proof.leaf ⟨4, 0, 0⟩ q31
     let q33 := Cash.Proof.leaf ⟨3, 0, 0⟩ q28
     have q34 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans q20 q27) q30 (@Cash.Proof.aj ℝ q6 q32 q33)
     have q35 := Cash.Proof.preL q12 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q9)
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (Cash.Proof.preL (HR.rad K) _ _ _ 1 q35) (@Eq.refl Bool true)
     have q37 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q9)
     have q38 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q37 rfl
     have q39 := Cash.Proof.mulL _ _ _ _ _ _ q36 q38 (@Cash.Proof.ajs ℝ _ _ _)
     have q40 := Cash.Proof.normMul _ _ _ _ _ q34 (@Cash.Proof.normAtom ℝ q6 q8) q39
     have q41 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 4) q41
     have q43 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ q5) q40) q42 (@Cash.Proof.ajs ℝ _ _ _)
     have q45 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have q46 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
     have q47 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q48 := Cash.Proof.both _ _ _ _ _ _ _ q46 q47 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q49 := Cash.Proof.both _ _ _ _ _ _ _ q45 q48 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q51 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q52 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨0, 3, 3⟩) (⟨3, 0, 3⟩) rfl
     have q53 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q54 := Cash.Proof.both _ _ _ _ _ _ _ q52 q53 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q55 := Cash.Proof.both _ _ _ _ _ _ _ q51 q54 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     let q58 := Cash.Proof.pre q5 1 q9
     let q59 := Cash.Proof.pre q4 1 q58
     let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
     let q61 := Cash.Proof.pre (HR.rad K) 1 (Cash.Proof.pre q12 1 q58)
     let q62 := Cash.Proof.leaf ⟨4, 0, 2⟩ q61
     let q63 := Cash.Proof.node q60 q62
     let q64 := Cash.Proof.leaf ⟨0, 4, 2⟩ q31
     let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
     let q66 := Cash.Proof.node q63 (Cash.Proof.node q64 q65)
     have q67 := Cash.Proof.preL q12 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q58)
     have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (HR.rad K) _ _ _ 1 q67) (@Eq.refl Bool true)
     have q69 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q58)
     have q70 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 3⟩) (⟨0, 1, 0⟩) (⟨0, 3, 3⟩) q69 rfl
     let q71 := Cash.Proof.leaf ⟨0, 1, 0⟩ q61
     let q72 := Cash.Proof.leaf ⟨0, 3, 3⟩ q59
     have q73 := Cash.Proof.mulL _ _ _ _ _ _ q68 q70 (@Cash.Proof.ajs ℝ q6 q71 q72)
     have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q31) rfl
     have q75 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 3⟩) (⟨1, 0, 0⟩) (⟨3, 0, 3⟩) (@Cash.Proof.epsR ℝ q6 q28) rfl
     have q76 := Cash.Proof.mulL _ _ _ _ _ _ q74 q75 (@Cash.Proof.aj ℝ _ _ _)
     let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
     let q78 := Cash.Proof.node q77 (Cash.Proof.leaf ⟨3, 0, 3⟩ q28)
     let q79 := Cash.Proof.node q72 q71
     have q80 := Cash.Proof.mulR _ _ _ _ _ _ q76 q73 (@Cash.Proof.ajs ℝ q6 q78 q79)
     have q82 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q5))
     let q84 := Cash.Proof.pre q5 1 Cash.Proof.eps
     have q85 := @Cash.Proof.cLeaf ℝ q6 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q86 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) q85
     have q87 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q84)
     have q88 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q86 q87
     have q91 := And.left (And.right (@Cash.Rules.inv_rule ℝ q6 q5))
     have q93 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q94 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q8) q93
     have q95 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
     have q96 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q94 q95
     have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q28) rfl
     have q101 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (w - w')))
     have q102 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 0⟩) rfl) q100 (Cash.L.packD _ _ q101)
     have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q6 q31) rfl
     have q104 := @Cash.Proof.cLeaf ℝ q6 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
     let q108 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
     have q109 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q110 := Cash.Proof.left0 _ _ _ _ _ q109 (@Cash.Proof.azl ℝ q6 q108)
     have q111 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
     have q112 := @Cash.Proof.cLeaf ℝ q6 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q113 := Cash.Proof.both _ _ _ _ _ _ _ q51 q112 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q114 := @Cash.Proof.cLeaf ℝ q6 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q115 := Cash.Proof.both _ _ _ _ _ _ _ q109 q114 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q116 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q108 _ _ (@Cash.Proof.normAtom ℝ q6 (HR.rad K)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q51) (@Cash.Proof.ajs ℝ _ q108 _))
       (@HR.one_le_rad _ _ qi2)
     have q117 := Cash.L.negD _ _ 6 q113 (Cash.L.negD _ _ 5 q115 (Cash.L.packD _ _ q116))
     have q119 := fun (q107 : Cash.L.D q108 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q108) (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q110 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q107 q111 q117
       (@Cash.L.topD ℝ _ _) rfl
     have q121 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 (rexp w)))
     have q127 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q128 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp w)) q127
     have q129 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps))
     have q130 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q128 q129
     have q132 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q133 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps))
     have q134 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp w)) q132 q133
     have q135 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q134 (And.left (Cash.L.Rules.exp w))
     have q137 := fun (q126 : rexp w ≤ 0) => have q131 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q130 q126 :); have q136 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q131) (Cash.L.negD _ _ 1 q127 (Cash.L.packD _ _ q135)) :);
       (Cash.L.botD _ q136 :)
     have q138 := fun (q120 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) 6) => have q125 := (fun (q122 : 0 < q12) => have q123 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q12 _ _ _ _
       (@Cash.Proof.normAtom ℝ q6 q12) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q122 :); have q124 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q123) q120 :);
       (Cash.L.botD _ q124 :) :); (Or.elim (And.left q121) q125 q137 :)
     have q140 := fun (q105 : Cash.L.D q77 6) => Cash.L.Product.conflict _ _ _ q106 _ _ _ (Cash.L.refute _ _ q119) (Cash.L.refute _ _ q138) q105 rfl
     have q141 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) q103 (Cash.L.negD _ _ _ q104 (Cash.L.refute _ _ q140))
     have q142 := @Cash.Proof.cLeaf ℝ q6 q31 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q143 := Cash.L.linkNeg _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q32) q142
     have q144 := @Cash.Proof.left0 ℝ _ q32 q33 (Cash.Proof.leaf ⟨0, 4, 0⟩ q31) Cash.Proof.z q33 q142 (@Cash.Proof.azl ℝ q6 q33)
     let q145 := Cash.Proof.pre (Cash.L.Lg q32) 1 Cash.Proof.eps
     have q146 := @Cash.Proof.cLeaf ℝ q6 q145 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q147 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q33) 1 Cash.Proof.eps)
     have q148 := Cash.Proof.left1 _ _ _ _ _ q146 (@Cash.Proof.azr ℝ q6 q147)
     have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q31) rfl
     have q150 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 3⟩) (⟨4, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q28) rfl
     have q151 := Cash.Proof.mulL _ _ _ _ _ _ q149 q150 (@Cash.Proof.aj ℝ q6 q32 q33)
     have q153 := @Cash.L.topD ℝ q6 (Cash.Proof.node q147 (Cash.Proof.leaf ⟨0, 1, 0⟩ q145))
     have q155 := fun (q99 : Cash.L.D q78 6) => have q152 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) q151 q99 :);
       (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q33) q143 q144 q148 _ _ _ _ q102 q141 q152 q153 (@Eq.refl Bool true) :)
     let q157 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨4, 0, 2⟩ q13)
     have q158 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     have q159 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) q158 q111
     have q160 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     have q161 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 3⟩) (⟨4, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q10) rfl
     have q162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
     have q163 := Cash.Proof.mulL _ _ _ _ _ _ q161 q162 (@Cash.Proof.aj ℝ _ _ _)
     let q164 := Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ q10) (Cash.Proof.leaf ⟨4, 0, 0⟩ q13)
     have q165 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) q164
     have q167 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     have q168 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     have q169 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q170 := Cash.L.assemble _ _ _ _ _ _ q167 q167 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q168 q169
     have q171 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) q164 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q164 q45 (@Cash.Proof.azl ℝ q6 q164)
     have q172 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q173 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q164) 1 Cash.Proof.eps)
     have q174 := Cash.Proof.left1 _ _ _ _ _ q172 (@Cash.Proof.azr ℝ q6 q173)
     have q175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q10) rfl
     have q176 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 2⟩) (⟨3, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
     have q177 := Cash.Proof.mulL _ _ _ _ _ _ q175 q176 (@Cash.Proof.aj ℝ _ _ _)
     have q179 := @Cash.L.topD ℝ q6 (Cash.Proof.node q173 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     have q182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 3⟩) (⟨3, 0, 3⟩) (@Cash.Proof.epsR ℝ q6 q10) rfl
     have q183 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 2⟩) (⟨3, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
     have q184 := Cash.Proof.mulL _ _ _ _ _ _ q182 q183 (@Cash.Proof.aj ℝ _ _ _)
     have q186 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (HR.rad K) _ _ _ 1 q35) rfl
     have q187 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 3⟩) (⟨1, 0, 0⟩) (⟨3, 0, 3⟩) q37 rfl
     have q188 := Cash.Proof.mulL _ _ _ _ _ _ q186 q187 (@Cash.Proof.ajs ℝ _ _ _)
     have q202 := @Cash.Proof.cLeaf ℝ q6 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q203 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q9)
     have q204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q203 rfl
     have q205 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) (@Cash.Proof.normAtom ℝ q6 q8) q204
     have q206 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Cash.Proof.normNeg _ _ _ q205 q202) (@Cash.Proof.aj ℝ _ _ _)
     have q211 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 3⟩) (⟨0, 3, 3⟩) (@Cash.Proof.epsR ℝ q6 q59) (@Eq.refl Bool true)
     have q212 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 2⟩) (⟨3, 0, 3⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q61) (@Eq.refl Bool true)
     let q213 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
     let q214 := Cash.Proof.leaf ⟨0, 4, 2⟩ q61
     have q215 := @Cash.Proof.mulL ℝ _ q213 q214 (Cash.Proof.leaf ⟨3, 0, 3⟩ Cash.Proof.eps) q72 q71 q79 q211 q212 (@Cash.Proof.aj ℝ q6 q72 q71)
     have q216 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 2⟩) (⟨3, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q31) rfl
     have q217 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 3⟩) (⟨3, 0, 3⟩) (@Cash.Proof.epsR ℝ q6 q28) rfl
     have q218 := Cash.Proof.mulL _ _ _ _ _ _ q216 q217 (@Cash.Proof.aj ℝ _ q77 _)
     have q219 := Cash.Proof.mulL _ _ _ _ _ _ q215 q218 (@Cash.Proof.aj ℝ q6 q79 q78)
     have q220 := @Cash.Proof.cLeaf ℝ q6 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q221 := @Cash.Proof.cLeaf ℝ q6 q61 (⟨4, 0, 2⟩) (⟨0, 4, 2⟩) rfl
     have q222 := @Cash.Proof.both ℝ _ q60 q62 q213 q214 Cash.Proof.z Cash.Proof.z Cash.Proof.z q220 q221 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q223 := @Cash.Proof.cLeaf ℝ q6 q31 (⟨0, 4, 2⟩) (⟨4, 0, 2⟩) rfl
     have q224 := @Cash.Proof.cLeaf ℝ q6 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q225 := Cash.Proof.both _ _ _ _ _ _ _ q223 q224 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q226 := Cash.Proof.both _ _ _ _ _ _ _ q222 q225 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q59) rfl
     have q232 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 2⟩) (⟨0, 1, 0⟩) (⟨0, 4, 2⟩) (@Cash.Proof.epsR ℝ q6 q61) rfl
     have q233 := @Cash.Proof.mulL ℝ _ q60 q62 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q213 q214 (Cash.Proof.node q213 q214) q231 q232 (@Cash.Proof.aj ℝ q6 q213 q214)
     have q234 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 2⟩) (⟨0, 1, 0⟩) (⟨4, 0, 2⟩) (@Cash.Proof.epsR ℝ q6 q31) rfl
     have q235 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q28) rfl
     have q236 := Cash.Proof.mulL _ _ _ _ _ _ q234 q235 (@Cash.Proof.aj ℝ _ _ _)
     have q237 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q213 q214) (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 2⟩ q31) (Cash.Proof.leaf ⟨1, 0, 0⟩ q28))
     let q240 := Cash.Proof.pre (HR.rad K) 2 (Cash.Proof.pre q12 2 q9)
     let q241 := Cash.Proof.pre (HR.rad K) 1 (Cash.Proof.pre q12 1 q10)
     let q242 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q240) (Cash.Proof.leaf ⟨3, 0, 3⟩ q241)
     let q243 := Cash.Proof.node q242 (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
     have q244 := Cash.Proof.preL q12 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q10)
     have q245 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3, 3⟩) (⟨0, 3, 3⟩) (Cash.Proof.preL (HR.rad K) _ _ _ 1 q244) (@Eq.refl Bool true)
     have q246 := Cash.Proof.preB q12 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 q9)
     have q247 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB (HR.rad K) _ _ _ 1 1 q246) (@Eq.refl Bool true)
     have q248 := Cash.Proof.mulR _ _ _ _ _ _ q245 q247 (@Cash.Proof.ajs ℝ _ _ _)
     have q249 := Cash.Proof.mulR _ _ _ _ _ _ q74 q248 (@Cash.Proof.ajs ℝ _ q77 _)
     have q250 := @Cash.Proof.cLeaf ℝ q6 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q251 := @Cash.Proof.cLeaf ℝ q6 q240 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q252 := @Cash.Proof.cLeaf ℝ q6 q241 (⟨3, 0, 3⟩) (⟨0, 3, 3⟩) rfl
     have q253 := Cash.Proof.both _ _ _ _ _ _ _ q251 q252 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q254 := Cash.Proof.both _ _ _ _ _ _ _ q253 q250 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q258 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 2⟩) (⟨0, 4, 2⟩) (@Cash.Proof.epsR ℝ q6 q31) rfl
     have q259 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 2⟩) (⟨4, 0, 2⟩) (@Cash.Proof.epsR ℝ q6 q240) rfl
     have q260 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 3⟩) (⟨4, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q241) rfl
     have q261 := Cash.Proof.mulL _ _ _ _ _ _ q259 q260 (@Cash.Proof.aj ℝ _ _ _)
     let q262 := Cash.Proof.leaf ⟨4, 0, 2⟩ q240
     let q263 := Cash.Proof.leaf ⟨1, 0, 0⟩ q241
     have q264 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q262 q263) q64
     let q268 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q65
     let q270 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
     let q271 := Cash.Proof.leaf ⟨1, 0, 0⟩ q270
     have q272 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre w' 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q273 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre w 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q274 := Cash.Proof.both _ _ _ _ _ _ _ q272 q273 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q275 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre w 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q276 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 w) q275
     have q277 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w' 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))
     have q278 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 w') q276 q277
     have q279 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q278 p
     have q280 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 w') q272
     let q281 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)
     let q282 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w' 1 Cash.Proof.eps)
     have q283 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 w) q280 (@Cash.Proof.ajs ℝ q6 q281 q282)
     have q284 := @Cash.Proof.cLeaf ℝ q6 q270 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q285 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q4)) q284
     let q286 := Cash.Proof.leaf ⟨0, 1, 0⟩ q270
     have q287 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q286 q282) q281
     have q288 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q282 q286) q287
     have q289 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q283 q285 q288) (And.right (Cash.L.Rules.exp (w - w')))
     have q290 := @Cash.Proof.cLeaf ℝ q6 q270 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q291 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre w' 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q292 := Cash.Proof.both _ _ _ _ _ _ _ q290 q291 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q293 := @Cash.Proof.both ℝ _ (Cash.Proof.node q286 q282) q281 (Cash.Proof.node q271 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w' 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩
       (Cash.Proof.pre w 1 Cash.Proof.eps)) Cash.Proof.z Cash.Proof.z Cash.Proof.z q292 q275 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q294 := Cash.Proof.both _ _ _ _ _ _ _ q284 q272 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q295 := Cash.Proof.both _ _ _ _ _ _ _ q294 q273 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q296 := Cash.L.negD _ _ 4 q295 (Cash.L.negD _ _ 4 q293 (Cash.L.packD _ _ q289))
     let q297 := Cash.Proof.node q282 q281
     have q298 := Cash.Proof.left0 _ _ _ _ _ q290 (@Cash.Proof.azl ℝ q6 q282)
     have q299 := Cash.Proof.left0 _ _ _ _ _ q298 (@Cash.Proof.aj ℝ q6 q282 q281)
     let q300 := Cash.Proof.pre (Cash.L.Lg q271) 1 Cash.Proof.eps
     have q301 := @Cash.Proof.cLeaf ℝ q6 q300 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q302 := Cash.Proof.pre (Cash.L.Lg q297) 1 Cash.Proof.eps
     have q303 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q302)
     have q304 := @Cash.Proof.cLeaf ℝ q6 q300 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q305 := @Cash.Proof.cLeaf ℝ q6 q302 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q306 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q300) (Cash.Proof.leaf ⟨0, 1, 0⟩ q302) (Cash.Proof.leaf ⟨0, 1, 0⟩ q300) (Cash.Proof.leaf ⟨1, 0, 0⟩ q302) Cash.Proof.z Cash.Proof.z Cash.Proof.z q304 q305
       (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q307 := @Cash.L.topD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q300) (Cash.Proof.leaf ⟨0, 1, 0⟩ q302))
     have q309 := fun (q269 : Cash.L.D q271 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q297) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q271) q299 (Cash.Proof.left0 _ _ _ _ _ q301 q303) 6 _ 4 7
       (Cash.L.negD _ _ 5 q274 (Cash.L.packD _ _ q279)) q269 q296 (Cash.L.negD _ _ _ q306 q307) (@Eq.refl Bool true)
     have q311 := fun (q267 : Cash.L.D q268 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q4 _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw)
       (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q109 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) _ 1 1 _ (@Cash.L.topD ℝ _ _) q111 (@Cash.L.negD ℝ _ q268 _ 2 (@Cash.Proof.both ℝ _ _ q65 _ _ _ _ _ q51 q224
       (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q267) (Cash.L.refute _ _ q309) rfl
     have q312 := @Cash.L.unpackD ℝ q6 q268 Cash.Proof.Kind.ge (Cash.L.refute _ _ q311)
     have q313 := @Cash.Proof.cLeaf ℝ q6 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q314 := @Cash.Proof.ajs ℝ q6 q213 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     let q315 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q213
     have q316 := Cash.Proof.left0 _ _ _ _ _ q314 (@Cash.Proof.aj ℝ q6 q315 q262)
     let q317 := Cash.Proof.node q315 q262
     let q318 := Cash.Proof.node q214 q263
     have q319 := Cash.Proof.left0 _ _ _ _ _ q316 (@Cash.Proof.aj ℝ q6 q317 q318)
     have q320 := Cash.Proof.both _ _ _ _ _ _ _ q319 q313 (@Cash.Proof.azr ℝ q6 (Cash.Proof.node q317 q318))
     have q323 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q10) rfl
     have q324 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 2⟩) (⟨4, 0, 2⟩) (@Cash.Proof.epsL ℝ q6 q13) rfl
     have q325 := Cash.Proof.mulR _ _ _ _ _ _ q323 q324 (@Cash.Proof.aj ℝ _ _ _)
     have q326 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (Cash.Proof.preL (HR.rad K) _ _ _ 1 q244) rfl
     have q327 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨4, 0, 2⟩) (⟨0, 16, 2⟩) (Cash.Proof.preB (HR.rad K) _ _ _ 1 1 q246) rfl
     have q328 := Cash.Proof.mulR _ _ _ _ _ _ q326 q327 (@Cash.Proof.ajs ℝ _ _ _)
     let q329 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 2⟩ q240) (Cash.Proof.leaf ⟨0, 4, 0⟩ q241)
     have q330 := Cash.Proof.mulL _ _ _ _ _ _ q325 q328 (@Cash.Proof.ajs ℝ q6 q157 q329)
     have q331 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (@Cash.Proof.normNeg ℝ _ _ q32 _ (Eq.trans q20 q27) q142) (@Cash.Proof.aj ℝ _ _ _)) i
     have q332 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨0, 3, 15⟩) (⟨3, 0, 15⟩) rfl
     have q333 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
     have q334 := Cash.Proof.both _ _ _ _ _ _ _ q332 q333 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q335 := Cash.Proof.both _ _ _ _ _ _ _ q253 q334 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q336 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 2⟩) (⟨0, 16, 2⟩) (@Cash.Proof.epsR ℝ q6 q240) rfl
     have q337 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 3⟩) (⟨16, 0, 2⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q6 q241) rfl
     have q338 := Cash.Proof.mulL _ _ _ _ _ _ q336 q337 (@Cash.Proof.aj ℝ _ _ _)
     have q339 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 15⟩) (⟨16, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q10) rfl
     have q340 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨16, 0, 2⟩) (⟨4, 0, 2⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
     have q341 := Cash.Proof.mulL _ _ _ _ _ _ q339 q340 (@Cash.Proof.aj ℝ _ _ _)
     have q342 := Cash.Proof.mulL _ _ _ _ _ _ q338 q341 (@Cash.Proof.aj ℝ q6 q329 q157)
     have q347 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 2⟩) (⟨0, 4, 2⟩) (@Cash.Proof.epsR ℝ q6 q240) rfl
     have q348 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 3⟩) (⟨4, 0, 2⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q241) rfl
     have q349 := Cash.Proof.mulL _ _ _ _ _ _ q347 q348 (@Cash.Proof.aj ℝ _ _ _)
     have q350 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 15⟩) (⟨4, 0, 2⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q6 q10) rfl
     have q351 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
     have q352 := Cash.Proof.mulL _ _ _ _ _ _ q350 q351 (@Cash.Proof.aj ℝ _ _ _)
     let q353 := Cash.Proof.leaf ⟨0, 4, 2⟩ q240
     let q354 := Cash.Proof.leaf ⟨0, 1, 0⟩ q241
     have q355 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q353 q354) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 3⟩ q10) (Cash.Proof.leaf ⟨1, 0, 2⟩ q13))
     let q358 := Cash.Proof.node q63 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (Cash.Proof.leaf ⟨0, 4, 2⟩ q13))
     have q359 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q4 _ _ _ 1 q203) rfl
     have q360 := Cash.Proof.preR (HR.rad K) _ _ _ 1 (Cash.Proof.preR q12 _ _ _ 1 q203)
     have q361 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 2⟩) (⟨0, 4, 2⟩) q360 (@Eq.refl Bool true)
     have q362 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨4, 0, 2⟩ q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ q84) q213 q214 (Cash.Proof.node q213 q214) q359 q361 (@Cash.Proof.aj ℝ q6 q213 q214)
     have q363 := Cash.Proof.mulL _ _ _ _ _ _ q325 q362 (@Cash.Proof.ajs ℝ _ q157 _)
     have q371 := @Cash.Proof.cLeaf ℝ q6 q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q372 := Cash.Proof.both _ _ _ _ _ _ _ q51 q371 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q376 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q377 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 4, 2⟩) (⟨4, 0, 2⟩) rfl
     have q378 := Cash.Proof.both _ _ _ _ _ _ _ q376 q377 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q379 := Cash.Proof.both _ _ _ _ _ _ _ q222 q378 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     let q383 := Cash.Proof.node q60 q353
     let q384 := Cash.Proof.node q62 q354
     have q385 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q353 q60) (@Cash.Proof.ajs ℝ q6 q354 q62) (@Cash.Proof.aj ℝ q6 q383 q384)
     have q386 := @Cash.Proof.aLeaf ℝ q6 q10 (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (⟨0, 3, 3⟩) rfl
     have q387 := @Cash.Proof.aLeaf ℝ q6 q13 (⟨1, 0, 2⟩) (⟨0, 4, 2⟩) (⟨0, 1, 0⟩) rfl
     have q388 := Cash.Proof.both _ _ _ _ _ _ _ q386 q387 (@Cash.Proof.aj ℝ q6 q15 q16)
     have q389 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q383 q384) q18
     have q391 := @Cash.Proof.cLeaf ℝ q6 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q392 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have q393 := @Cash.Proof.left1 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q213 q60 Cash.Proof.z (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q391 q392
     have q394 := @Cash.Proof.cLeaf ℝ q6 q240 (⟨4, 0, 2⟩) (⟨0, 4, 2⟩) rfl
     have q395 := @Cash.Proof.both ℝ _ q315 q262 q60 q353 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q393 q394 q392
     have q396 := @Cash.Proof.cLeaf ℝ q6 q61 (⟨0, 4, 2⟩) (⟨4, 0, 2⟩) rfl
     have q397 := @Cash.Proof.cLeaf ℝ q6 q241 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q398 := @Cash.Proof.both ℝ _ q214 q263 q62 q354 Cash.Proof.z Cash.Proof.z Cash.Proof.z q396 q397 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q399 := @Cash.Proof.both ℝ _ q317 q318 q383 q384 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q395 q398 q392
     have q402 := fun (q1 : ¬(4 * HR.rad K / rexp w + 3 * q4) / q5 ≤ 4) => have q44 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q43 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q50 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q6
       (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q7 q17 q19) (Cash.L.negD _ _ 1 q49 (Cash.L.packD _ _ q44)) :); have q56 := (@Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node
       (Cash.Proof.leaf ⟨3, 0, 3⟩ q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ q13))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q55 q50) :); have q166 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl)
       (Cash.Proof.mulL _ _ _ _ _ _ q160 q163 q165) (Cash.L.negD _ _ _ q55 q50) :); have q181 := (fun (q156 : Cash.L.D q157 6) => have q178 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 0⟩) rfl) q177 q156 :);
       (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q164) q170 q171 q174 _ _ _ _ q178 q159 q166 q179 (@Eq.refl Bool true) :) :); have q185 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6
       (⟨3, 0, 3⟩) rfl) q184 (Cash.L.refute _ _ q181) :); have q190 := (fun (q98 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) 6) => Cash.L.Product.conflict _ _ _ q188 _ _ _ (Cash.L.refute _ _ q155) q98 q185 (@Eq.refl Bool true) :);
       have q192 := (fun (q92 : q8 ≤ 0) => have q97 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q96 q92 :); have q191 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q97) (Cash.L.negD _ _ _ q93 (Cash.L.refute _ _ q190)) :);
       (Cash.L.botD _ q191 :) :); have q197 := (fun (q90 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q84) 6) => have q196 := (fun (q193 : 0 < q5) => have q194 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _
       (@Cash.Proof.normAtom ℝ q6 q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q193 :); have q195 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q194) q90 :);
       (Cash.L.botD _ q195 :) :); (Or.elim q91 q192 q196 :) :); have q198 := (@Cash.L.weaken ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q84) 1 3 rfl (Cash.L.refute _ _ q197) :); have q200 := (fun (q83 : q5 = 0) =>
       have q89 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q88 q83 :); have q199 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q89) (Cash.L.negD _ _ _ q85 q198) :); (Cash.L.botD _ q199 :) :); have q210 := (fun (q81 : Cash.L.D
       (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q58)) 3) => have q209 := (fun (q201 : q5 * q8 = 1) => have q207 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q206 q201 :);
       have q208 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ _ q207) q81 :); (Cash.L.botD _ q208 :) :); (Or.elim (And.right (And.right q82)) q200 q209 :) :); have q229 := (fun (q57 : Cash.L.D q66 3) => have q227 := (Cash.L.posScaleD _ _ _ 3
       (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 3⟩) rfl) q219 (Cash.L.negD _ _ _ q226 q57) :); (Cash.L.Product.conflict _ _ _ q80 _ _ _ (@Cash.L.topD ℝ q6 q78) (Cash.L.refute _ _ q210) q227 rfl :) :);
       have q230 := (@Cash.L.unpackD ℝ q6 q66 Cash.Proof.Kind.eq (Cash.L.refute _ _ q229) :); have q238 := (Cash.Proof.heqMul _ _ _ q230 (Cash.Proof.mulL _ _ _ _ _ _ q233 q236 q237) :); have q256 := (fun (q239 : Cash.L.D q243 6) =>
       Cash.L.Product.conflict _ _ _ q249 _ _ 5 (Cash.L.refute _ _ q140) q50 (Cash.L.negD _ _ _ q254 q239) rfl :); have q257 := (@Cash.L.unpackD ℝ q6 q243 Cash.Proof.Kind.gt (Cash.L.refute _ _ q256) :);
       have q265 := (Cash.Proof.hmul _ _ _ _ _ q257 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q261 q258 q264) :); have q266 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q238 q265
       (@Cash.Proof.both ℝ _ _ _ _ q64 _ _ _ (@Cash.Proof.both ℝ _ q213 q214 q262 q263 _ _ _ (@Cash.Proof.aj ℝ _ q213 q262) (@Cash.Proof.aj ℝ _ q214 q263) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left0 ℝ _ _ _ q64 _ _
       (@Cash.Proof.cLeaf ℝ _ q31 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q321 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q266 q312 q320 :); have q345 := (fun (q322 : Cash.L.D
       (Cash.Proof.node q242 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 15⟩ q10) (Cash.Proof.leaf ⟨0, 1, 3⟩ q13))) 1) => have q343 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q6 (⟨16, 0, 2⟩) rfl) q342 (Cash.L.negD _ _ _ q335 q322) :);
       (Cash.L.Product.conflict _ _ _ q330 5 _ _ (Cash.L.packD _ _ q331) (Cash.L.refute _ _ q181) q343 rfl :) :); have q346 := (@Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q240) (Cash.Proof.leaf
       ⟨0, 3, 3⟩ q241)) (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 15⟩ q10) (Cash.Proof.leaf ⟨1, 0, 3⟩ q13))) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q335 (Cash.L.refute _ _ q345)) :); have q356 := (Cash.Proof.hmul _ _ _ _ _ q346
       (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q349 q352 q355) :); have q368 := (fun (q365 : q5 = 0) => have q366 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q5 _ _ _
       (@Cash.Proof.normZero ℝ q6) q86 q87) q365 :); have q367 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q366) (Cash.L.negD _ _ _ q85 q198) :); (Cash.L.botD _ q367 :) :); have q375 := (fun (q364 : Cash.L.D (Cash.Proof.node
       (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q84)) 1) => have q374 := (fun (q369 : 1 ≤ q5) => have q370 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _
       (@Cash.Proof.normAtom ℝ q6 q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q51) (@Cash.Proof.ajs ℝ _ _ _)) q369 :); have q373 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q370) (Cash.L.negD _ _ _ q372 q364) :);
       (Cash.L.botD _ q373 :) :); (Or.elim (Cash.L.Rules.natGap t.L) q368 q374 :) :); have q381 := (fun (q357 : Cash.L.D q358 2) => Cash.L.Product.conflict _ _ _ q363 _ _ 1 (Cash.L.refute _ _ q375) (Cash.L.refute _ _ q181)
       (Cash.L.negD _ _ _ q379 q357) rfl :); have q382 := (@Cash.L.unpackD ℝ q6 q358 Cash.Proof.Kind.ge (Cash.L.refute _ _ q381) :); have q390 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q356 q382
       (Cash.Proof.both _ _ _ _ _ _ _ q385 q388 q389) :); have q400 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q321 q390 (Cash.Proof.right0 _ _ _ _ _ q399 q19) :);
       have q401 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q56 q400 (@Cash.Proof.both ℝ _ _ _ _ q18 _ _ _ q109 (@Cash.Proof.both ℝ _ _ _ q15 q16 _ _ _ (@Cash.Proof.cLeaf ℝ _ q10 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q13 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q401 :)
     exact Classical.byContradiction q402)
  have h : t.fuel K w' - t.fuel K w ≤ d := by rw [fuel_sub]; (set_option backward.isDefEq.respectTransparency false in
                                                              let q2 : ℝ := Nat.cast t.L
                                                              let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                              let q4 := Cash.Proof.pre w 1 Cash.Proof.eps
                                                              have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              let q6 := Cash.Proof.pre w' 1 Cash.Proof.eps
                                                              have q7 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q8 := Cash.Proof.both _ _ _ _ _ _ _ q5 q7 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                              let q10 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                                              let q11 := Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps
                                                              have q12 := Cash.Proof.preL w _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q11)
                                                              have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                                                              have q14 := Cash.Proof.preL w' _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q11)
                                                              have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q14 rfl
                                                              have q16 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 q11)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w' 1 q11))
                                                              have q18 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 q2))
                                                              let q24 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                              have q25 := @Cash.Proof.cLeaf ℝ q3 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q25
                                                              have q27 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
                                                              have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q26 q27
                                                              have q32 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                                              have q33 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q33
                                                              have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.m)) q34 (@Cash.Proof.ajs ℝ _ _ _)
                                                              have q36 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q35 (And.left (mL t))
                                                              have q37 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q38 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q39 := Cash.Proof.both _ _ _ _ _ _ _ q37 q38 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                              have q40 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q41 := Cash.Proof.both _ _ _ _ _ _ _ q33 q40 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                              have q42 := Cash.L.negD _ _ 6 q41 (Cash.L.negD _ _ 5 q39 (Cash.L.packD _ _ q36))
                                                              have q44 := fun (q31 : Cash.L.D (K := ℝ) (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (Nat.cast t.m) (nat_lit 1) Cash.Proof.eps))
                                                                (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q31 q32 q42 (@Cash.L.topD ℝ _ _) rfl
                                                              have q45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.m)) q38) (@Cash.Proof.ajs ℝ _ _ _)) (Lm t)
                                                              have q46 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q40 q25 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q45)
                                                              have q47 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps))
                                                              have q48 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normAtom ℝ q3 (log q2))
                                                              have q49 := @Cash.Proof.cLeaf ℝ q3 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q50 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps))
                                                              have q51 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q52 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                                (Nat.cast t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                                              have q53 := @Cash.L.topD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                                (Nat.cast t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)))
                                                              have q55 := fun (q30 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q47 q48 (Cash.Proof.left1 _ _ _ _ _ q49 q50)
                                                                (Cash.Proof.left1 _ _ _ _ _ q51 q52) _ _ 6 _ (Cash.L.refute _ _ q44) q30 q46 q53 (@Eq.refl Bool true)
                                                              have q57 := fun (q23 : q2 ≤ 0) => have q29 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 q23 :); have q56 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q29)
                                                                (Cash.L.negD _ _ _ q25 (Cash.L.refute _ _ q55)) :); (Cash.L.botD _ q56 :)
                                                              have q58 := fun (q17 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) 6) => have q22 := (fun (q19 : 0 < q2⁻¹) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                                                (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q3 Cash.Proof.z))
                                                                (@Cash.Proof.azr ℝ _ _)) q19 :); have q21 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q20) q17 :); (Cash.L.botD _ q21 :) :); (Or.elim (And.left q18) q22 q57 :)
                                                              let q60 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w' 1 q11)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w 1 q11))
                                                              let q62 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q4) (Cash.Proof.leaf ⟨1, 0, 0⟩ q6))) 1 Cash.Proof.eps
                                                              let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
                                                              let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 q24)
                                                              let q65 := Cash.Proof.pre (Cash.L.Lg q64) 1 Cash.Proof.eps
                                                              let q66 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
                                                              let q67 := Cash.Proof.node q63 q66
                                                              have q69 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q24)
                                                              have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
                                                              let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)
                                                              have q79 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 w) q5
                                                              have q80 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                              have q81 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 w') q79 q80
                                                              have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q12 rfl
                                                              have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                                              have q84 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w 1 q11)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w' 1 q11))
                                                              have q85 := Cash.Proof.normMul _ _ _ _ _ q81 (@Cash.Proof.normAtom ℝ q3 (q2⁻¹)) (Cash.Proof.mulL _ _ _ _ _ _ q82 q83 q84)
                                                              have q86 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (w' - w) q2) q85
                                                              have q87 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre d 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q88 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 d) q87
                                                              have q89 := Cash.Proof.normSub _ _ _ _ _ q86 q88 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                              have q92 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre d 1 q24) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q93 := Cash.Proof.both _ _ _ _ _ _ _ q7 q92 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                              have q94 := Cash.Proof.both _ _ _ _ _ _ _ q5 q93 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                              have q95 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q4) (Cash.Proof.leaf ⟨1, 0, 0⟩ q6))
                                                              have q96 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4) (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                                              have q97 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre d 1 q24) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q98 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                                              have q99 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q97 q98) q96
                                                              have q100 := @Cash.Proof.cLeaf ℝ q3 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q101 := Cash.Proof.left1 _ _ _ _ _ q100 (@Cash.Proof.azr ℝ q3 q63)
                                                              have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q62) rfl
                                                              have q106 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q65) rfl
                                                              have q107 := Cash.Proof.mulL _ _ _ _ _ _ q105 q106 (@Cash.Proof.aj ℝ _ _ _)
                                                              let q109 := Cash.Proof.pre (Cash.L.Lg q72) 1 Cash.Proof.eps
                                                              let q110 := Cash.Proof.leaf ⟨1, 0, 0⟩ q109
                                                              let q111 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)
                                                              let q112 := Cash.Proof.node (Cash.Proof.node q110 q66) q111
                                                              have q113 := @Cash.Proof.cLeaf ℝ q3 q109 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q114 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65)
                                                              have q115 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65)
                                                              have q116 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q113 q114) q51 q115
                                                              have q117 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q48 (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q72) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q64) q70
                                                                (@Cash.Proof.ajs ℝ q3 q111 q110) q116
                                                              have q124 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q125 := @Cash.Proof.cLeaf ℝ q3 q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q126 := Cash.Proof.both _ _ _ _ _ _ _ q125 q100 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                              have q127 := Cash.Proof.both _ _ _ _ _ _ _ q126 q124 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                              have q131 := @Cash.Proof.cLeaf ℝ q3 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q132 := Cash.Proof.right1 _ _ _ _ _ q131 (@Cash.Proof.azr ℝ q3 q110)
                                                              have q133 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q62) q110
                                                              have q134 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q62) q110) q111
                                                              have q135 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q132 q133) q134
                                                              have q137 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (log q2)) q124
                                                              have q138 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q139 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (log q2⁻¹)) q138
                                                              have q140 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))
                                                              have q141 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q137 q139 q140) (And.right (And.right (Cash.L.Rules.inv q2)))
                                                              have q142 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q143 := Cash.Proof.both _ _ _ _ _ _ _ q51 q142 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                              let q144 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)
                                                              have q145 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q111 q144) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q143 (Cash.L.packD _ _ q141))
                                                              have q146 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)
                                                              have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q146 rfl
                                                              have q148 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)
                                                              have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q148 rfl
                                                              have q150 := Cash.Proof.heqMul _ _ _ q145 (Cash.Proof.mulL _ _ _ _ _ _ q147 q149 q140)
                                                              let q152 := Cash.Proof.pre (Cash.L.Lg q60) 1 Cash.Proof.eps
                                                              let q153 := Cash.Proof.leaf ⟨0, 1, 0⟩ q152
                                                              let q154 := Cash.Proof.node q63 (Cash.Proof.node q144 q153)
                                                              have q155 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q2 q2 _ _ (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normAtom ℝ q3 (q2⁻¹)))
                                                                (@Cash.Proof.normAtom ℝ q3 (log q2⁻¹))
                                                              have q156 := @Cash.Proof.cLeaf ℝ q3 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q157 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q152)
                                                              have q158 := Cash.Proof.both _ _ _ _ _ _ _ q156 (Cash.Proof.left0 _ _ _ _ _ q142 q157) q157
                                                              have q159 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q95 q155 (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q60) (Cash.Proof.mulL _ _ _ _ _ _ q82 q83 q84)
                                                                (@Cash.Proof.aj ℝ q3 q63 q144) q158
                                                              have q160 := @Cash.Proof.cLeaf ℝ q3 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q161 := @Cash.Proof.cLeaf ℝ q3 q152 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q162 := Cash.Proof.both _ _ _ _ _ _ _ q138 q161 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                              have q163 := Cash.Proof.both _ _ _ _ _ _ _ q160 q162 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                              have q167 := Cash.Proof.right0 _ _ _ _ _ q142 (@Cash.Proof.azl ℝ q3 q153)
                                                              have q168 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)) q153
                                                              have q169 := @Cash.Proof.aj ℝ q3 q63 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)) q153)
                                                              have q170 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q167 q168) q169
                                                              have q172 := Cash.Proof.both _ _ _ _ _ _ _ q125 q161 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                              have q174 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre d 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q175 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w 1 q11))
                                                              have q176 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w' 1 q11)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w 1 q11))
                                                              have q177 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q174 q175) q176
                                                              have q181 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre w' 1 q11) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q182 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre w 1 q11) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q183 := Cash.Proof.both _ _ _ _ _ _ _ q181 q182 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                              have q198 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normMul ℝ _ q2 d _ q72 q64 (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normAtom ℝ q3 d) q70)
                                                                (@Cash.Proof.normNeg ℝ _ _ _ q10 q81 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q4 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q6 _ _ (@Eq.refl Bool true))
                                                                (@Cash.Proof.azl ℝ q3 Cash.Proof.z))) (@Cash.Proof.right1 ℝ _ _ _ q64 _ _ (@Cash.Proof.ajs ℝ _ q64 _) (@Cash.Proof.aj ℝ _ _ _))
                                                              have q199 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q198 tax
                                                              have q203 := Cash.Proof.both _ _ _ _ _ _ _ q160 q100 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                              let q206 := Cash.Proof.node q110 q153
                                                              have q244 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q109) rfl
                                                              have q245 := Cash.Proof.mulL _ _ _ _ _ _ q244 q106 (@Cash.Proof.aj ℝ _ _ _)
                                                              have q246 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q109) (Cash.Proof.leaf ⟨1, 0, 0⟩ q65)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                                (log q2) 1 Cash.Proof.eps))
                                                              have q249 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q152) rfl
                                                              have q250 := Cash.Proof.mulL _ _ _ _ _ _ q149 q249 (@Cash.Proof.aj ℝ _ _ _)
                                                              have q251 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q62) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                ⟨1, 0, 0⟩ q152))
                                                              have q266 := fun (q1 : ¬(w' - w) / q2 ≤ d) => have q90 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q89 (Cash.Proof.negLE _ _ _ q1) :); have q256 := (fun
                                                                (q59 : Cash.L.D q60 3) => have q121 := (fun (q119 : Cash.L.D q10 4) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q13 q15 q16) _ _ 3 q119 (@Cash.L.topD ℝ _ _)
                                                                (@Cash.L.negD ℝ _ q60 _ 3 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                                (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) q59) rfl :); have q165 := (fun (q151 : Cash.L.D q154 3) => Cash.L.orClash _ _ _ _ q159 q59 (Cash.L.negD _ _ _ q163 q151) :);
                                                                have q166 := (@Cash.L.unpackD ℝ q3 q154 Cash.Proof.Kind.eq (Cash.L.refute _ _ q165) :); have q197 := (fun (q76 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                                (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) q64)) 4) => have q103 := (fun (q91 : Cash.L.D q67 3) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q95
                                                                (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q64) q99 q101 7 _ 4 _ (Cash.L.negD _ _ _ q8 (@Cash.L.topD ℝ q3 q10)) (@Cash.L.topD ℝ q3 q64) (Cash.L.negD _ _ _ q94 q76) q91
                                                                (@Eq.refl Bool true) :); have q104 := (@Cash.L.unpackD ℝ q3 q67 Cash.Proof.Kind.eq (Cash.L.refute _ _ q103) :); have q123 := (fun (q118 : Cash.L.D q64 4) =>
                                                                Cash.L.OrderBox.conflict _ _ _ _ _ _ q95 (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q64) q99 q101 3 _ 4 _ (Cash.L.negD _ _ _ q8 (Cash.L.refute _ _ q121)) q118
                                                                (Cash.L.negD _ _ _ q94 q76) (@Cash.L.topD ℝ q3 q67) rfl :); have q129 := (fun (q108 : Cash.L.D q112 3) => Cash.L.orClash _ _ _ _ q117 (Cash.L.refute _ _ q123)
                                                                (Cash.L.negD _ _ _ q127 q108) :); have q130 := (@Cash.L.unpackD ℝ q3 q112 Cash.Proof.Kind.eq (Cash.L.refute _ _ q129) :); have q136 := (Cash.Proof.hadd _ _ _ _ _
                                                                (Cash.Proof.heqMul _ _ _ q104 q107) q130 q135 :); have q171 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q136 (Cash.Proof.hadd _ _ _ _ _ q150 q166 q170)
                                                                (@Cash.Proof.both ℝ _ _ q111 q63 _ q110 q153 _ (@Cash.Proof.left0 ℝ _ _ q110 q63 _ q110 q156 (@Cash.Proof.azl ℝ _ q110)) (@Cash.Proof.right0 ℝ _ _ q153 q111 _ q153 q124
                                                                (@Cash.Proof.azl ℝ q3 q153)) (@Cash.Proof.aj ℝ _ q110 q153)) :); have q173 := (Cash.L.negD _ _ 4 q172 (Cash.L.packD _ Cash.Proof.Kind.eq q171) :); have q179 := (fun
                                                                (q78 : Cash.L.D q60 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q60) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q72) q177
                                                                (Cash.Proof.left0 _ _ _ _ _ q113 q157) _ _ 1 4 q78 (@Cash.L.topD ℝ q3 q72) (Cash.L.packD _ _ q90) q173 (@Eq.refl Bool true) :); have q180 := (Cash.L.intersect _ _ _
                                                                (Cash.L.refute _ _ q179) q59 :); have q185 := (fun (q77 : Cash.L.D q10 5) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q13 q15 q16) _ _ 2 q77
                                                                (Cash.L.refute _ _ q58) (Cash.L.negD _ _ _ q183 q180) rfl :); have q189 := (fun (q187 : Cash.L.D q72 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q60) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q72) q177 (Cash.Proof.left0 _ _ _ _ _ q113 q157) _ _ 1 4
                                                                (@Cash.L.topD ℝ q3 q60) q187 (Cash.L.packD _ _ q90) q173 rfl :); have q192 := (fun (q190 : Cash.L.D q72 4) => Cash.L.Product.conflict _ _ _ q70 _ _ _ (@Cash.L.topD ℝ _ _) q190
                                                                (Cash.L.refute _ _ q123) rfl :); have q193 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q189) (Cash.L.refute _ _ q192) :); have q195 := (fun (q186 : Cash.L.D q64 5) =>
                                                                Cash.L.Product.conflict _ _ _ q70 _ _ _ (Cash.L.refute _ _ q55) q193 q186 rfl :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ q95
                                                                (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q64) q99 q101 1 _ 4 _ (Cash.L.negD _ _ _ q8 (Cash.L.refute _ _ q185)) (Cash.L.refute _ _ q195) (Cash.L.negD _ _ _ q94 q76)
                                                                (@Cash.L.topD ℝ q3 q67) (@Eq.refl Bool true) :) :); have q200 := (Cash.L.intersect _ _ 5 (Cash.L.refute _ _ q197) (Cash.L.packD _ _ q199) :); have q224 := (fun
                                                                (q74 : Cash.L.D q10 2) => have q202 := (fun (q75 : Cash.L.D q67 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q95 (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q64) q99 q101 1 _ 2 _
                                                                (Cash.L.negD _ _ _ q8 q74) (@Cash.L.topD ℝ q3 q64) (Cash.L.negD _ _ _ q94 q200) q75 (@Eq.refl Bool true) :); have q204 := (@Cash.L.unpackD ℝ q3 (Cash.Proof.node
                                                                (Cash.Proof.leaf ⟨0, 1, 0⟩ q62) (Cash.Proof.leaf ⟨1, 0, 0⟩ q65)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q203 (Cash.L.refute _ _ q202)) :); have q210 := (fun
                                                                (q208 : Cash.L.D q64 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q95 (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q64) q99 q101 1 _ 2 _ (Cash.L.negD _ _ _ q8 q74) q208
                                                                (Cash.L.negD _ _ _ q94 q200) (@Cash.L.topD ℝ q3 q67) rfl :); have q212 := (fun (q207 : Cash.L.D q72 6) => Cash.L.Product.conflict _ _ _ q70 _ _ _ (Cash.L.refute _ _ q55) q207
                                                                (Cash.L.refute _ _ q210) rfl :); have q214 := (fun (q205 : Cash.L.D q206 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q60)
                                                                (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q72) q177 (Cash.Proof.left0 _ _ _ _ _ q113 q157) _ _ 1 6 (@Cash.L.topD ℝ q3 q60) (Cash.L.refute _ _ q212) (Cash.L.packD _ _ q90)
                                                                (@Cash.L.negD ℝ _ q206 _ 5 q172 q205) rfl :); have q215 := (@Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q109) (Cash.Proof.leaf
                                                                ⟨1, 0, 0⟩ q152)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q172 (Cash.L.refute _ _ q214)) :); have q217 := (@Cash.L.weaken ℝ _ q64 1 3 rfl (Cash.L.refute _ _ q210) :);
                                                                have q219 := (fun (q216 : Cash.L.D q112 3) => Cash.L.orClash _ _ _ _ q117 q217 (@Cash.L.negD ℝ _ q112 _ 3 q127 q216) :);
                                                                have q220 := (@Cash.L.unpackD ℝ q3 q112 Cash.Proof.Kind.eq (Cash.L.refute _ _ q219) :); have q221 := (Cash.Proof.hadd _ _ _ _ _ q215 q220
                                                                (@Cash.Proof.both ℝ _ _ _ _ q111 q66 _ _ (@Cash.Proof.right0 ℝ _ q110 q66 _ _ q66 q113 (@Cash.Proof.azl ℝ _ q66)) (@Cash.Proof.ajs ℝ _ _ q111) (@Cash.Proof.aj ℝ _ q66 _)) :);
                                                                have q222 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q221 (Cash.Proof.hadd _ _ _ _ _ q150 q166 q170) (@Cash.Proof.both ℝ _ q66 _ q63 _ q67 _ q67
                                                                (@Cash.Proof.ajs ℝ _ q66 q63) (@Cash.Proof.both ℝ _ q111 _ _ q153 _ _ _ q124 (@Cash.Proof.cLeaf ℝ _ q152 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z))
                                                                (@Cash.Proof.azr ℝ _ q67)) :); have q223 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q204 q222 (@Cash.Proof.both ℝ _ _ _ q63 q66 _ _ _ q156 q131
                                                                (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q223 :) :); have q225 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q224) (Cash.L.refute _ _ q121) :);
                                                                have q227 := (fun (q73 : Cash.L.D q60 5) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q13 q15 q16) _ _ 6 q225 (Cash.L.refute _ _ q58)
                                                                (@Cash.L.negD ℝ _ q60 _ 5 q183 q73) rfl :); have q229 := (fun (q71 : Cash.L.D q72 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q60)
                                                                (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q72) q177 (Cash.Proof.left0 _ _ _ _ _ q113 q157) _ _ 1 7 (Cash.L.refute _ _ q227) q71 (Cash.L.packD _ _ q90) (Cash.L.negD _ _ _ q172
                                                                (@Cash.L.topD ℝ q3 q206)) (@Eq.refl Bool true) :); have q231 := (fun (q68 : Cash.L.D q64 5) => Cash.L.Product.conflict _ _ _ q70 _ _ _ (Cash.L.refute _ _ q55)
                                                                (Cash.L.refute _ _ q229) q68 rfl :); have q233 := (fun (q61 : Cash.L.D q67 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q95
                                                                (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q64) q99 q101 7 _ 2 _ (Cash.L.negD _ _ _ q8 (@Cash.L.topD ℝ q3 q10)) (Cash.L.refute _ _ q231) (Cash.L.negD _ _ _ q94 q200) q61
                                                                (@Eq.refl Bool true) :); have q234 := (@Cash.L.unpackD ℝ q3 q67 Cash.Proof.Kind.gt (Cash.L.refute _ _ q233) :); have q237 := (fun (q235 : Cash.L.D q206 6) =>
                                                                Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q60) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q72) q177
                                                                (Cash.Proof.left0 _ _ _ _ _ q113 q157) _ _ 1 5 (Cash.L.refute _ _ q227) (@Cash.L.topD ℝ q3 q72) (Cash.L.packD _ _ q90) (@Cash.L.negD ℝ _ q206 _ 6 q172 q235) rfl :);
                                                                have q238 := (@Cash.L.unpackD ℝ q3 q206 Cash.Proof.Kind.gt (Cash.L.refute _ _ q237) :); have q240 := (@Cash.L.weaken ℝ _ q64 2 3 rfl (Cash.L.refute _ _ q231) :);
                                                                have q242 := (fun (q239 : Cash.L.D q112 3) => Cash.L.orClash _ _ _ _ q117 q240 (@Cash.L.negD ℝ _ q112 _ 3 q127 q239) :);
                                                                have q243 := (@Cash.L.unpackD ℝ q3 q112 Cash.Proof.Kind.eq (Cash.L.refute _ _ q242) :); have q247 := (Cash.Proof.heqMul _ _ _ q243
                                                                (Cash.Proof.mulL _ _ _ _ _ _ q245 q147 q246) :); have q248 := (Cash.Proof.hadd _ _ _ _ _ q238 q247 (@Cash.Proof.both ℝ _ q110 q153 _ _ _ _ _
                                                                (@Cash.Proof.right0 ℝ _ _ _ q110 _ _ q125 q114) (@Cash.Proof.ajs ℝ _ q153 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q252 := (Cash.Proof.heqMul _ _ _ q166
                                                                (Cash.Proof.mulL _ _ _ _ _ _ q105 q250 q251) :); have q253 := (Cash.Proof.hadd _ _ _ _ _ q145 q252 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q111 q144 _ _ _
                                                                (@Cash.Proof.right0 ℝ _ _ _ q144 _ _ q138 q157) (@Cash.Proof.aj ℝ _ q111 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                have q254 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q248 q253 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                                                (@Cash.Proof.both ℝ _ _ q153 q111 _ _ _ _ q51 q161 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) :);
                                                                have q255 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q234 q254 q203 :); (Cash.Proof.hfalse q255 :) :); have q258 := (fun (q9 : Cash.L.D q10 3) =>
                                                                Cash.L.Product.conflict _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q13 q15 q16) _ _ 4 q9 (Cash.L.refute _ _ q58) (Cash.L.negD _ _ _ q183 (Cash.L.refute _ _ q256)) rfl :);
                                                                have q262 := (fun (q260 : Cash.L.D q72 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q60)
                                                                (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q72) q177 (Cash.Proof.left0 _ _ _ _ _ q113 q157) _ _ 1 7 (Cash.L.refute _ _ q256) q260 (Cash.L.packD _ _ q90)
                                                                (Cash.L.negD _ _ _ q172 (@Cash.L.topD ℝ q3 q206)) rfl :); have q264 := (fun (q259 : Cash.L.D q64 5) => Cash.L.Product.conflict _ _ _ q70 _ _ _ (Cash.L.refute _ _ q55)
                                                                (Cash.L.refute _ _ q262) q259 rfl :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                                                                         (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                                                         (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) 4 _ 6 _ (Cash.L.negD _ _ _ q8
                                                                                                         (Cash.L.refute _ _ q258)) (Cash.L.refute _ _ q264) (@Cash.L.negD ℝ _ _ _ 5 q94 (Cash.L.packD _ _ q199)) (@Cash.L.topD ℝ q3 q67) rfl :)
                                                              exact Classical.byContradiction q266)
  unfold deficit
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 _ _ _ _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have q6 := fun (q1 : ¬fuel t K w' - Wing.e t x + (4 * HR.rad K / rexp w + 3 * rexp (w - w')) / Nat.cast t.L ≤ fuel t K w - Wing.e t x + d + 4) =>
     have q4 : ((fuel t K w - Wing.e t x + d + 4) : ℝ) < (fuel t K w' - Wing.e t x + (4 * HR.rad K / rexp w + 3 * rexp (w - w')) / Nat.cast t.L) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination h + q4 + b : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q6)

namespace Gap

omit [Spectrum.WAPI] [IsGalois ℚ K] in
theorem fuel : t.fuel K (t.L*v) ≤ s.low.fuel K v + rdLog K + 1 := by
  have h := (t.fuel_bounds (K := K) (t.L*v)).2
  rw [mul_div_cancel_left₀ _ (by (set_option backward.isDefEq.respectTransparency false in
                                  let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                  have q4 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                  have q5 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q5
                                  have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.m)) q6 (@Cash.Proof.ajs ℝ _ _ _)
                                  have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (And.left (mL t))
                                  have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                  have q12 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q13 := Cash.Proof.both _ _ _ _ _ _ _ q5 q12 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                  have q14 := Cash.L.negD _ _ 6 q13 (Cash.L.negD _ _ 5 q11 (Cash.L.packD _ _ q8))
                                  have q16 := fun (q2 : Cash.L.D (K := ℝ) (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (Nat.cast t.m) (nat_lit 1) Cash.Proof.eps)) (nat_lit 6)) =>
                                    Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                    (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q2 q4 q14 (@Cash.L.topD ℝ _ _) rfl
                                  have q17 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q18 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.L)) q18
                                  have q20 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps))
                                  have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q19 q20
                                  have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.L)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q3
                                    (Nat.cast t.m)) q10) (@Cash.Proof.ajs ℝ _ _ _)) (Lm t)
                                  have q24 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q12 q18 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q23)
                                  have q25 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps))
                                  have q26 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps))
                                  have q27 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps))
                                  have q28 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q29 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                  have q30 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q31 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                  have q33 := @Cash.L.topD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                    (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                                  have q35 := fun (q1 : @Not (@Ne ℝ (Nat.cast t.L) 0)) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q21 (Classical.byContradiction q1) :);
                                    (Cash.L.OrderBox.conflict _ _ _ _ _ _ q25 q26 (Cash.Proof.left1 _ _ _ _ _ q17 q27) (Cash.Proof.left0 _ _ _ _ _ q28 q29) _ 4 6 7 (Cash.L.refute _ _ q16) (Cash.L.negD _ _ 4 q17 (Cash.L.packD _ _ q22)) q24
                                       (Cash.L.negD _ _ _ q32 q33) (@Eq.refl Bool true) :)
                                  exact Classical.byContradiction q35))] at h
  have l := (s.low.fuel_bounds (K := K) v).1
  rw [show s.low.L = 1 from rfl,Nat.cast_one,div_one] at l
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q5 := fun (q1 : ¬Wing.fuel t K (Nat.cast t.L * v) ≤ Wing.fuel (Wing.low s) K v + rdLog K + 1) => have q2 : ((Wing.fuel (Wing.low s) K v + rdLog K + 1) : ℝ) < (Wing.fuel t K (Nat.cast t.L * v)) := ((not_le.mp q1) :);
     have q3 : (0 : ℝ) ≤ (rdLog K) := ((@rdLog_nonneg _ _ qi2) :); (lt_irrefl _ (by linear_combination h + q2 + (1 / 2) * q3 + l : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q5)

variable {lag fee : ℝ}
variable (g : Gap t s ε) (gate : Encoder.SeedGate P ι D) (d : 1 ≤ D)
    (budget : delay t D ε + rdLog K + 20 ≤ lag) (cap : 12*ε ≤ fee)
    (big : 4 * HR.rad K ≤ exp v)
include g gate d budget cap big

set_option maxHeartbeats 4000000 in
theorem match_lanes [Nonempty N]
    (fx : t.Fly ι (t.L*v) x.batch) (fz : s.low.Fly ι v z.batch) :
    ∃ h ∈ t.lot P ι (t.L*v), ∃ l ∈ s.low.lot P ι v, ∃ Δ,
      LP.Exchange lag fee (t.pair (t.L*v) x.batch) (s.low.pair v z.batch) h l Δ := by
  have pos : 0 ≤ v := by (set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1 qi2 _ _ _ _ _ _
                          let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                          let q4 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                          let q5 := Cash.Proof.leaf ⟨4, 0, 0⟩ q4
                          let q6 := Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps
                          let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                          let q8 := Cash.Proof.pre (rexp v) 1 Cash.Proof.eps
                          have q9 := @Cash.Proof.cLeaf ℝ q3 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q10 := Cash.Proof.left0 _ _ _ _ _ q9 (@Cash.Proof.azl ℝ q3 q5)
                          have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                          let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                          have q14 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q15 := Cash.Proof.left0 _ _ _ _ _ q14 (@Cash.Proof.azl ℝ q3 q13)
                          have q16 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                          have q17 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q18 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q19 := Cash.Proof.both _ _ _ _ _ _ _ q17 q18 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                          have q20 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q21 := Cash.Proof.both _ _ _ _ _ _ _ q14 q20 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                          have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q13 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q17) (@Cash.Proof.ajs ℝ _ q13 _))
                            (@HR.one_le_rad _ _ qi2)
                          have q23 := Cash.L.negD _ _ 6 q19 (Cash.L.negD _ _ 5 q21 (Cash.L.packD _ _ q22))
                          have q25 := fun (q12 : Cash.L.D q13 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q13) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q15
                            (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q12 q16 q23 (@Cash.L.topD ℝ _ _) rfl
                          have q26 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) q11 (Cash.L.refute _ _ q25)
                          have q27 := @Cash.Proof.cLeaf ℝ q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q28 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                          have q29 := Cash.Proof.both _ _ _ _ _ _ _ q27 q28 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                          have q30 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q4) rfl
                          have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 4) (@Cash.Proof.normAtom ℝ q3 (HR.rad K)) q30
                          have q32 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                          have q33 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 4, 0⟩ q4)
                          have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp v)) (Cash.Proof.normNeg _ _ _ q31 q32) q33
                          have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 big
                          have q37 := fun (q2 : Cash.L.D (Cash.Proof.node q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps))) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                            (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5) (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) q10 (@Cash.Proof.left1 ℝ _ q7 _ _ _ q7 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                            (@Cash.Proof.azr ℝ _ q7)) _ _ 6 _ q26 (@Cash.L.topD ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)) (Cash.L.negD _ _ 5 q29 (Cash.L.packD _ _ q35)) q2 rfl
                          have q38 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q39 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q40 := Cash.Proof.both _ _ _ _ _ _ _ q38 q39 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                          have q41 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps))) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q40
                            (Cash.L.refute _ _ q37))
                          have q42 := @Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                          have q43 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                          have q44 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q45 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                          have q46 := Cash.L.log2Upper _ _ q43 (Cash.Proof.left1 _ _ _ _ _ q44 q45)
                          have q47 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                          have q48 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                          have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q48 rfl
                          have q50 := Cash.Proof.mulL _ _ _ _ _ _ q47 q49 (@Cash.Proof.aj ℝ _ _ _)
                          have q51 := Cash.L.posScaleD _ _ _ 1 q42 q50 (Cash.L.packD _ _ q46)
                          have q52 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                            ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q51
                          have q53 := @Cash.Proof.hpos ℝ q3 (⟨2402265100367121, 0, 24999999⟩) rfl
                          have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2402265100367121, 0, 24999999⟩) (⟨2402265100367121, 0, 24999999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                          have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2402265100367121, 0, 24999999⟩) (⟨0, 138629436, 0⟩) q48 rfl
                          have q56 := Cash.Proof.mulL _ _ _ _ _ _ q54 q55 (@Cash.Proof.aj ℝ _ _ _)
                          let q58 := Cash.Proof.pre (Cash.L.Lg q13) 1 Cash.Proof.eps
                          let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
                          have q61 := fun (q57 : Cash.L.D q59 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q13) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q15 (@Cash.Proof.azr ℝ q3 q59) _ 1 5 _
                            (@Cash.L.topD ℝ q3 q13) q16 q23 q57 rfl
                          have q62 := @Cash.L.unpackD ℝ q3 q59 Cash.Proof.Kind.ge (Cash.L.refute _ _ q61)
                          let q64 := Cash.Proof.node q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q58) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                          have q65 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                          have q66 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q67 := Cash.L.assemble _ _ _ _ _ _ q43 q43 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q65 q66
                          have q68 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q59
                          have q69 := @Cash.Proof.cLeaf ℝ q3 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q70 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q71 := Cash.Proof.both _ _ _ _ _ _ _ q69 q70 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                          have q72 := Cash.Proof.left1 _ _ _ _ _ q71 (@Cash.Proof.azr ℝ q3 q7)
                          have q73 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q67 (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q13) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5) q30 q68 q72
                          have q74 := @Cash.L.weaken ℝ _ q13 1 3 rfl (Cash.L.refute _ _ q25)
                          have q75 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) q11 q74
                          have q76 := fun (q63 : Cash.L.D q64 3) => Cash.L.orClash _ _ _ _ q73 q75 q63
                          have q77 := @Cash.L.unpackD ℝ q3 q64 Cash.Proof.Kind.eq (Cash.L.refute _ _ q76)
                          have q78 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre v 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q79 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre v 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q80 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 v) q78
                          have q81 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps))
                          have q82 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q80 q81
                          have q86 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q87 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (log (rexp v))) q86
                          have q88 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps))
                          have q89 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 v) q87 q88
                          have q90 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q89 (And.right (Cash.L.Rules.exp v))
                          have q91 := @Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                          have q92 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                          have q93 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          have q94 := Cash.L.log2Lower _ _ q43 (Cash.Proof.left0 _ _ _ _ _ q92 q93)
                          have q95 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q96 := Cash.Proof.both _ _ _ _ _ _ _ q92 q95 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                          have q97 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                          have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q48 rfl
                          have q99 := Cash.Proof.mulL _ _ _ _ _ _ q97 q98 (@Cash.Proof.aj ℝ _ _ _)
                          have q100 := Cash.L.posScaleD _ _ _ 2 q91 q99 (Cash.L.negD _ _ 1 q96 (Cash.L.packD _ _ q94))
                          have q101 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                          have q102 := Cash.Proof.both _ _ _ _ _ _ _ q17 q101 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                          have q103 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                            ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q102 q100)
                          have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2402265100367121, 0, 24999999⟩) (⟨0, 2402265100367121, 24999999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                          have q105 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2402265100367121, 0, 24999999⟩) (⟨138629438, 0, 0⟩) q48 rfl
                          have q106 := Cash.Proof.mulL _ _ _ _ _ _ q104 q105 (@Cash.Proof.aj ℝ _ _ _)
                          have q107 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q90)) (Cash.Proof.hmul _ _ _ _ _ q103 q53 q106) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                            (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                          have q109 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨138629438, 0, 0⟩) (⟨138629436, 0, 0⟩) rfl
                          have q110 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨138629436, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                            ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          have q111 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q58) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨138629436, 0, 0⟩ (Cash.Proof.pre
                            (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                          have q112 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q109 q110) q111
                          have q113 := @Cash.Proof.aj ℝ q3 q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q58) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨138629436, 0, 0⟩
                            (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
                          have q114 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2402265100367121, 24999999⟩ Cash.Proof.eps) (Cash.Proof.node q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q58) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩
                            (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨138629436, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))))
                          have q115 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q112 q113) q114
                          have q117 := @Cash.Proof.cLeaf ℝ q3 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q118 := @Cash.Proof.azl ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨138629436, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                            ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                          have q119 := @Cash.Proof.aj ℝ q3 q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨138629436, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                            ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                          have q120 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q117 q118) q119
                          have q121 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2402265100367121, 24999999⟩ Cash.Proof.eps) (Cash.Proof.node q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps))
                            (Cash.Proof.leaf ⟨138629436, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
                          have q123 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2402265100367121, 0, 24999999⟩) (⟨0, 2402265100367121, 24999999⟩) rfl
                          have q124 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 138629436, 0⟩) (⟨138629436, 0, 0⟩) rfl
                          have q125 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps))
                          have q126 := @Cash.Proof.aj ℝ q3 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps))
                          have q127 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q124 q125) q126
                          have q128 := @Cash.Proof.azl ℝ q3 (Cash.Proof.node q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps)))
                          have q131 := fun (q1 : ¬0 ≤ v) => have q83 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q82 (Cash.Proof.negLE _ _ _ q1) :); have q84 := (Cash.L.negD _ _ 2 q78 (Cash.L.negD _ _ 1 q79 (Cash.L.packD _ _ q83)) :);
                            have q85 := (@Cash.L.unpackD ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps)) Cash.Proof.Kind.gt q84 :); have q108 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q85 q107
                            (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q79 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q116 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q77 q108 q115 :);
                            have q122 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q62 q116 (Cash.Proof.right1 _ _ _ _ _ q120 q121) :); have q129 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _
                            (Cash.Proof.hmul _ _ _ _ _ q52 q53 q56) q122 (Cash.Proof.both _ _ _ _ _ _ _ q123 q127 q128) :); have q130 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q41 q129 (@Cash.Proof.both ℝ _ _ _ q7 _ _ _ _
                            (@Cash.Proof.cLeaf ℝ _ q6 _ _ rfl) q86 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q130 :)
                          exact Classical.byContradiction q131)
  obtain ⟨f,cf,full,hf⟩ := full_cube P (N × Fin t.L) big
  obtain ⟨a⟩ := g.seed gate pos fz cf
  have inc := a.income g fz.cubic cf big full
  change _ ≤ t.eu K N * a.rig.y.H a.rig.Y + _ at inc
  obtain ⟨j⟩ := Swap.make x.desk x.inj a.rig
  obtain ⟨l,lo,lx,ld⟩ := a.recover g fz hf j default
  have nn := g.delay_nonneg d
  let u := t.L*v + t.L * delay t D ε
  have m : t.L*v ≤ u := by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @Cash.Rules.natNonneg ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t.L
                            have q6 := fun (q1 : ¬Nat.cast t.L * v ≤ u) => have q3 : (0 : ℝ) ≤ (Nat.cast t.L) := (q2 :); have q4 : ((Nat.cast t.L * v + Nat.cast t.L * delay t D ε) : ℝ) < (Nat.cast t.L * v) := ((not_le.mp q1) :);
                              (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr q3) (sub_nonneg.mpr nn)) + q4 : (0 : ℝ) < 0) :)
                            exact Classical.byContradiction q6)
  have fits : exp (t.L*v) + exp u ≤ exp (u+1) := by
    refine (add_le_add (exp_le_exp.mpr m) le_rfl).trans ?_
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := u + 1
     let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q5 := Cash.Proof.pre (rexp u) 1 Cash.Proof.eps
     let q6 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ q5)) 1 Cash.Proof.eps
     let q7 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
     have q8 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ q5)
     have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
     have q10 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q9 (@Cash.L.topD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5))
     have q11 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (And.left (Cash.L.Rules.exp q2))
     have q12 := @Cash.Proof.aLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q13 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp u)) (@Cash.Proof.normAtom ℝ q4 (rexp u)) q12
     have q14 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (rexp q2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp q2)) q14
     have q16 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp q2) 1 Cash.Proof.eps))
     have q18 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
     have q19 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (rexp q2) 1 Cash.Proof.eps)
     have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q19 rfl
     have q21 := Cash.Proof.mulL _ _ _ _ _ _ q18 q20 (@Cash.Proof.aj ℝ _ _ _)
     have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q19 rfl
     have q25 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp q2)) (@Cash.Proof.normAtom ℝ q4 (log (rexp q2)))
     have q26 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (rexp q2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q27 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q5)
     have q28 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp q2)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q29 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
     have q30 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q31 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp q2)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q32 := Cash.Proof.both _ _ _ _ _ _ _ q31 q30 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q36 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
     have q37 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     have q38 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q39 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
     have q40 := Cash.L.log2Upper _ _ q37 (Cash.Proof.left1 _ _ _ _ _ q38 q39)
     have q41 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q42 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q42 rfl
     have q44 := Cash.Proof.mulL _ _ _ _ _ _ q41 q43 (@Cash.Proof.aj ℝ _ _ _)
     have q45 := Cash.L.posScaleD _ _ _ 1 q36 q44 (Cash.L.packD _ _ q40)
     have q46 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q45
     have q47 := @Cash.Proof.hpos ℝ q4 (⟨1063470849632879, 0, 49999999⟩) rfl
     have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨1063470849632879, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨0, 30685282, 0⟩) q42 rfl
     have q50 := Cash.Proof.mulL _ _ _ _ _ _ q48 q49 (@Cash.Proof.aj ℝ _ _ _)
     have q51 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
     have q52 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
     have q53 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q54 := Cash.L.log2Lower _ _ q37 (Cash.Proof.left0 _ _ _ _ _ q52 q53)
     have q55 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q56 := Cash.Proof.both _ _ _ _ _ _ _ q52 q55 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q57 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q42 rfl
     have q59 := Cash.Proof.mulL _ _ _ _ _ _ q57 q58 (@Cash.Proof.aj ℝ _ _ _)
     have q60 := Cash.L.posScaleD _ _ _ 2 q51 q59 (Cash.L.negD _ _ 1 q56 (Cash.L.packD _ _ q54))
     have q61 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q62 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
     have q63 := Cash.Proof.both _ _ _ _ _ _ _ q61 q62 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q64 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q63 q60)
     have q65 := @Cash.Proof.hpos ℝ q4 (⟨1063470799632879, 0, 49999999⟩) rfl
     have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨0, 1063470799632879, 49999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q67 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨30685281, 0, 0⟩) q42 rfl
     have q68 := Cash.Proof.mulL _ _ _ _ _ _ q66 q67 (@Cash.Proof.aj ℝ _ _ _)
     have q69 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1063470849632879, 0, 49999999⟩) (⟨0, 1063470799632879, 49999999⟩) (⟨1, 0, 0⟩) rfl
     have q70 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 30685282, 0⟩) (⟨30685281, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q71 := Cash.Proof.both _ _ _ _ _ _ _ q69 q70 (@Cash.Proof.aj ℝ _ _ _)
     have q72 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q46 q47 q50) (Cash.Proof.hmul _ _ _ _ _ q64 q65 q68) q71
     let q74 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log
       (rexp u)) 1 Cash.Proof.eps)))
     have q75 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
     have q76 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp u)) (@Cash.Proof.normAtom ℝ q4 (log (rexp u)))
     have q77 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp u)) 1 Cash.Proof.eps))
     have q78 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp u)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q79 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
     have q80 := Cash.Proof.both _ _ _ _ _ _ _ q38 (Cash.Proof.left1 _ _ _ _ _ q78 q79) q29
     have q81 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q37 q76 q8 q75 q77 q80
     have q82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q83 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
     have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp u)) q82 q83
     have q85 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q84 (And.left (Cash.L.Rules.exp u))
     have q86 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q9 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q85))
     have q87 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp u)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q88 := Cash.Proof.both _ _ _ _ _ _ _ q30 q87 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q89 := Cash.Proof.both _ _ _ _ _ _ _ q55 q88 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q91 := fun (q73 : Cash.L.D q74 3) => Cash.L.orClash _ _ _ _ q81 q86 (Cash.L.negD _ _ _ q89 q73)
     have q92 := @Cash.L.unpackD ℝ q4 q74 Cash.Proof.Kind.eq (Cash.L.refute _ _ q91)
     have q93 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAdd ℝ _ u _ _ _ _ (@Cash.Proof.normAtom ℝ _ u) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _))
       (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp q2))) q31) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) (And.right (Cash.L.Rules.exp q2))
     have q94 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre u 1 Cash.Proof.eps)
     have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q94 rfl
     have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q97 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (log (rexp q2)) 1 Cash.Proof.eps)
     have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q97 (@Eq.refl Bool true)
     have q99 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp q2)) 1 Cash.Proof.eps))
     have q100 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp q2)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps))
     have q101 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q96 q98 q99) q95 q100
     have q102 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q93)) q101
     have q103 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ u _ _ _ _ (@Cash.Proof.normAtom ℝ _ u) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp u))) q87) (@Cash.Proof.aj ℝ _ _ _))
       (And.right (Cash.L.Rules.exp u))
     have q104 := Cash.Proof.hadd _ _ _ _ _ q102 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q103)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
       (@Cash.Proof.aj ℝ _ _ _))
     have q105 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q92 q104 (@Cash.Proof.both ℝ _ _ _ _ _ _ q7 _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.left1 ℝ _ q7 _ _ _ q7 q87 (@Cash.Proof.azr ℝ _ q7)) (@Cash.Proof.aj ℝ _ _ q7))
     have q106 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp q2)) 1 Cash.Proof.eps))
     have q107 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp q2)) 1 Cash.Proof.eps))
     have q108 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q61 q106) q38 q107
     have q109 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp q2)) 1 Cash.Proof.eps)) q7
     have q110 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q72 q105 (Cash.Proof.right0 _ _ _ _ _ q108 q109)
     have q112 := fun (q1 : ¬rexp u + rexp u ≤ rexp q2) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q15 q16) (Cash.Proof.negLE _ _ _ q1) :); have q22 := (Cash.L.posScaleD _ _ _ 1
       (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q21 (Cash.L.packD _ _ q17) :); have q24 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q9 q23 q16) q22 :); have q34 := (fun (q3 : Cash.L.D
       (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp q2)) 1 Cash.Proof.eps)) q7) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q8 q25 (Cash.Proof.left1 _ _ _ _ _ q26 q27)
       (Cash.Proof.left0 _ _ _ _ _ q28 q29) _ 1 _ 6 q10 (Cash.L.packD _ _ q11) q24 (Cash.L.negD _ _ _ q32 q3) (@Eq.refl Bool true) :); have q35 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log
       (rexp q2)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q32 (Cash.L.refute _ _ q34)) :); have q111 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q35 q110
       (@Cash.Proof.both ℝ _ _ _ _ q7 _ _ _ q28 (@Cash.Proof.cLeaf ℝ _ q6 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q111 :)
     exact Classical.byContradiction q112)
  obtain ⟨y,fy,ey,c⟩ := Wing.step fx j (a.bid g hf) a.tag a.cube fits g.pos
  rw [Fintype.sum_unique,zero_mul] at c
  have le : t.L*v ≤ u+1 := by (set_option backward.isDefEq.respectTransparency false in
                               have q5 := fun (q1 : ¬Nat.cast t.L * v ≤ u + 1) => have q2 : ((Nat.cast t.L * v) : ℝ) ≤ (Nat.cast t.L * v + Nat.cast t.L * delay t D ε) := (m :);
                                 have q3 : ((u + 1) : ℝ) < (Nat.cast t.L * v) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q2 + q3 : (0 : ℝ) < 0) :)
                               exact Classical.byContradiction q5)
  have tax : u+1 - t.L*v ≤ t.L * (delay t D ε + 1) := by (set_option backward.isDefEq.respectTransparency false in
                                                          have q6 := fun (q1 : ¬u + 1 - Nat.cast t.L * v ≤ Nat.cast t.L * (delay t D ε + 1)) =>
                                                            have q2 : ((Nat.cast t.L * (delay t D ε + 1)) : ℝ) < (u + 1 - Nat.cast t.L * v) := ((not_le.mp q1) :); have q3 : ((Nat.cast t.m) : ℝ) ≤ (Nat.cast t.L) := ((Lm t) :);
                                                            have q4 : (1 : ℝ) ≤ (Nat.cast t.m) := ((And.left (mL t)) :); (lt_irrefl _ (by linear_combination q2 + q3 + q4 : (0 : ℝ) < 0) :)
                                                          exact Classical.byContradiction q6)
  obtain ⟨h,hi,hx,hd⟩ := Wing.discount fy le tax
    (big.trans (exp_le_exp.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 : ℝ := Nat.cast t.L
                                    let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                    let q5 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                    let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                    let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps)
                                    have q8 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q9 := Cash.Proof.left0 _ _ _ _ _ q8 (@Cash.Proof.azl ℝ q4 q6)
                                    have q10 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                    have q13 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q13
                                    have q15 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                    have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q14 q15
                                    have q20 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q20
                                    have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast t.m)) q21 (@Cash.Proof.ajs ℝ _ _ _)
                                    have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (And.left (mL t))
                                    have q24 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q25 := Cash.Proof.both _ _ _ _ _ _ _ q8 q24 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                    have q26 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q27 := Cash.Proof.both _ _ _ _ _ _ _ q20 q26 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                    have q28 := Cash.L.negD _ _ 6 q27 (Cash.L.negD _ _ 5 q25 (Cash.L.packD _ _ q23))
                                    have q30 := fun (q19 : Cash.L.D (K := ℝ) (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (Nat.cast t.m) (nat_lit 1) Cash.Proof.eps)) (nat_lit 6)) =>
                                      Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q8 (@Cash.Proof.azl ℝ _ _))
                                      (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q19 q10 q28 (@Cash.L.topD ℝ _ _) rfl
                                    have q31 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ q6 _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast t.m)) q24)
                                      (@Cash.Proof.ajs ℝ _ q6 _)) (Lm t)
                                    have q32 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ q6 _ _ _ _ _ q26 q13 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (Cash.L.packD _ _ q31)
                                    have q33 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps))
                                    have q34 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q35 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps))
                                    have q36 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q37 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                    have q38 := @Cash.L.topD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                      (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps)))
                                    have q40 := fun (q18 : Cash.L.D q6 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q33 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) (Cash.Proof.left1 _ _ _ _ _ q34 q35)
                                      (Cash.Proof.left1 _ _ _ _ _ q36 q37) _ _ 6 _ (Cash.L.refute _ _ q30) q18 q32 q38 (@Eq.refl Bool true)
                                    have q41 := @Cash.L.weaken ℝ _ q6 1 3 rfl (Cash.L.refute _ _ q40)
                                    have q43 := fun (q12 : q2 = 0) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q16 q12 :); have q42 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q17) (Cash.L.negD _ _ _ q13 q41) :);
                                      (Cash.L.botD _ q42 :)
                                    have q48 := fun (q11 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)) 1) => have q47 := (fun (q44 : 1 ≤ q2) =>
                                      have q45 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ q6 _ _ (@Cash.Proof.normAtom ℝ q4 q2) q21 (@Cash.Proof.ajs ℝ _ q6 _)) q44 :); have q46 := (Cash.L.intersect _ 5 2
                                      (Cash.L.packD _ _ q45) (@Cash.L.negD ℝ _ _ _ 1 (@Cash.Proof.both ℝ _ _ _ _ q6 _ _ _ q20 q34 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) q11) :); (Cash.L.botD _ q46 :) :);
                                      (Or.elim (Cash.L.Rules.natGap t.L) q43 q47 :)
                                    have q49 := Cash.Proof.both _ _ _ _ _ _ _ q20 q34 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                    have q51 := fun (q3 : Cash.L.D q7 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q9
                                      (@Cash.Proof.azr ℝ q4 q7) _ 1 5 _ (@Cash.L.topD ℝ q4 q6) q10 (Cash.L.negD _ _ _ q49 (Cash.L.refute _ _ q48)) q3 rfl
                                    have q52 := @Cash.L.unpackD ℝ q4 q7 Cash.Proof.Kind.ge (Cash.L.refute _ _ q51)
                                    let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps)
                                    let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q54) 1 Cash.Proof.eps)
                                    let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre v 1 Cash.Proof.eps))
                                    let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q56) 1 Cash.Proof.eps)
                                    let q58 := Cash.Proof.node q55 q57
                                    have q59 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre v 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q60 := Cash.Proof.left0 _ _ _ _ _ q59 (@Cash.Proof.azl ℝ q4 q56)
                                    have q62 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre v 1 Cash.Proof.eps)
                                    have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q62) rfl
                                    have q66 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                    have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q66 (@Cash.Proof.azr ℝ q4 q6)
                                    have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q67 (@Cash.Rules.natNonneg ℝ q4 t.L)
                                    have q69 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                    have q70 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 v) q69 (@Cash.Proof.azr ℝ q4 q54)
                                    have q71 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q70 pos
                                    have q73 := fun (q65 : Cash.L.D q56 2) => Cash.L.Product.conflict _ _ _ q63 5 5 _ (Cash.L.packD _ _ q68) (Cash.L.packD _ _ q71) q65 rfl
                                    have q74 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 v) q63
                                    have q75 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 (Cash.Proof.pre v 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q76 := @Cash.Proof.aj ℝ q4 q54 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre v 1 Cash.Proof.eps)))
                                    have q77 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 v) (Cash.Proof.normNeg _ _ _ q74 q75) q76
                                    have q79 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre v 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q80 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 (Cash.Proof.pre v 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q81 := Cash.Proof.both _ _ _ _ _ _ _ q79 q80 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                    have q82 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q54) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q83 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q56) 1 Cash.Proof.eps))
                                    have q84 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q54) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q85 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q56) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q86 := Cash.Proof.both _ _ _ _ _ _ _ q84 q85 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                    let q95 := Cash.Proof.node q55 (Cash.Proof.node q57 q7)
                                    have q96 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q54) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q56) q63
                                      (@Cash.Proof.ajs ℝ q4 q7 q55) (@Cash.Proof.both ℝ _ _ _ q55 q7 _ _ _ q82 (@Cash.Proof.left1 ℝ _ _ _ q7 _ _ q36 (@Cash.Proof.azr ℝ _ _)) q83)
                                    have q98 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q99 := Cash.Proof.both _ _ _ _ _ _ _ q85 q98 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                    have q100 := Cash.Proof.both _ _ _ _ _ _ _ q84 q99 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                    have q104 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg q54) 1 Cash.Proof.eps)
                                    have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q104 (@Eq.refl Bool true)
                                    have q106 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg q56) 1 Cash.Proof.eps)
                                    have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q106 (@Eq.refl Bool true)
                                    have q108 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps)
                                    have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q108 (@Eq.refl Bool true)
                                    have q110 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q56) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps))
                                    have q111 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q54) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                      (Cash.L.Lg q56) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps)))
                                    have q112 := Cash.Proof.mulL _ _ _ _ _ _ q105 (Cash.Proof.mulL _ _ _ _ _ _ q107 q109 q110) q111
                                    have q115 := fun (q1 : ¬v ≤ q2 * v) => have q78 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q77 (Cash.Proof.negLE _ _ _ q1) :); have q88 := (fun (q64 : Cash.L.D q54 6) =>
                                      Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q56) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q54) q60 (Cash.Proof.left0 _ _ _ _ _ q82 q83) _ _ 2 7
                                      (Cash.L.refute _ _ q73) q64 (Cash.L.negD _ _ 1 q81 (Cash.L.packD _ _ q78)) (Cash.L.negD _ _ _ q86 (@Cash.L.topD ℝ q4 q58)) (@Eq.refl Bool true) :); have q90 := (fun (q61 : Cash.L.D q56 6) =>
                                      Cash.L.Product.conflict _ _ _ q63 _ _ _ (Cash.L.refute _ _ q40) (Cash.L.refute _ _ q88) q61 rfl :); have q92 := (fun (q53 : Cash.L.D q58 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                      (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q56) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q54) q60 (Cash.Proof.left0 _ _ _ _ _ q82 q83) _ _ 2 5 (Cash.L.refute _ _ q90) (@Cash.L.topD ℝ q4 q54)
                                      (Cash.L.negD _ _ 1 q81 (Cash.L.packD _ _ q78)) (Cash.L.negD _ _ _ q86 q53) (@Eq.refl Bool true) :); have q93 := (@Cash.L.unpackD ℝ q4 q58 Cash.Proof.Kind.gt (Cash.L.refute _ _ q92) :);
                                      have q97 := (@Cash.L.weaken ℝ _ q56 1 3 rfl (Cash.L.refute _ _ q90) :); have q102 := (fun (q94 : Cash.L.D q95 3) => Cash.L.orClash _ _ _ _ q96 q97 (Cash.L.negD _ _ _ q100 q94) :);
                                      have q103 := (@Cash.L.unpackD ℝ q4 q95 Cash.Proof.Kind.eq (Cash.L.refute _ _ q102) :); have q113 := (Cash.Proof.hadd _ _ _ _ _ q93 (Cash.Proof.heqMul _ _ _ q103 q112)
                                      (@Cash.Proof.both ℝ _ q55 q57 _ _ _ _ _ q84 (@Cash.Proof.right0 ℝ _ _ _ q57 _ _ q85 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :);
                                      have q114 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q52 q113 q98 :); (Cash.Proof.hfalse q114 :)
                                    exact Classical.byContradiction q115))))
  have p := t.gain_nonneg x a.rig
  unfold Wing.deficit at hd
  refine ⟨h,hi,l,lo,_,p,?_,?_,?_,?_⟩ <;> dsimp only [Wing.pair]
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 qi5 qi6 _ _ _ qi7
     have q2 := instNeZeroNatL t
     have q3 := @instNonemptyOfInhabited (Fin t.L) Fin.instInhabited
     have q4 := @instNonemptyProd _ _ qi7 q3
     have q5 := _root_.OAI.NumberTheory.RankCircuits.Sharp.Protocols.Gap.pos g
     have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 7)
     have q11 := fun (q1 : ¬h.x + l.x ≤ Wing.cost t (Batch.On.batch x) + Wing.cost (Wing.low s) (Batch.On.batch z) + fee * (1 + Wing.gain t x (Seeder.rig a))) => have q6 : (0 : ℝ) < ε := (q5 :);
       have q7 : ((Wing.cost t (Batch.On.batch x) + Wing.cost (Wing.low s) (Batch.On.batch z) + fee * (1 + Wing.gain t x (Seeder.rig a))) : ℝ) < (h.x + l.x) := ((not_le.mp q1) :);
       have q9 : ((Wing.q s + ε - Wing.q t) : ℝ) ≤ (9 * ε) := ((rate g) :); (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr p) (le_of_lt (sub_pos.mpr q6))) + (1 / 3) * (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg
                                                                                               (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr p))) (sub_nonneg.mpr cap)) + (1 / 3) * q7 + (1 / 3) * lx + (1 / 3) * c + (1 / 3) * (mul_nonneg
                                                                                               (sub_nonneg.mpr p) (sub_nonneg.mpr q9)) + (1 / 3) * hx : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q11)
  · unfold Wing.deficit
    have b : t.fuel K (t.L*v) ≤ s.low.fuel K v + rdLog K + 1 := fuel
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 qi5 qi6 _ _ _ qi7
     have q2 := instNeZeroNatL t
     have q3 := @instNonemptyOfInhabited (Fin t.L) Fin.instInhabited
     have q4 := @instNonemptyProd _ _ qi7 q3
     have q5 := @Wing.gain_lower _ _ qi2 _ _ _ _ qi4 _ Unit (N × Fin t.L → 𝓞 K) _ qi7 qi5 t x (Seeder.rig a)
     have q9 := fun (q1 : ¬h.d ≤ Wing.fuel (Wing.low s) K v - Wing.e (Wing.low s) (Batch.On.batch z) + lag) =>
       have q6 : ((Wing.eu t K N * Desk.H (Seeder.rig a).y (Seeder.rig a).Y) : ℝ) ≤ (Wing.e t (Batch.On.batch x) + Wing.gain t x (Seeder.rig a)) := (q5 :);
       have q7 : ((Wing.fuel (Wing.low s) K v - Wing.e (Wing.low s) (Batch.On.batch z) + lag) : ℝ) < h.d := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination (-(1)) * ey + q6 + hd + q7 + budget + b + inc : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q9)
  · unfold Wing.deficit
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 qi5 qi6 _ _ _ qi7
     have q5 := fun (q1 : ¬h.d ≤ Wing.fuel t K (Nat.cast t.L * v) - Wing.e t (Batch.On.batch x) - Wing.gain t x (Seeder.rig a) + lag) =>
       have q2 : ((Wing.fuel t K (Nat.cast t.L * v) - Wing.e t (Batch.On.batch x) - Wing.gain t x (Seeder.rig a) + lag) : ℝ) < h.d := ((not_le.mp q1) :); have q3 : (0 : ℝ) ≤ (rdLog K) := ((@rdLog_nonneg _ _ qi4) :);
       (lt_irrefl _ (by linear_combination hd + q2 + budget + (-(1)) * ey + q3 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q5)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 qi5 qi6 _ _ _ qi7
     have q2 := instNeZeroNatL t
     have q3 := @instNonemptyOfInhabited (Fin t.L) Fin.instInhabited
     have q4 := @instNonemptyProd _ _ qi7 q3
     have q9 := fun (q1 : ¬l.d ≤ Wing.deficit (Wing.low s) v (Batch.On.batch z) + Wing.gain t x (Seeder.rig a) + lag) => have q5 : (ε : ℝ) ≤ 1 := ((small g) :); have q6 : (0 : ℝ) ≤ (rdLog K) := ((@rdLog_nonneg _ _ qi4) :);
       have q7 : ((Wing.deficit (Wing.low s) v (Batch.On.batch z) + Wing.gain t x (Seeder.rig a) + lag) : ℝ) < l.d := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q5 + q6 + budget + q7 + nn + ld : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q9)

theorem exchange (w : ℝ) (hw : w = t.L*v)
    (h) (hy : h ∈ t.lot P ι w)
    (l) (ly : l ∈ s.low.lot P ι v) :
    ∃ h' ∈ t.lot P ι w, ∃ l' ∈ s.low.lot P ι v, ∃ Δ,
      LP.Exchange lag fee h l h' l' Δ := by
  subst w
  obtain ⟨x,fx,rfl⟩ := hy
  obtain ⟨z,fz,rfl⟩ := ly
  have cx := x.copy_spread (Equiv.prodComm z.I x.I)
  have cz := z.copy_spread (Equiv.prodAssoc z.I x.I (Fin t.L))
  obtain ⟨h,hi,l,lo,Δ,p,c,cp,sh,sl⟩ :=
    g.match_lanes gate d budget cap big (fx.copy cx) (fz.copy cz)
  refine ⟨h,hi,l,lo,Δ,p,?_,?_,?_,?_⟩
  · exact c.trans (add_le_add (add_le_add (t.copy cx).2.2 (s.low.copy cz).2.2) le_rfl)
  · simpa only [Wing.pair,Wing.deficit,(s.low.copy cz).1] using cp
  · simpa only [Wing.pair,Wing.deficit,(t.copy cx).1] using sh
  · simpa only [Wing.pair,Wing.deficit,(s.low.copy cz).1] using sl

end Gap

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
