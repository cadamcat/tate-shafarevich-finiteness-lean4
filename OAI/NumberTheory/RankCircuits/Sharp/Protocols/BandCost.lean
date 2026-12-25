-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Wings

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

/-- Edge is half a binary entropy cost. -/
theorem edge (b : Band) :
    b.edge ≤ b.mu * ((1 + log (1/(b.a*b.mu))) / 2) := by
  have e : b.a⁻¹ - b.b⁻¹ = b.mu := rfl
  have e₂ : log (1/(b.a*b.mu)) = log b.a⁻¹ - log b.mu := by (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := b.a * Band.mu b
                                                             let q3 := log (1 / q2)
                                                             let q4 := log b.a⁻¹ - log (Band.mu b)
                                                             let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                             let q7 := log q2
                                                             let q8 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (Band.mu b)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                               (log b.a) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q7 1 Cash.Proof.eps))
                                                             have q9 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Band.mu b) 1 Cash.Proof.eps)
                                                             have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL b.a _ _ _ 1 q9) rfl
                                                             have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 b.a) (@Cash.Proof.normAtom ℝ q6 (Band.mu b)) q10
                                                             have q12 := Cash.L.linkGiven _ _ _ q11 (@Cash.Proof.normAtom ℝ q6 q7)
                                                             have q13 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 b.a) (@Cash.Proof.normAtom ℝ q6 (log b.a))
                                                             have q14 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 (Band.mu b)) (@Cash.Proof.normAtom ℝ q6 (log (Band.mu b)))
                                                             have q15 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log
                                                               (Band.mu b)) 1 Cash.Proof.eps))
                                                             have q16 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log (Band.mu b)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q17 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                             let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 1 Cash.Proof.eps)
                                                             have q20 := Cash.Proof.left0 _ _ _ _ _ q18 (@Cash.Proof.azl ℝ q6 q19)
                                                             have q21 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q13 q14 q12 q10 q15 q20
                                                             let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b.a 1 (Cash.Proof.pre (Band.mu b) 1 Cash.Proof.eps))
                                                             have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                             have q25 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b.a 1 Cash.Proof.eps))
                                                             have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 b.a) q24 q25
                                                             have q27 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q26 (Band.pos b)
                                                             have q28 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Band.mu b) 1 Cash.Proof.eps))
                                                             have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Band.mu b)) q24 q28
                                                             have q30 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 (Band.mu_pos b)
                                                             have q32 := fun (q22 : Cash.L.D q23 6) => Cash.L.Product.conflict _ _ _ q10 1 1 _ (Cash.L.packD _ _ q27) (Cash.L.packD _ _ q30) q22 rfl
                                                             have q33 := @Cash.L.weaken ℝ _ q23 1 3 rfl (Cash.L.refute _ _ q32)
                                                             have q34 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log (Band.mu b)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q35 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q36 := Cash.Proof.both _ _ _ _ _ _ _ q34 q35 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                             have q37 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q7 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q38 := Cash.Proof.both _ _ _ _ _ _ _ q36 q37 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                             have q40 := fun (q5 : Cash.L.D q8 3) => Cash.L.orClash _ _ _ _ q21 q33 (Cash.L.negD _ _ _ q38 q5)
                                                             have q41 := @Cash.L.unpackD ℝ q6 q8 Cash.Proof.Kind.eq (Cash.L.refute _ _ q40)
                                                             have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log b.a)) q35
                                                             have q43 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log b.a⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log b.a⁻¹)) q43
                                                             have q45 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log b.a⁻¹) 1 Cash.Proof.eps))
                                                             have q46 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q42 q44 q45) (And.right (And.right (Cash.L.Rules.inv b.a)))
                                                             have q47 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log b.a⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q48 := Cash.Proof.both _ _ _ _ _ _ _ q17 q47 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                             have q49 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                               (log b.a⁻¹) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q48 (Cash.L.packD _ _ q46))
                                                             have q50 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps)
                                                             have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q50 rfl
                                                             have q52 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (log b.a⁻¹) 1 Cash.Proof.eps)
                                                             have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q52 rfl
                                                             have q54 := Cash.Proof.heqMul _ _ _ q49 (Cash.Proof.mulL _ _ _ _ _ _ q51 q53 q45)
                                                             have q55 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log b.a⁻¹) 1 Cash.Proof.eps))
                                                             have q56 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (Band.mu b)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                               (log b.a⁻¹) 1 Cash.Proof.eps))
                                                             have q57 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q35 q55) q56
                                                             have q58 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (Band.mu b)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                               (log b.a⁻¹) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q7 1 Cash.Proof.eps))
                                                             have q59 := Cash.Proof.hadd _ _ _ _ _ q41 q54 (Cash.Proof.left0 _ _ _ _ _ q57 q58)
                                                             have q60 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q7 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q7) q60
                                                             have q62 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q2⁻¹)) q62
                                                             have q64 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q7 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))
                                                             have q65 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q61 q63 q64) (And.right (And.right (Cash.L.Rules.inv q2)))
                                                             have q66 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q67 := Cash.Proof.both _ _ _ _ _ _ _ q66 q37 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                             have q68 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)) q19) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q67
                                                               (Cash.L.packD _ _ q65))
                                                             have q69 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)
                                                             have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 (@Eq.refl Bool true)
                                                             have q71 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (@Cash.Proof.normAtom ℝ q6 (q2⁻¹)) q70
                                                             have q72 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 1 q2) q71) (@Cash.Proof.normAtom ℝ q6 q3)
                                                             have q73 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q2 q2 q23 _ q11 q11 (@Cash.Proof.normAtom ℝ q6 (q2⁻¹))) (@Cash.Proof.normAtom ℝ q6 (log q2⁻¹))
                                                             have q74 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q75 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))
                                                             have q76 := Cash.L.linkSame _ _ _ _ q73 q72 (Cash.Proof.left1 _ _ _ _ _ q74 q75)
                                                             have q77 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)
                                                             have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q77 (@Eq.refl Bool true)
                                                             have q79 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre q3 1 Cash.Proof.eps)
                                                             have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q79 (@Eq.refl Bool true)
                                                             let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)
                                                             have q82 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)) q81
                                                             have q83 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q76)) (Cash.Proof.mulL _ _ _ _ _ _ q78 q80 q82)
                                                             have q84 := Cash.Proof.hadd _ _ _ _ _ q68 q83 (@Cash.Proof.right0 ℝ _ _ q81 _ q19 _ (@Cash.Proof.left0 ℝ _ _ q19 _ _ q19 q62 (@Cash.Proof.azl ℝ q6 q19))
                                                               (@Cash.Proof.aj ℝ _ q19 q81))
                                                             have q85 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q59 q84 (@Cash.Proof.left1 ℝ _ _ _ _ q81 _ (@Cash.Proof.right0 ℝ _ q19 q81 _ _ q81 q37
                                                               (@Cash.Proof.azl ℝ _ q81)) (@Cash.Proof.aj ℝ _ _ q81))
                                                             have q88 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (log b.a⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (log (Band.mu b))) q34)
                                                               (@Cash.Proof.ajs ℝ _ _ _)
                                                             have q89 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q90 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q89
                                                             have q91 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (Band.mu b)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                               (log b.a⁻¹) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                                             have q93 := fun (q87 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q88 q90 q91) q87
                                                             have q96 := fun (q94 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q3 q4 q81 _ _ (@Cash.Proof.normAtom ℝ q6 q3)
                                                               (@Cash.Proof.normNeg ℝ _ q4 _ _ q88 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q16 q43 (@Cash.Proof.azl ℝ q6 Cash.Proof.z))) (@Cash.Proof.ajs ℝ _ q81 _)) q94
                                                             have q100 := fun (q1 : ¬q3 = q4) => have q98 := (fun (q86 : Cash.L.D (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log
                                                               (Band.mu b)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log b.a⁻¹) 1 Cash.Proof.eps))) q81) 4) => Cash.L.orClash _ _ _ _ (Or.imp q93 q96
                                                               (Cash.Proof.neCases _ _ _ q1)) (@Cash.L.negD ℝ _ _ _ 5 (@Cash.Proof.both ℝ _ _ q81 _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q34 q47 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q89
                                                               (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.L.weaken ℝ _ _ 4 5 (@Eq.refl Bool true) q86)) (@Cash.L.weaken ℝ _ _ 4 6 (@Eq.refl Bool true) q86) :);
                                                               have q99 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ Cash.Proof.Kind.eq q85) (Cash.L.refute _ _ q98) :); (Cash.L.botD _ q99 :)
                                                             exact Classical.byContradiction q100)
  rw [e₂,Band.edge]
  have f : log b.a⁻¹ - log b.b⁻¹ ≤ b.a⁻¹ / b.b⁻¹ - 1 := by (set_option backward.isDefEq.respectTransparency false in
                                                            let q2 := b.a⁻¹
                                                            let q3 := b.b⁻¹
                                                            let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                            let q6 := q3⁻¹
                                                            let q7 := Cash.Proof.pre q2 1 (Cash.Proof.pre q6 1 Cash.Proof.eps)
                                                            let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                            let q9 := Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps
                                                            have q10 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q11 := Cash.Proof.left0 _ _ _ _ _ q10 (@Cash.Proof.azl ℝ q5 q8)
                                                            have q13 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q6 1 Cash.Proof.eps)
                                                            have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q13) rfl
                                                            have q16 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 b.a))
                                                            let q22 := Cash.Proof.pre b.a 1 Cash.Proof.eps
                                                            have q23 := @Cash.Proof.cLeaf ℝ q5 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 b.a) q23
                                                            have q25 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)
                                                            have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q24 q25
                                                            have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                            have q29 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22)
                                                            have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 b.a) q28 q29
                                                            have q31 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 (Band.pos b)
                                                            have q33 := fun (q21 : b.a ≤ 0) => have q27 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 q21 :); have q32 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q27)
                                                              (Cash.L.negD _ _ 1 q23 (Cash.L.packD _ _ q31)) :); (Cash.L.botD _ q32 :)
                                                            have q34 := fun (q15 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) 6) => have q20 := (fun (q17 : 0 < b.a⁻¹) =>
                                                              have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                              (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ q2)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q17 :);
                                                              have q19 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q18) q15 :); (Cash.L.botD _ q19 :) :); (Or.elim (And.left q16) q20 q33 :)
                                                            have q36 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q3))
                                                            have q42 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q42
                                                            have q44 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                                            have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q43 q44
                                                            have q48 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 b.b))
                                                            let q54 := Cash.Proof.pre b.b 1 Cash.Proof.eps
                                                            have q55 := @Cash.Proof.cLeaf ℝ q5 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 b.b) q55
                                                            have q57 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q54)
                                                            have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q56 q57
                                                            have q61 := @Cash.Proof.cLeaf ℝ q5 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q62 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q54)
                                                            have q63 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 b.b) q24 (@Cash.Proof.aj ℝ _ _ _)) (Band.lt b)
                                                            have q64 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 b.b) (@Cash.Proof.normAtom ℝ q5 (log b.b))
                                                            have q65 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 b.a) (@Cash.Proof.normAtom ℝ q5 (log b.a))
                                                            have q66 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q67 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log b.b) 1 Cash.Proof.eps))
                                                            have q68 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q69 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log b.b) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q70 := Cash.Proof.both _ _ _ _ _ _ _ q68 q69 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                            have q71 := @Cash.L.topD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                              (log b.b) 1 Cash.Proof.eps)))
                                                            have q73 := fun (q60 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q54) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q64 q65 (Cash.Proof.left1 _ _ _ _ _ q61 q62)
                                                              (Cash.Proof.left0 _ _ _ _ _ q66 q67) _ 1 1 7 q60 (Cash.L.packD _ _ q31) (Cash.L.packD _ _ q63) (Cash.L.negD _ _ _ q70 q71) (@Eq.refl Bool true)
                                                            have q75 := fun (q53 : b.b ≤ 0) => have q59 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q58 q53 :); have q74 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q59)
                                                              (Cash.L.negD _ _ _ q55 (Cash.L.refute _ _ q73)) :); (Cash.L.botD _ q74 :)
                                                            have q76 := fun (q47 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) 6) => have q52 := (fun (q49 : 0 < b.b⁻¹) =>
                                                              have q50 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                              (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q5 q3)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
                                                              (@Cash.Proof.azr ℝ _ _)) q49 :); have q51 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q50) q47 :); (Cash.L.botD _ q51 :) :); (Or.elim (And.left q48) q52 q75 :)
                                                            have q78 := fun (q41 : q3 ≤ 0) => have q46 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q45 q41 :); have q77 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q46)
                                                              (Cash.L.negD _ _ _ q42 (Cash.L.refute _ _ q76)) :); (Cash.L.botD _ q77 :)
                                                            have q79 := fun (q35 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps)) 6) => have q40 := (fun (q37 : 0 < q6) =>
                                                              have q38 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                              (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q37 :); have q39 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q38) q35 :);
                                                              (Cash.L.botD _ q39 :) :); (Or.elim (And.left q36) q40 q78 :)
                                                            have q81 := fun (q12 : Cash.L.D q8 6) => Cash.L.Product.conflict _ _ _ q14 _ _ _ (Cash.L.refute _ _ q34) (Cash.L.refute _ _ q79) q12 rfl
                                                            have q82 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q83 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q84 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q85 := Cash.Proof.both _ _ _ _ _ _ _ q83 q84 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                            have q86 := Cash.Proof.both _ _ _ _ _ _ _ q85 q82 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                            have q88 := fun (q4 : Cash.L.D (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)) 1) =>
                                                              Cash.L.tangentWeak _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q8) q11 (@Cash.Proof.left0 ℝ _ _ q8 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                              (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ q8)) (Cash.L.refute _ _ q81) (Cash.L.negD _ _ _ q86 q4)
                                                            let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                                            have q90 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q89) q8) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q86
                                                              (Cash.L.refute _ _ q88))
                                                            have q91 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q92 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q3)) q91
                                                            have q93 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q94 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q3⁻¹)) q93
                                                            have q95 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps))
                                                            have q96 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q92 q94 q95) (And.right (And.right (Cash.L.Rules.inv q3)))
                                                            have q97 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q98 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q99 := Cash.Proof.both _ _ _ _ _ _ _ q97 q98 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                            let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps)
                                                            have q101 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q100 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q99
                                                              (Cash.L.packD _ _ q96))
                                                            let q103 := Cash.Proof.node (Cash.Proof.node q100 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps))) q89
                                                            have q104 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 (log q2))
                                                            have q105 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q3 q3 _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ _ q6))
                                                              (@Cash.Proof.normAtom ℝ q5 (log q3⁻¹))
                                                            have q106 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)) q100
                                                            have q107 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q108 := Cash.Proof.both _ _ _ _ _ _ _ q97 q107 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                            have q109 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                                                            have q110 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q104 q105 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q8) q14 q106 (Cash.Proof.left0 _ _ _ _ _ q108 q109)
                                                            have q111 := @Cash.L.weaken ℝ _ q8 1 3 rfl (Cash.L.refute _ _ q81)
                                                            have q112 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q113 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q114 := Cash.Proof.both _ _ _ _ _ _ _ q93 q113 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                            have q115 := Cash.Proof.both _ _ _ _ _ _ _ q114 q112 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                            have q117 := fun (q102 : Cash.L.D q103 3) => Cash.L.orClash _ _ _ _ q110 q111 (Cash.L.negD _ _ _ q115 q102)
                                                            have q118 := @Cash.L.unpackD ℝ q5 q103 Cash.Proof.Kind.eq (Cash.L.refute _ _ q117)
                                                            have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
                                                            have q120 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps)
                                                            have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q120 rfl
                                                            have q122 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)
                                                            have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q122 rfl
                                                            have q124 := Cash.Proof.mulL _ _ _ _ _ _ q121 q123 (@Cash.Proof.aj ℝ _ _ _)
                                                            have q125 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                              (log q2) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                                                            have q126 := Cash.Proof.heqMul _ _ _ q118 (Cash.Proof.mulL _ _ _ _ _ _ q124 q119 q125)
                                                            have q127 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps))
                                                            have q128 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                                                            have q129 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q93 q127) q128
                                                            have q130 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                              (Cash.Proof.pre (log q3) 1 Cash.Proof.eps))
                                                            have q131 := Cash.Proof.hadd _ _ _ _ _ q101 q126 (Cash.Proof.left0 _ _ _ _ _ q129 q130)
                                                            have q132 := Eq.trans (@Cash.Rules.div_rule ℝ q5 q2 q3) (@Cash.Proof.normMul ℝ _ q2 q6 _ _ q8 (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ _ q6) q14)
                                                            have q133 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q83
                                                            have q134 := @Cash.Proof.ajs ℝ q5 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                            have q135 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q136 := Cash.Proof.both _ _ _ _ _ _ _ q10 q135 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                            have q137 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ q132 q133 q134) q136
                                                            have q138 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q2)) q92 (@Cash.Proof.aj ℝ _ _ _)) q137
                                                              (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                            have q142 := fun (q1 : ¬log q2 - log q3 ≤ q2 / q3 - 1) => have q139 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q138 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                              have q140 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q131 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q139)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _
                                                              (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q107 q109) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q91 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                              have q141 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q90 q140 (@Cash.Proof.both ℝ _ _ q8 _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q89 _ _ _ _ _ q10 q112
                                                              (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q135 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q141 :)
                                                            exact Classical.byContradiction q142)
  have g : b.b⁻¹ * (log b.a⁻¹ - log b.b⁻¹) ≤ b.mu := by
    rw [←e]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := b.b⁻¹
     let q3 := b.a⁻¹
     let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q6 := q2⁻¹
     let q7 := Cash.Proof.pre q6 1 Cash.Proof.eps
     let q8 := Cash.Proof.pre q2 1 q7
     let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 q8)
     let q10 := Cash.Proof.pre q3 1 Cash.Proof.eps
     let q11 := Cash.Proof.node q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
     have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q10) rfl
     have q13 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q8)
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q13 rfl
     have q15 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 q8))
     have q17 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q2))
     let q19 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q20 := @Cash.Proof.cLeaf ℝ q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q20
     have q22 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)
     have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q21 q22
     let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
     have q27 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 b.b))
     have q29 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q5 b.b) (@Cash.Proof.normAtom ℝ q5 b.b) (@Cash.Proof.normAtom ℝ q5 q2)
     have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q31 := Cash.Proof.normSub _ _ _ _ _ q29 q30 (@Cash.Proof.azr ℝ q5 q26)
     have q36 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre b.b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 b.b) q36
     have q38 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b.b 1 Cash.Proof.eps))
     have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q37 q38
     let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b.b 1 Cash.Proof.eps)
     let q43 := Cash.Proof.pre b.a 1 Cash.Proof.eps
     have q44 := @Cash.Proof.cLeaf ℝ q5 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q45 := Cash.Proof.left1 _ _ _ _ _ q44 (@Cash.Proof.azr ℝ q5 q42)
     have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q47 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q43)
     have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 b.a) q46 q47
     have q49 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q48 (Band.pos b)
     have q50 := @Cash.Proof.cLeaf ℝ q5 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 b.a) q50
     have q52 := @Cash.Proof.aj ℝ q5 q42 (Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
     have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 b.b) q51 q52
     have q54 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q53 (Band.lt b)
     have q55 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 b.b) (@Cash.Proof.normAtom ℝ q5 (log b.b))
     have q56 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 b.a) (@Cash.Proof.normAtom ℝ q5 (log b.a))
     let q57 := Cash.Proof.pre (log b.a) 1 Cash.Proof.eps
     have q58 := @Cash.Proof.cLeaf ℝ q5 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q59 := Cash.Proof.pre (log b.b) 1 Cash.Proof.eps
     have q60 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q59)
     have q61 := @Cash.Proof.cLeaf ℝ q5 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q62 := @Cash.Proof.cLeaf ℝ q5 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q63 := Cash.Proof.both _ _ _ _ _ _ _ q61 q62 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q64 := @Cash.L.topD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q57) (Cash.Proof.leaf ⟨0, 1, 0⟩ q59))
     have q66 := fun (q41 : Cash.L.D q42 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q55 q56 q45 (Cash.Proof.left0 _ _ _ _ _ q58 q60) _ 1 1 7 q41 (Cash.L.packD _ _ q49) (Cash.L.packD _ _ q54) (Cash.L.negD _ _ _ q63 q64) (@Eq.refl Bool true)
     have q68 := fun (q35 : b.b ≤ 0) => have q40 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q39 q35 :); have q67 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q40) (Cash.L.negD _ _ _ q36 (Cash.L.refute _ _ q66)) :);
       (Cash.L.botD _ q67 :)
     have q69 := fun (q25 : Cash.L.D q26 6) => have q34 := (fun (q28 : 0 < b.b⁻¹) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 q28 :); have q33 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q32) q25 :);
       (Cash.L.botD _ q33 :) :); (Or.elim (And.left q27) q34 q68 :)
     have q70 := @Cash.L.weaken ℝ _ q26 1 3 rfl (Cash.L.refute _ _ q69)
     have q72 := fun (q18 : q2 = 0) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q23 q18 :); have q71 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q24) (Cash.L.negD _ _ _ q20 q70) :); (Cash.L.botD _ q71 :)
     have q74 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q7)
     have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
     have q76 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 q6) q75
     have q77 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q76 q77) (@Cash.Proof.aj ℝ _ _ _)
     have q82 := fun (q16 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)) 3) => have q81 := (fun (q73 : q2 * q6 = 1) =>
       have q79 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q78 q73 :); have q80 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ _ q79) q16 :); (Cash.L.botD _ q80 :) :); (Or.elim (And.right (And.right q17)) q72 q81 :)
     have q84 := fun (q4 : Cash.L.D q11 3) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q12 q14 q15) _ _ 3 (@Cash.L.topD ℝ _ _) (Cash.L.refute _ _ q82) (@Cash.L.negD ℝ _ q11 _ 3 (@Cash.Proof.both ℝ _ q9 _ _ _ _ _ _
       (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q10 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q4) rfl
     have q85 := @Cash.L.unpackD ℝ q5 q11 Cash.Proof.Kind.eq (Cash.L.refute _ _ q84)
     have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q10) rfl
     have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 (Cash.Proof.pre q3 1 q8)) (@Eq.refl Bool true)
     have q88 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 q8)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
     have q89 := Cash.Proof.heqMul _ _ _ q85 (Cash.Proof.mulL _ _ _ _ _ _ q87 q86 q88)
     have q90 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)
     have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q90) rfl
     let q92 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
     have q93 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q92)
     have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 rfl
     let q95 := Cash.Proof.pre q2 1 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)
     let q96 := Cash.Proof.pre q2 1 q92
     have q97 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q95) (Cash.Proof.leaf ⟨1, 0, 0⟩ q96)
     have q98 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q99 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q2)) q98
     let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ q92
     have q101 := @Cash.Proof.ajs ℝ q5 q100 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps))
     have q102 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q3)) q99 q101
     have q103 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q102 (Cash.Proof.mulR _ _ _ _ _ _ q91 q94 q97)
     have q104 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q21 (@Cash.Proof.aj ℝ _ _ _)
     have q105 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q106 := @Cash.Proof.cLeaf ℝ q5 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q107 := Cash.Proof.both _ _ _ _ _ _ _ q105 q106 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q108 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q96) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
     have q109 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q95) q26
     have q110 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ q96)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q95) q26)
     have q111 := Cash.Proof.normSub _ _ _ _ _ q103 (Cash.Proof.normNeg _ _ _ q104 q107) (Cash.Proof.both _ _ _ _ _ _ _ q108 q109 q110)
     have q113 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q114 := @Cash.Proof.cLeaf ℝ q5 q96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q115 := Cash.Proof.both _ _ _ _ _ _ _ q113 q114 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q116 := @Cash.Proof.cLeaf ℝ q5 q95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q117 := Cash.Proof.both _ _ _ _ _ _ _ q116 q20 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q118 := Cash.Proof.both _ _ _ _ _ _ _ q115 q117 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q119 := @Cash.Proof.cLeaf ℝ q5 q96 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q120 := Cash.Proof.both _ _ _ _ _ _ _ q105 q119 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q121 := @Cash.Proof.cLeaf ℝ q5 q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q122 := Cash.Proof.both _ _ _ _ _ _ _ q121 q106 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q123 := Cash.Proof.both _ _ _ _ _ _ _ q120 q122 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     let q127 := Cash.Proof.node (Cash.Proof.node q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q96)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q95) (Cash.Proof.leaf ⟨0, 1, 0⟩ q19))
     have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q19) rfl
     have q129 := Cash.Proof.mulR _ _ _ _ _ _ q128 q91 (@Cash.Proof.ajs ℝ _ q26 _)
     have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q74) rfl
     have q131 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 q8)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q96)
     have q132 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q95) q26) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 q8)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q96))
     have q133 := Cash.Proof.mulR _ _ _ _ _ _ q129 (Cash.Proof.mulR _ _ _ _ _ _ q130 q94 q131) q132
     have q134 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q135 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q2⁻¹)) q134
     have q136 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))
     have q137 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q99 q135 q136) (And.right (And.right (Cash.L.Rules.inv q2)))
     have q138 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q139 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q140 := Cash.Proof.both _ _ _ _ _ _ _ q138 q139 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     let q141 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)
     let q142 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)
     have q143 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q141 q142) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q140 (Cash.L.packD _ _ q137))
     let q145 := Cash.Proof.pre q3 1 q7
     let q146 := Cash.Proof.leaf ⟨1, 0, 0⟩ q145
     let q147 := Cash.Proof.pre (Cash.L.Lg q146) 1 Cash.Proof.eps
     have q148 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q149 := Cash.Proof.left0 _ _ _ _ _ q148 (@Cash.Proof.azl ℝ q5 q146)
     have q151 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q7)
     have q152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q151 rfl
     have q154 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 b.a))
     have q160 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
     have q161 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q51 q160
     have q164 := fun (q159 : b.a ≤ 0) => have q162 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q161 q159 :); have q163 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q162) (Cash.L.negD _ _ 1 q50 (Cash.L.packD _ _ q49)) :);
       (Cash.L.botD _ q163 :)
     have q165 := fun (q153 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) 6) => have q158 := (fun (q155 : 0 < b.a⁻¹) => have q156 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _
       (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 b.a) (@Cash.Proof.normAtom ℝ q5 b.a) (@Cash.Proof.normAtom ℝ q5 q3)) q30 (@Cash.Proof.azr ℝ _ _)) q155 :); have q157 := (Cash.L.intersect _ 1 _
       (Cash.L.packD _ _ q156) q153 :); (Cash.L.botD _ q157 :) :); (Or.elim (And.left q154) q158 q164 :)
     have q174 := fun (q171 : q2 ≤ 0) => have q172 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 q171 :); have q173 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q172) (Cash.L.negD _ _ _ q20 (Cash.L.refute _ _ q69)) :);
       (Cash.L.botD _ q173 :)
     have q175 := fun (q166 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) 6) => have q170 := (fun (q167 : 0 < q6) => have q168 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _
       (@Cash.Proof.normAtom ℝ q5 q6) q30 (@Cash.Proof.azr ℝ _ _)) q167 :); have q169 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q168) q166 :); (Cash.L.botD _ q169 :) :); (Or.elim (And.left q17) q170 q174 :)
     have q177 := fun (q150 : Cash.L.D q146 6) => Cash.L.Product.conflict _ _ _ q152 _ _ _ (Cash.L.refute _ _ q165) (Cash.L.refute _ _ q175) q150 rfl
     have q178 := Eq.trans (@Cash.Rules.div_rule ℝ q5 q3 q2) (@Cash.Proof.normMul ℝ _ q3 q6 _ _ q146 (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 q6) q152)
     have q179 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q180 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q179
     have q181 := @Cash.Proof.ajs ℝ q5 q146 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q182 := @Cash.Proof.cLeaf ℝ q5 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q183 := Cash.Proof.both _ _ _ _ _ _ _ q139 q182 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q184 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q142
     have q185 := @Cash.Proof.aj ℝ q5 q146 (Cash.Proof.leaf ⟨0, 1, 0⟩ q92)
     have q186 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q142) (Cash.Proof.node q146 (Cash.Proof.leaf ⟨0, 1, 0⟩ q92))
     have q187 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q178 q180 q181) (Cash.Proof.normNeg _ _ _ q102 q183) (Cash.Proof.both _ _ _ _ _ _ _ q184 q185 q186)
     have q188 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q187 f
     have q189 := Cash.Proof.both _ _ _ _ _ _ _ q148 q98 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q190 := @Cash.Proof.cLeaf ℝ q5 q145 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q191 := @Cash.Proof.cLeaf ℝ q5 q92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q192 := Cash.Proof.both _ _ _ _ _ _ _ q190 q191 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q193 := Cash.Proof.both _ _ _ _ _ _ _ q189 q192 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q194 := Cash.Proof.both _ _ _ _ _ _ _ q179 q139 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q195 := @Cash.Proof.cLeaf ℝ q5 q145 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q196 := Cash.Proof.both _ _ _ _ _ _ _ q195 q182 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q197 := Cash.Proof.both _ _ _ _ _ _ _ q194 q196 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q198 := Cash.L.negD _ _ 6 q197 (Cash.L.negD _ _ 5 q193 (Cash.L.packD _ _ q188))
     have q199 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q142) (Cash.Proof.node q146 (Cash.Proof.leaf ⟨0, 1, 0⟩ q92))) Cash.Proof.Kind.ge q198
     have q200 := @Cash.Proof.cLeaf ℝ q5 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q201 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log b.b)) q200
     have q202 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q59) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps))
     have q203 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q201 q99 q202) (And.right (And.right (Cash.L.Rules.inv b.b)))
     have q204 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ q142 _ _ _ _ q139 q62 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (Cash.L.packD _ _ q203)
     have q205 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q142 (Cash.Proof.leaf ⟨1, 0, 0⟩ q59)) Cash.Proof.Kind.eq q204
     have q206 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)
     have q207 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q206 rfl
     have q208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q59) rfl
     have q209 := Cash.Proof.mulL _ _ _ _ _ _ q207 q208 (@Cash.Proof.aj ℝ _ _ _)
     have q212 := fun (q210 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q57) (Cash.Proof.leaf ⟨0, 1, 0⟩ q59)) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q55 q56 q45 (Cash.Proof.left0 _ _ _ _ _ q58 q60) _ 1 1 6
       (@Cash.L.topD ℝ q5 q42) (Cash.L.packD _ _ q49) (Cash.L.packD _ _ q54) (@Cash.L.negD ℝ _ _ _ 5 q63 q210) rfl
     have q213 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) (Cash.Proof.leaf ⟨1, 0, 0⟩ q59)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q63 (Cash.L.refute _ _ q212))
     have q214 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q205 q209) q213 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q62 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q215 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (log b.a)) q61) (@Cash.Proof.normNeg ℝ _ _ q100 _ (@Cash.Proof.normAtom ℝ q5
       (log q3)) q182) (@Cash.Proof.aj ℝ _ _ _)) (And.right (And.right (Cash.L.Rules.inv b.a)))
     have q216 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ _ q100 _ _ _ q58 q191 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (Cash.L.packD _ _ q215)
     have q217 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q57) q100) Cash.Proof.Kind.eq q216
     have q218 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q214 q217 (@Cash.Proof.left1 ℝ _ _ _ _ q100 _ (@Cash.Proof.right0 ℝ _ _ q100 _ _ q100 q58 (@Cash.Proof.azl ℝ _ q100)) (@Cash.Proof.aj ℝ _ _ q100))
     have q219 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q199 q218 (@Cash.Proof.both ℝ _ _ _ _ q100 _ q146 _ (@Cash.Proof.left1 ℝ _ _ q142 _ _ _ q98 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.left1 ℝ _ q146 _ q100 _ q146 q191
       (@Cash.Proof.azr ℝ _ q146)) (@Cash.Proof.aj ℝ _ _ q146))
     have q220 := Cash.Proof.both _ _ _ _ _ _ _ q148 q190 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q221 := Cash.L.negD _ _ 1 q220 (Cash.L.packD _ Cash.Proof.Kind.gt q219)
     have q222 := Cash.Proof.both _ _ _ _ _ _ _ q179 q195 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q223 := Cash.L.negD _ _ _ q222 (Cash.L.weaken _ 2 3 rfl q221)
     have q224 := @Cash.Proof.cLeaf ℝ q5 q147 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q225 := Cash.Proof.both _ _ _ _ _ _ _ q179 q224 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q226 := Cash.Proof.both _ _ _ _ _ _ _ q225 q195 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q227 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q146
     have q228 := @Cash.Proof.cLeaf ℝ q5 q147 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q229 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q230 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q228 q229) q227
     have q232 := fun (q144 : Cash.L.D (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q147)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q145)) 5) => Cash.L.tangent _ _ _ _
       (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q146) q149 q230 (Cash.L.refute _ _ q177) q223 (Cash.L.negD _ _ _ q226 q144)
     let q233 := Cash.Proof.leaf ⟨0, 1, 0⟩ q147
     have q234 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q233) q146) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q226 (Cash.L.refute _ _ q232))
     have q235 := Cash.Proof.hadd _ _ _ _ _ q143 q234 (@Cash.Proof.right0 ℝ _ _ q146 _ _ _ (@Cash.Proof.right1 ℝ _ _ q233 _ _ _ (@Cash.Proof.aj ℝ _ _ q233) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q146))
     let q237 := Cash.Proof.node (Cash.Proof.node q141 q233) q100
     have q238 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q3 _ q100 (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 (log q3))) (@Cash.L.linkGiven ℝ _ _ _ _ q141 (@Cash.Proof.invOther ℝ _ q2 q2 q26 _
       (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 q6)) (@Cash.Proof.normAtom ℝ q5 (log q2⁻¹))) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q146) q152 (@Cash.Proof.ajs ℝ q5 q100 q141)
       (@Cash.Proof.both ℝ _ _ _ q141 q100 _ _ _ (@Cash.Proof.left0 ℝ _ _ _ q141 _ _ q138 (@Cash.Proof.azl ℝ _ _)) q191 (@Cash.Proof.azr ℝ _ _))
     have q239 := @Cash.L.weaken ℝ _ q146 1 3 rfl (Cash.L.refute _ _ q177)
     have q241 := fun (q236 : Cash.L.D q237 3) => Cash.L.orClash _ _ _ _ q238 q239 (@Cash.L.negD ℝ _ q237 _ 3 (@Cash.Proof.both ℝ _ _ q100 _ _ _ _ _ (@Cash.Proof.both ℝ _ q141 q233 _ _ _ _ _ q134 q228
       (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q182 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q236)
     have q242 := @Cash.L.unpackD ℝ q5 q237 Cash.Proof.Kind.eq (Cash.L.refute _ _ q241)
     have q243 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q92) rfl
     have q244 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)
     have q245 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q244 rfl
     have q246 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q147) rfl
     have q247 := Cash.Proof.mulL _ _ _ _ _ _ q245 q246 (@Cash.Proof.aj ℝ _ _ _)
     have q248 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q147)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q92)
     have q249 := Cash.Proof.heqMul _ _ _ q242 (Cash.Proof.mulL _ _ _ _ _ _ q247 q243 q248)
     have q250 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q233 _ _ q142 _ q142 (@Cash.Proof.left0 ℝ _ q141 q142 _ _ q142 q134 (@Cash.Proof.azl ℝ _ q142)) q228 (@Cash.Proof.azr ℝ _ q142)) q184
     have q251 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q235 q249 (Cash.Proof.both _ _ _ _ _ _ _ q250 q185 q186)
     have q252 := Cash.L.negD _ _ 1 q193 (Cash.L.packD _ Cash.Proof.Kind.gt q251)
     have q253 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 q8) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q254 := Cash.Proof.both _ _ _ _ _ _ _ q253 q119 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q255 := Cash.Proof.both _ _ _ _ _ _ _ q254 q122 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q257 := fun (q126 : Cash.L.D q127 6) => Cash.L.Product.conflict _ _ _ q133 _ 2 5 (Cash.L.refute _ _ q69) q252 (Cash.L.negD _ _ _ q255 q126) rfl
     have q258 := @Cash.L.unpackD ℝ q5 q127 Cash.Proof.Kind.gt (Cash.L.refute _ _ q257)
     have q259 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q9 _ _ _ q11 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q114 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ q9 _)) q117 (@Cash.Proof.azr ℝ q5 q11)
     have q261 := fun (q1 : ¬q2 * (log q3 - log q2) ≤ q3 - q2) => have q112 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q111 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q124 := (Cash.L.negD _ _ 2 q123 (Cash.L.negD _ _ 1 q118
       (Cash.L.packD _ _ q112)) :); have q125 := (@Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ q96)) (Cash.Proof.node (Cash.Proof.leaf
       ⟨0, 1, 0⟩ q95) q26)) Cash.Proof.Kind.gt q124 :); have q260 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q89 (Cash.Proof.hadd _ _ _ _ _ q125 q258 q259) (@Cash.Proof.both ℝ _ _ _ q9 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
       (@Eq.refl Bool true)) q105 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q260 :)
     exact Classical.byContradiction q261)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q5 := fun (q1 : ¬(b.a⁻¹ * log b.a⁻¹ - b.b⁻¹ * log b.b⁻¹ - Band.mu b * log (Band.mu b)) / 2 ≤ Band.mu b * ((1 + (log b.a⁻¹ - log (Band.mu b))) / 2)) =>
     have q3 : ((Band.mu b * ((1 + (log b.a⁻¹ - log (Band.mu b))) / 2)) : ℝ) < ((b.a⁻¹ * log b.a⁻¹ - b.b⁻¹ * log b.b⁻¹ - Band.mu b * log (Band.mu b)) / 2) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination (log b.b⁻¹) * e + (log b.a⁻¹ + -1 * log b.b⁻¹) * e + g + 2 * q3 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q5)


theorem gaussian : 0 ≤ HR.gaussianVol ∧ HR.gaussianVol ≤ 3 := by
  unfold HR.gaussianVol
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      have q4 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))
                      have q5 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                      have q6 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q7 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))
                      have q8 := @Cash.L.topD ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))
                      have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q10 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                      have q11 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q9 q10
                      have q12 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q13 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre π 1 Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q15 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre π 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q16 := Cash.Proof.both _ _ _ _ _ _ _ q6 q15 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q17 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                      have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q17
                      have q19 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                      have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 π) q18 q19
                      have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 two_le_pi
                      have q22 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q23 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre π 1 Cash.Proof.eps)
                      have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q23 rfl
                      have q25 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))
                      have q26 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q22 q24 q25) (Cash.L.negD _ _ 5 q16 (Cash.L.packD _ _ q21))
                      have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                      have q29 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))
                      have q30 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q27 q28 q29) (Cash.L.negD _ _ _ q14 q26)
                      have q31 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q32 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                      have q33 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q34 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q35 := Cash.Proof.both _ _ _ _ _ _ _ q33 q34 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q37 := fun (q2 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                        (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps))) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q4 q5 (Cash.Proof.left0 _ _ _ _ _ q6 q7)
                        (Cash.Proof.left0 _ _ _ _ _ q31 q32) _ _ _ 2 q8 q11 q30 (Cash.L.negD _ _ _ q35 q2) (@Eq.refl Bool true)
                      have q38 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                        (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps))) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q35 (Cash.L.refute _ _ q37))
                      have q39 := @Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                      have q40 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                      have q41 := Cash.L.log2Upper _ _ q5 (Cash.Proof.left1 _ _ _ _ _ q31 q40)
                      have q42 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q43 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                      have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q43 rfl
                      have q45 := Cash.Proof.mulL _ _ _ _ _ _ q42 q44 (@Cash.Proof.aj ℝ _ _ _)
                      have q46 := Cash.L.posScaleD _ _ _ 1 q39 q45 (Cash.L.packD _ _ q41)
                      have q47 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q46
                      have q48 := @Cash.Proof.hpos ℝ q3 (⟨4135133075367121, 0, 24999999⟩) rfl
                      have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4135133075367121, 0, 24999999⟩) (⟨4135133075367121, 0, 24999999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨4135133075367121, 0, 24999999⟩) (⟨0, 238629436, 0⟩) q43 rfl
                      have q51 := Cash.Proof.mulL _ _ _ _ _ _ q49 q50 (@Cash.Proof.aj ℝ _ _ _)
                      have q52 := @Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                      have q53 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                      have q54 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q55 := Cash.L.log2Lower _ _ q5 (Cash.Proof.left0 _ _ _ _ _ q53 q54)
                      have q56 := Cash.Proof.both _ _ _ _ _ _ _ q53 q33 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q57 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q43 rfl
                      have q59 := Cash.Proof.mulL _ _ _ _ _ _ q57 q58 (@Cash.Proof.aj ℝ _ _ _)
                      have q60 := Cash.L.posScaleD _ _ _ 2 q52 q59 (Cash.L.negD _ _ 1 q56 (Cash.L.packD _ _ q55))
                      have q61 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                      have q62 := Cash.Proof.both _ _ _ _ _ _ _ q12 q61 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q63 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q62 q60)
                      have q64 := @Cash.Proof.hpos ℝ q3 (⟨4135133050367121, 0, 24999999⟩) rfl
                      have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4135133050367121, 0, 24999999⟩) (⟨0, 4135133050367121, 24999999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q66 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨4135133050367121, 0, 24999999⟩) (⟨238629438, 0, 0⟩) q43 rfl
                      have q67 := Cash.Proof.mulL _ _ _ _ _ _ q65 q66 (@Cash.Proof.aj ℝ _ _ _)
                      have q68 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨4135133075367121, 0, 24999999⟩) (⟨0, 4135133050367121, 24999999⟩) (⟨1, 0, 0⟩) rfl
                      have q69 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 238629436, 0⟩) (⟨238629438, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q70 := Cash.Proof.both _ _ _ _ _ _ _ q68 q69 (@Cash.Proof.aj ℝ _ _ _)
                      have q71 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q47 q48 q51) (Cash.Proof.hmul _ _ _ _ _ q63 q64 q67) q70
                      have q73 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre π 1 Cash.Proof.eps)
                      have q74 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q73 rfl
                      have q75 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 π) q74
                      have q76 := Cash.L.linkGiven _ _ _ q75 (@Cash.Proof.normAtom ℝ q3 (log (2 * π)))
                      have q77 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q5 q4 q76 q74 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q31 q34 (@Cash.Proof.azl ℝ q3 Cash.Proof.z))
                        (@Cash.Proof.azl ℝ _ _))
                      have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q23 rfl
                      have q82 := Cash.L.linkNeg _ _ _ (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q12
                      have q83 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q22
                      have q84 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (@Cash.Proof.normAtom ℝ q3 (log (2 * π))) (@Cash.Proof.aj ℝ _ _ _)
                      have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q86 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps)
                      have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q86 (@Eq.refl Bool true)
                      have q88 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))
                      have q89 := Cash.Proof.normMul _ _ _ _ _ q84 q83 (Cash.Proof.mulL _ _ _ _ _ _ q85 q87 q88)
                      have q90 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                      have q91 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                      have q92 := Cash.Proof.both _ _ _ _ _ _ _ q90 q91 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q93 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q89) q92
                      have q94 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q93 (@Cash.Proof.azl ℝ _ _)
                      have q96 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have q97 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have q98 := Cash.Proof.both _ _ _ _ _ _ _ q96 q97 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
                      have q101 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))
                      have q108 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q109 := Cash.Proof.both _ _ _ _ _ _ _ q33 q108 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q110 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q111 := Cash.Proof.both _ _ _ _ _ _ _ q109 q110 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q43 rfl
                      have q116 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps)
                      have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q116 (@Eq.refl Bool true)
                      have q118 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                        (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                      have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q86 rfl
                      have q120 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                        (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))
                      have q121 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q115 q117 q118) q119 q120
                      have q122 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q123 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q124 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                        (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                      have q125 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q122 q123) q124
                      have q126 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩
                        (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))
                      have q128 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q129 := Cash.Proof.both _ _ _ _ _ _ _ q12 q128 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q133 := fun (q1 : ¬0 ≤ (1 + log (2 * π)) / 2) => have q95 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q94 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q102 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q3
                        (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q99 q100 q101) (Cash.L.negD _ _ 1 q98 (Cash.L.packD _ _ q95)) :); have q104 := (fun (q81 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log
                        (2 * π)) 1 Cash.Proof.eps)) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) q82 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q12 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) _ 2 _ _ q81
                        (Cash.L.negD _ _ 1 q12 q10) q102 (@Cash.L.topD ℝ _ _) rfl :); have q105 := (@Cash.L.weaken ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps)) 2 3 rfl (Cash.L.refute _ _ q104) :);
                        have q106 := (fun (q79 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps)) 4) => have q80 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q78 q79 :);
                        (Cash.L.atZero _ _ q76 q80 q105 :) :); have q107 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q78 (Cash.L.refute _ _ q106) :); have q113 := (fun (q72 : Cash.L.D (Cash.Proof.node
                        (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
                        (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))) 3) => Cash.L.orClash _ _ _ _ q77 q107 (Cash.L.negD _ _ _ q111 q72) :);
                        have q114 := (@Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                        (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq
                        (Cash.L.refute _ _ q113) :); have q127 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q71 (Cash.Proof.heqMul _ _ _ q114 q121) (Cash.Proof.right0 _ _ _ _ _ q125 q126) :); have q130 := (@Cash.L.unpackD ℝ q3
                        (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q129 q102) :);
                        have q131 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q127 q130 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q12 q54) (@Cash.Proof.aj ℝ _ _ _)) q128
                        (@Cash.Proof.azr ℝ _ _)) :); have q132 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q38 q131 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q31 q108 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q132 :)
                      exact Classical.byContradiction q133)
                   | (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                      let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      have q5 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))
                      have q6 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                      have q7 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))
                      have q9 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                      have q10 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                      have q12 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                      have q13 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q11 q12
                      have q14 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q15 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre π 1 Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have q16 := Cash.Proof.both _ _ _ _ _ _ _ q14 q15 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q17 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre π 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q18 := Cash.Proof.both _ _ _ _ _ _ _ q10 q17 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q19 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                      have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 2) q19
                      have q21 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                      have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 π) q20 q21
                      have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 two_le_pi
                      have q24 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                      have q25 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre π 1 Cash.Proof.eps)
                      have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q25 rfl
                      have q27 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))
                      have q28 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q24 q26 q27) (Cash.L.negD _ _ 5 q18 (Cash.L.packD _ _ q23))
                      have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                      have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                      have q31 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))
                      have q32 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q29 q30 q31) (Cash.L.negD _ _ _ q16 q28)
                      have q33 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q34 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                      have q35 := @Cash.L.topD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                        (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                      have q37 := fun (q8 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q5 q9 (Cash.Proof.left0 _ _ _ _ _ q10 q7)
                        (Cash.Proof.left1 _ _ _ _ _ q33 q34) _ _ _ _ q8 q13 q32 q35 (@Eq.refl Bool true)
                      have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                      have q39 := @Cash.L.topD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                      have q40 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q38 q39
                      have q41 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre π 1 Cash.Proof.eps) (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                      have q42 := Cash.Proof.both _ _ _ _ _ _ _ q14 q41 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 π) q17)
                        (@Cash.Proof.aj ℝ _ _ _)) pi_le_four
                      have q44 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                      have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) q25 rfl
                      have q46 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))
                      have q47 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q44 q45 q46) (Cash.L.packD _ _ q43)
                      have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                      have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                      have q50 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))
                      have q51 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q48 q49 q50) (Cash.L.negD _ _ _ q42 q47)
                      have q52 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                      have q53 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q54 := Cash.L.assemble _ _ _ _ _ _ q9 q9 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q52 q53
                      have q55 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q57 := fun (q3 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩
                        (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q5 q54 (Cash.Proof.left0 _ _ _ _ _ q6 q7)
                        (Cash.Proof.left1 _ _ _ _ _ q55 q34) _ _ _ _ (Cash.L.refute _ _ q37) q40 q51 q3 (@Eq.refl Bool true)
                      have q58 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q59 := Cash.Proof.both _ _ _ _ _ _ _ q58 q55 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q60 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩
                        (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q59 (Cash.L.refute _ _ q57))
                      have q61 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                      have q62 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                      have q63 := Cash.L.log2Upper _ _ q9 (Cash.Proof.left1 _ _ _ _ _ q33 q62)
                      have q64 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                      have q65 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                      have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q65 rfl
                      have q67 := Cash.Proof.mulL _ _ _ _ _ _ q64 q66 (@Cash.Proof.aj ℝ _ _ _)
                      have q68 := Cash.L.posScaleD _ _ _ 1 q61 q67 (Cash.L.packD _ _ q63)
                      have q69 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q68
                      have q70 := @Cash.Proof.hpos ℝ q4 (⟨10121884448898637, 0, 49999999⟩) rfl
                      have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10121884448898637, 0, 49999999⟩) (⟨10121884448898637, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                      have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨10121884448898637, 0, 49999999⟩) (⟨0, 292055846, 0⟩) q65 rfl
                      have q73 := Cash.Proof.mulL _ _ _ _ _ _ q71 q72 (@Cash.Proof.aj ℝ _ _ _)
                      have q74 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                      have q75 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                      have q76 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q77 := Cash.L.log2Lower _ _ q9 (Cash.Proof.left0 _ _ _ _ _ q75 q76)
                      have q78 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q79 := Cash.Proof.both _ _ _ _ _ _ _ q75 q78 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q80 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                      have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q65 rfl
                      have q82 := Cash.Proof.mulL _ _ _ _ _ _ q80 q81 (@Cash.Proof.aj ℝ _ _ _)
                      have q83 := Cash.L.posScaleD _ _ _ 2 q74 q82 (Cash.L.negD _ _ 1 q79 (Cash.L.packD _ _ q77))
                      have q84 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                      have q85 := Cash.Proof.both _ _ _ _ _ _ _ q14 q84 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q86 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q85 q83)
                      have q87 := @Cash.Proof.hpos ℝ q4 (⟨10121884198898637, 0, 49999999⟩) rfl
                      have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10121884198898637, 0, 49999999⟩) (⟨0, 10121884198898637, 49999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                      have q89 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨10121884198898637, 0, 49999999⟩) (⟨292055843, 0, 0⟩) q65 rfl
                      have q90 := Cash.Proof.mulL _ _ _ _ _ _ q88 q89 (@Cash.Proof.aj ℝ _ _ _)
                      have q91 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨10121884448898637, 0, 49999999⟩) (⟨0, 10121884198898637, 49999999⟩) (⟨5, 0, 0⟩) rfl
                      have q92 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 292055846, 0⟩) (⟨292055843, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                      have q93 := Cash.Proof.both _ _ _ _ _ _ _ q91 q92 (@Cash.Proof.aj ℝ _ _ _)
                      have q94 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q69 q70 q73) (Cash.Proof.hmul _ _ _ _ _ q86 q87 q90) q93
                      have q96 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre π 1 Cash.Proof.eps)
                      have q97 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q96 rfl
                      have q98 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 π) q97
                      have q99 := Cash.L.linkGiven _ _ _ q98 (@Cash.Proof.normAtom ℝ q4 (log (2 * π)))
                      have q100 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                        (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                      have q101 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q102 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))
                      have q103 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))
                      have q104 := Cash.Proof.both _ _ _ _ _ _ _ q101 (Cash.Proof.left1 _ _ _ _ _ q33 q102) q103
                      have q105 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q9 q5 q99 q97 q100 q104
                      have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q25 rfl
                      have q107 := @Cash.L.weaken ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps)) 1 3 rfl (Cash.L.refute _ _ q37)
                      have q108 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q106 q107
                      have q109 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q110 := Cash.Proof.both _ _ _ _ _ _ _ q109 q78 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q111 := Cash.Proof.both _ _ _ _ _ _ _ q58 q110 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q113 := fun (q95 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node
                        (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) 3) =>
                        Cash.L.orClash _ _ _ _ q105 q108 (Cash.L.negD _ _ _ q111 q95)
                      have q114 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node
                        (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) Cash.Proof.Kind.eq
                        (Cash.L.refute _ _ q113)
                      have q115 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q24
                      have q116 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.normAtom ℝ q4 (log (2 * π))) (@Cash.Proof.aj ℝ _ _ _)
                      have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                      have q118 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps)
                      have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q118 (@Eq.refl Bool true)
                      have q120 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))
                      have q121 := Cash.Proof.normMul _ _ _ _ _ q116 q115 (Cash.Proof.mulL _ _ _ _ _ _ q117 q119 q120)
                      have q122 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                      have q123 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 3) q122
                      have q124 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 3, 0⟩) (⟨0, 5, 1⟩) rfl
                      have q125 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 5, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))
                      have q126 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q121) q123 (Cash.Proof.left0 _ _ _ _ _ q124 q125)
                      have q128 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 5, 1⟩) (⟨5, 0, 1⟩) rfl
                      have q129 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                      have q130 := Cash.Proof.both _ _ _ _ _ _ _ q128 q129 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q131 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 1⟩) (⟨2, 0, 4⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                      have q132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 4⟩) (⟨0, 1, 4⟩) q118 rfl
                      have q133 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 4⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))
                      have q135 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps) (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
                      have q136 := Cash.Proof.both _ _ _ _ _ _ _ q14 q135 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q138 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                      have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4⟩) (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) q118 rfl
                      have q140 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 5, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))
                      have q143 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
                      have q144 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                      have q145 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre
                        (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q146 := @Cash.Proof.azl ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩
                        (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                      have q147 := Cash.Proof.both _ _ _ _ _ _ _ q143 (Cash.Proof.right1 _ _ _ _ _ q144 q145) q146
                      have q150 := fun (q1 : ¬(1 + log (2 * π)) / 2 ≤ 3) => have q127 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q126 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q134 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4
                        (⟨2, 0, 4⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q131 q132 q133) (Cash.L.negD _ _ 1 q130 (Cash.L.packD _ _ q127)) :); have q137 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                        (Cash.Proof.leaf ⟨1, 0, 4⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q136 q134) :); have q141 := (Cash.Proof.hmul _ _ _ _ _ q137 (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl)
                        (Cash.Proof.mulL _ _ _ _ _ _ q138 q139 q140) :); have q142 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q114 q141 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                        (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q109 q76) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q148 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q94 q142 q147 :);
                        have q149 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q60 q148 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q101 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :);
                        (Cash.Proof.hfalse q149 :)
                      exact Classical.byContradiction q150))

theorem ell_one (b : Band) (r : b.b ≤ 2*b.a) : b.ell ≤ 1 := by
  unfold Band.ell
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := log (b.b / b.a)
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q5 := Cash.Proof.pre b.a 1 Cash.Proof.eps
   let q6 := Cash.Proof.leaf ⟨2, 0, 0⟩ q5
   let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps)
   let q8 := Cash.Proof.pre b.b 1 Cash.Proof.eps
   let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   let q10 := Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps
   let q11 := Cash.Proof.node q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
   have q12 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q13 := Cash.Proof.left1 _ _ _ _ _ q12 (@Cash.Proof.azr ℝ q4 q6)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
   have q15 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q14 (@Cash.L.topD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5))
   have q17 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q18 := Cash.Proof.left0 _ _ _ _ _ q17 (@Cash.Proof.azl ℝ q4 q9)
   have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q20 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
   have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b.a) q19 q20
   have q22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 (Band.pos b)
   have q23 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q24 := Cash.Proof.both _ _ _ _ _ _ _ q23 q12 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q25 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q26 := Cash.Proof.both _ _ _ _ _ _ _ q17 q25 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q27 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q9 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b.a) q23) (@Cash.Proof.ajs ℝ _ q9 _)) (Band.lt b)
   have q28 := Cash.L.negD _ _ 2 q24 (Cash.L.negD _ _ 1 q26 (Cash.L.packD _ _ q27))
   have q29 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 b.a) (@Cash.Proof.normAtom ℝ q4 (log b.a))
   have q30 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q31 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
   have q32 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q33 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q35 := @Cash.L.topD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10))
   have q37 := fun (q16 : Cash.L.D q9 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q9) q29 q18 (Cash.Proof.left0 _ _ _ _ _ q30 q31) _ 1 1 7 q16 (Cash.L.packD _ _ q22) q28 (Cash.L.negD _ _ _ q34 q35)
     (@Eq.refl Bool true)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
   have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 b.a) q38
   have q40 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 b.b) q25
   have q41 := @Cash.Proof.aj ℝ q4 q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
   have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q39 q40 q41) r
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
   have q45 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 1⟩ q8)
   have q46 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q43 q44 q45) (Cash.L.packD _ _ q42)
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
   have q48 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q14 q47 q41) q46
   have q50 := fun (q3 : Cash.L.D q11 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q9) q13 (@Cash.Proof.left1 ℝ _ q7 _ _ _ q7
     (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@Cash.Proof.azr ℝ _ q7)) _ _ _ _ q15 (Cash.L.refute _ _ q37) q48 q3 rfl
   have q51 := @Cash.L.unpackD ℝ q4 q11 Cash.Proof.Kind.ge (Cash.L.refute _ _ q50)
   have q52 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
   have q53 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q54 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q55 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q56 := Cash.L.log2Upper _ _ q53 (Cash.Proof.left1 _ _ _ _ _ q54 q55)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q58 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q58 rfl
   have q60 := Cash.Proof.mulL _ _ _ _ _ _ q57 q59 (@Cash.Proof.aj ℝ _ _ _)
   have q61 := Cash.L.posScaleD _ _ _ 1 q52 q60 (Cash.L.packD _ _ q56)
   have q62 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q61
   have q63 := @Cash.Proof.hpos ℝ q4 (⟨1063470849632879, 0, 49999999⟩) rfl
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨1063470849632879, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨0, 30685282, 0⟩) q58 rfl
   have q66 := Cash.Proof.mulL _ _ _ _ _ _ q64 q65 (@Cash.Proof.aj ℝ _ _ _)
   let q68 := Cash.Proof.node (Cash.Proof.node q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q69 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q53 q29 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) q38 (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.both ℝ _ _ _ _ _ q7 _ q7 (@Cash.Proof.left1 ℝ _ q7 _ _ _ q7 q30
     (@Cash.Proof.azr ℝ _ q7)) q54 (@Cash.Proof.azr ℝ _ q7))
   have q70 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q14 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q22))
   have q71 := fun (q67 : Cash.L.D q68 3) => Cash.L.orClash _ _ _ _ q69 q70 q67
   have q72 := @Cash.L.unpackD ℝ q4 q68 Cash.Proof.Kind.eq (Cash.L.refute _ _ q71)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q58 rfl
   have q74 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q74 rfl
   have q76 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps)
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q76 (@Eq.refl Bool true)
   have q78 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps))
   have q79 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q80 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q77 q75 q78) q73 q79
   have q81 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log b.a)) q32
   have q82 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log b.a⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q83 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log b.a⁻¹)) q82
   have q84 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log b.a⁻¹) 1 Cash.Proof.eps))
   have q85 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q81 q83 q84) (And.right (And.right (Cash.L.Rules.inv b.a)))
   have q86 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log b.a⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q87 := Cash.Proof.both _ _ _ _ _ _ _ q30 q86 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q88 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log b.a⁻¹) 1 Cash.Proof.eps)
   have q89 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps)) q88) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q87 (Cash.L.packD _ _ q85))
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q74 rfl
   have q91 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (log b.a⁻¹) 1 Cash.Proof.eps)
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q91 rfl
   have q93 := Cash.Proof.heqMul _ _ _ q89 (Cash.Proof.mulL _ _ _ _ _ _ q90 q92 q84)
   have q94 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q72 q80) q93 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q32 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q95 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1063470849632879, 0, 49999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps))
   have q96 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 30685282, 0⟩) (⟨1, 0, 0⟩) (⟨0, 30685281, 0⟩) rfl
   have q97 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 30685281, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log b.a⁻¹) 1 Cash.Proof.eps))
   have q98 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1063470849632879, 0, 49999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 30685281, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log b.a⁻¹) 1 Cash.Proof.eps)))
   have q99 := Cash.Proof.both _ _ _ _ _ _ _ q95 (Cash.Proof.right0 _ _ _ _ _ q96 q97) q98
   have q100 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ q62 q63 q66) q94 q99
   have q101 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
   have q102 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q103 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q104 := Cash.L.log2Lower _ _ q53 (Cash.Proof.left0 _ _ _ _ _ q102 q103)
   have q105 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q106 := Cash.Proof.both _ _ _ _ _ _ _ q102 q105 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q108 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q58 rfl
   have q109 := Cash.Proof.mulL _ _ _ _ _ _ q107 q108 (@Cash.Proof.aj ℝ _ _ _)
   have q110 := Cash.L.posScaleD _ _ _ 2 q101 q109 (Cash.L.negD _ _ 1 q106 (Cash.L.packD _ _ q104))
   have q111 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q112 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q113 := Cash.Proof.both _ _ _ _ _ _ _ q111 q112 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q114 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q113 q110)
   have q115 := @Cash.Proof.hpos ℝ q4 (⟨1063470799632879, 0, 49999999⟩) rfl
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨0, 1063470799632879, 49999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨30685281, 0, 0⟩) q58 rfl
   have q118 := Cash.Proof.mulL _ _ _ _ _ _ q116 q117 (@Cash.Proof.aj ℝ _ _ _)
   have q120 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q121 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q122 := Cash.Proof.both _ _ _ _ _ _ _ q120 q121 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q123 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q124 := Cash.Proof.both _ _ _ _ _ _ _ q111 q123 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q126 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)
   let q129 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) q88)
   have q130 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre b.a⁻¹ 1 Cash.Proof.eps)
   have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL b.b _ _ _ 1 q130) rfl
   have q132 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b.b) (@Cash.Proof.normAtom ℝ q4 (b.a⁻¹)) q131
   have q133 := Eq.trans (@Cash.Rules.div_rule ℝ q4 b.b b.a) q132
   have q134 := Cash.L.linkGiven _ _ _ q133 (@Cash.Proof.normAtom ℝ q4 q2)
   have q135 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q9) (@Cash.L.linkGiven ℝ _ _ _ _ q88 (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b.a) (@Cash.Proof.normAtom ℝ q4 b.a)
     (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normAtom ℝ q4 (log b.a⁻¹))) q134 q131 (@Cash.Proof.aj ℝ _ _ q88) (@Cash.Proof.both ℝ _ _ _ _ q88 _ q126 q126 q33 (@Cash.Proof.left1 ℝ _ q126 _ q88 _ q126 q86 (@Cash.Proof.azr ℝ _ q126))
     (@Cash.Proof.azl ℝ _ q126))
   have q138 := Cash.Proof.left0 _ _ _ _ _ q120 (@Cash.Proof.azl ℝ q4 q126)
   have q139 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
   have q147 := Cash.Proof.right0 _ _ _ _ _ q121 (@Cash.Proof.azl ℝ q4 q88)
   have q148 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) q88
   have q149 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) q88)
   have q150 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q147 q148) q149
   have q151 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨0, 1063470799632879, 49999999⟩) (⟨0, 1, 0⟩) (⟨0, 1063470849632879, 49999999⟩) rfl
   have q152 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨30685281, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q88
   have q153 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.node (Cash.Proof.leaf ⟨30685281, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q88)
   have q154 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1063470849632879, 49999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.node (Cash.Proof.leaf ⟨30685281, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q88))
   have q155 := Cash.Proof.both _ _ _ _ _ _ _ q151 (Cash.Proof.right1 _ _ _ _ _ q152 q153) q154
   have q157 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1063470849632879, 0, 49999999⟩) (⟨0, 1063470849632879, 49999999⟩) rfl
   have q158 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps))
   have q159 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 30685281, 0⟩) (⟨30685281, 0, 0⟩) rfl
   have q160 := Cash.Proof.both _ _ _ _ _ _ _ q159 q86 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q161 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
   have q162 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
   have q163 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q157 q158) (Cash.Proof.right1 _ _ _ _ _ q160 q161) q162
   have q166 := fun (q1 : ¬q2 ≤ 1) => have q119 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q111)
     (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.negLE _ _ _ q1) :); have q125 := (Cash.L.negD _ _ 2 q124 (Cash.L.negD _ _ 1 q122 (Cash.L.packD _ _ q119)) :); have q127 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ Cash.Proof.eps) q126) Cash.Proof.Kind.gt q125 :); have q141 := (fun (q137 : Cash.L.D q126 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q126)
     (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q138 (@Cash.Proof.azr ℝ _ _) _ 1 1 _ q137 q139 q125 (@Cash.L.topD ℝ _ _) rfl :); have q142 := (@Cash.L.weaken ℝ _ q126 1 3 rfl (Cash.L.refute _ _ q141) :); have q143 := (fun (q136 : Cash.L.D
     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b.b 1 (Cash.Proof.pre b.a⁻¹ 1 Cash.Proof.eps))) 4) => Cash.L.atZero _ _ q134 q136 q142 :); have q145 := (fun (q128 : Cash.L.D q129 3) => Cash.L.orClash _ _ _ _ q135 (Cash.L.refute _ _ q143)
     (@Cash.L.negD ℝ _ q129 _ 3 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q10 _ _ (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ _ q88 q126 _ _ _ _ q123 q82 (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
     (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) q128) :); have q146 := (@Cash.L.unpackD ℝ q4 q129 Cash.Proof.Kind.eq (Cash.L.refute _ _ q145) :); have q156 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q114 q115 q118) (Cash.Proof.hadd _ _ _ _ _ q127 q146 q150) q155 :); have q164 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q100 q156 q163 :);
     have q165 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q51 q164 (@Cash.Proof.both ℝ _ q7 _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q33 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q165 :)
   exact Classical.byContradiction q166)

theorem target (b : Band) (r : b.b ≤ 2*b.a) :
    b.target K ≤ b.mu * (rdLog K / 2 + 2 * log (3 / (b.a*b.mu))) := by
  rw [Band.target]
  apply (add_le_add_right (edge b) _).trans
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ b.mu_pos.le
  have pi : 0 ≤ log (2*π) := by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                 have q5 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))
                                 have q6 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                 have q7 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q8 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))
                                 have q9 := @Cash.L.topD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))
                                 have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                 have q11 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                 have q12 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q10 q11
                                 have q13 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q14 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre π 1 Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                 have q15 := Cash.Proof.both _ _ _ _ _ _ _ q13 q14 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                 have q16 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre π 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q17 := Cash.Proof.both _ _ _ _ _ _ _ q7 q16 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                 have q18 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                 have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 2) q18
                                 have q20 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                 have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 π) q19 q20
                                 have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 two_le_pi
                                 have q23 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                 have q24 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre π 1 Cash.Proof.eps)
                                 have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q24 rfl
                                 have q26 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))
                                 have q27 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q23 q25 q26) (Cash.L.negD _ _ 5 q17 (Cash.L.packD _ _ q22))
                                 have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                 have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                                 have q30 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))
                                 have q31 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q28 q29 q30) (Cash.L.negD _ _ _ q15 q27)
                                 have q32 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q33 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                 have q34 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q35 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q36 := Cash.Proof.both _ _ _ _ _ _ _ q34 q35 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                 have q38 := fun (q3 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                   (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps))) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q5 q6 (Cash.Proof.left0 _ _ _ _ _ q7 q8)
                                   (Cash.Proof.left0 _ _ _ _ _ q32 q33) _ _ _ 2 q9 q12 q31 (Cash.L.negD _ _ _ q36 q3) (@Eq.refl Bool true)
                                 have q39 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                   (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps))) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q36 (Cash.L.refute _ _ q38))
                                 have q40 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                 have q41 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                 have q42 := Cash.L.log2Upper _ _ q6 (Cash.Proof.left1 _ _ _ _ _ q32 q41)
                                 have q43 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                 have q44 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                 have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q44 rfl
                                 have q46 := Cash.Proof.mulL _ _ _ _ _ _ q43 q45 (@Cash.Proof.aj ℝ _ _ _)
                                 have q47 := Cash.L.posScaleD _ _ _ 1 q40 q46 (Cash.L.packD _ _ q42)
                                 have q48 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q47
                                 have q49 := @Cash.Proof.hpos ℝ q4 (⟨2402265100367121, 0, 24999999⟩) rfl
                                 have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2402265100367121, 0, 24999999⟩) (⟨2402265100367121, 0, 24999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                 have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2402265100367121, 0, 24999999⟩) (⟨0, 138629436, 0⟩) q44 rfl
                                 have q52 := Cash.Proof.mulL _ _ _ _ _ _ q50 q51 (@Cash.Proof.aj ℝ _ _ _)
                                 have q53 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                 have q54 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                 have q55 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                 have q56 := Cash.L.log2Lower _ _ q6 (Cash.Proof.left0 _ _ _ _ _ q54 q55)
                                 have q57 := Cash.Proof.both _ _ _ _ _ _ _ q54 q34 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                 have q58 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                 have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q44 rfl
                                 have q60 := Cash.Proof.mulL _ _ _ _ _ _ q58 q59 (@Cash.Proof.aj ℝ _ _ _)
                                 have q61 := Cash.L.posScaleD _ _ _ 2 q53 q60 (Cash.L.negD _ _ 1 q57 (Cash.L.packD _ _ q56))
                                 have q62 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                 have q63 := Cash.Proof.both _ _ _ _ _ _ _ q13 q62 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                 have q64 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q63 q61)
                                 have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2402265100367121, 0, 24999999⟩) (⟨0, 2402265100367121, 24999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                 have q66 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2402265100367121, 0, 24999999⟩) (⟨138629438, 0, 0⟩) q44 rfl
                                 have q67 := Cash.Proof.mulL _ _ _ _ _ _ q65 q66 (@Cash.Proof.aj ℝ _ _ _)
                                 have q68 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2402265100367121, 0, 24999999⟩) (⟨0, 2402265100367121, 24999999⟩) rfl
                                 have q69 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 138629436, 0⟩) (⟨138629438, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q70 := Cash.Proof.both _ _ _ _ _ _ _ q68 q69 (@Cash.Proof.azl ℝ _ _)
                                 have q71 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q48 q49 q52) (Cash.Proof.hmul _ _ _ _ _ q64 q49 q67) q70
                                 have q72 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q73 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (2 * π))) q72
                                 have q74 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))
                                 have q75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q73 q74
                                 have q77 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q81 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre π 1 Cash.Proof.eps)
                                 have q82 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q81 rfl
                                 have q83 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 π) q82
                                 have q84 := Cash.L.linkGiven _ _ _ q83 (@Cash.Proof.normAtom ℝ q4 (log (2 * π)))
                                 have q85 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q6 q5 q84 q82 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q32 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q35 (@Cash.Proof.azr ℝ _ _))
                                   (@Cash.Proof.azl ℝ _ _))
                                 have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q24 rfl
                                 have q92 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q93 := Cash.Proof.both _ _ _ _ _ _ _ q77 q92 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                 have q94 := Cash.Proof.both _ _ _ _ _ _ _ q34 q93 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                 have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q44 rfl
                                 have q99 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps)
                                 have q100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q99 (@Eq.refl Bool true)
                                 have q101 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps)
                                 have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q101 (@Eq.refl Bool true)
                                 have q103 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
                                   (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                 have q104 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩
                                   (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                                 have q105 := Cash.Proof.mulL _ _ _ _ _ _ q98 (Cash.Proof.mulL _ _ _ _ _ _ q100 q102 q103) q104
                                 have q107 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q108 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                   (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                 have q111 := fun (q1 : ¬0 ≤ log (2 * π)) => have q76 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q75 (Cash.Proof.negLE _ _ _ q1) :); have q78 := (Cash.L.negD _ _ 2 q72 (Cash.L.negD _ _ 1 q77
                                   (Cash.L.packD _ _ q76)) :); have q79 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps)) Cash.Proof.Kind.gt q78 :); have q90 := (fun (q87 : Cash.L.D
                                   (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps)) 4) => have q88 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q86 q87 :); (Cash.L.atZero _ _ q84 q88
                                   (@Cash.L.weaken ℝ _ _ 2 3 (@Eq.refl Bool true) (Cash.L.negD _ _ 1 q77 (Cash.L.packD _ _ q76))) :) :); have q91 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q86
                                   (Cash.L.refute _ _ q90) :); have q96 := (fun (q80 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                   (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
                                   (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))) 3) => Cash.L.orClash _ _ _ _ q85 q91 (Cash.L.negD _ _ _ q94 q80) :); have q97 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩
                                   (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                   ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))) Cash.Proof.Kind.eq (Cash.L.refute _ _ q96) :);
                                   have q106 := (Cash.Proof.hadd _ _ _ _ _ q79 (Cash.Proof.heqMul _ _ _ q97 q105) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q77 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                   have q109 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q71 q106 (Cash.Proof.right0 _ _ _ _ _ q107 q108) :); have q110 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q109
                                   (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q32 q92 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q110 :)
                                 exact Classical.byContradiction q111)
  have wt : wt K * b.ell ≤ 1 := by unfold DeskTheory.wt; (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1 qi2
                                                          have q2 := @NumberField.to_charZero _ _ qi2
                                                          let q3 : ℝ := Nat.cast (finrank ℚ K)
                                                          let q4 := q3⁻¹
                                                          let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                          let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Band.ell b) 1 Cash.Proof.eps)
                                                          let q8 := Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps
                                                          have q9 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q10 := Cash.Proof.left0 _ _ _ _ _ q9 (@Cash.Proof.azl ℝ q6 q7)
                                                          have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                          have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Band.ell b)) q11 (@Cash.Proof.azr ℝ q6 q7)
                                                          have q13 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Band.ell_pos b)
                                                          have q14 := @Cash.L.topD ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                          have q15 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q16 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Band.ell b) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                          have q18 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Band.ell b) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (Band.ell b)) q18
                                                          have q20 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Band.ell b) 1 Cash.Proof.eps))
                                                          have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q19 q20
                                                          have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 (ell_one _ r)
                                                          have q24 := fun (q5 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q7)
                                                            (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q10 (@Cash.Proof.azr ℝ _ _) 1 _ 6 _ (Cash.L.packD _ _ q13) q14 (Cash.L.negD _ _ 5 q17 (Cash.L.packD _ _ q22)) q5 rfl
                                                          have q25 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                          have q27 := @Cash.L.unpackD ℝ q6 q26 Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q25 (Cash.L.refute _ _ q24))
                                                          let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 (Cash.Proof.pre (Band.ell b) 1 Cash.Proof.eps))
                                                          let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q29) 1 Cash.Proof.eps)
                                                          have q31 := Cash.Proof.left0 _ _ _ _ _ q9 (@Cash.Proof.azl ℝ q6 q29)
                                                          have q32 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
                                                          have q33 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Band.ell b) 1 Cash.Proof.eps)
                                                          have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q33) rfl
                                                          have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 (Band.ell b)) q34
                                                          have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q6) q15
                                                          have q37 := @Cash.Proof.ajs ℝ q6 q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                          have q39 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q4 1 (Cash.Proof.pre (Band.ell b) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q40 := Cash.Proof.both _ _ _ _ _ _ _ q9 q39 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                          let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)
                                                          have q47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) q36 (@Cash.Proof.ajs ℝ _ _ _)) (@deg_one _ _ qi2)
                                                          have q48 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q49 := Cash.Proof.both _ _ _ _ _ _ _ q9 q48 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                          have q50 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q51 := Cash.Proof.both _ _ _ _ _ _ _ q15 q50 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                          have q52 := Cash.L.negD _ _ 6 q51 (Cash.L.negD _ _ 5 q49 (Cash.L.packD _ _ q47))
                                                          have q54 := fun (q45 : Cash.L.D q46 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q3 _ q46 (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ _))
                                                            (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q9 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ q6 q46) _ 1 5 _ (@Cash.L.topD ℝ _ _) q32 q52 q45 rfl
                                                          have q55 := @Cash.L.unpackD ℝ q6 q46 Cash.Proof.Kind.ge (Cash.L.refute _ _ q54)
                                                          let q57 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
                                                          let q58 := Cash.Proof.node q30 (Cash.Proof.node q26 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57))
                                                          have q59 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 (log q4))
                                                          have q60 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q57) (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                                                          have q61 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q62 := @Cash.Proof.cLeaf ℝ q6 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q63 := Cash.Proof.both _ _ _ _ _ _ _ q61 q62 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                          have q64 := Cash.Proof.left1 _ _ _ _ _ q63 (@Cash.Proof.azr ℝ q6 q30)
                                                          have q65 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q59 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q7) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q29) q34 q60 q64
                                                          have q68 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q3))
                                                          have q77 := fun (q75 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q3 _ q46
                                                            (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q9 (@Cash.Proof.azl ℝ _ _))
                                                            (@Cash.Proof.azr ℝ q6 q46) _ 1 5 _ q75 q32 q52 (@Cash.L.topD ℝ q6 q46) rfl
                                                          have q79 := fun (q73 : q3 ≤ 0) => have q74 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ _ _ (@Cash.Proof.normZero ℝ q6)
                                                            (@Cash.Proof.normNeg ℝ _ q3 _ _ (@Cash.Proof.normAtom ℝ _ q3) q48) (@Cash.Proof.azl ℝ _ _)) q73 :); have q78 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q74)
                                                            (Cash.L.negD _ _ _ q48 (Cash.L.refute _ _ q77)) :); (Cash.L.botD _ q78 :)
                                                          have q80 := fun (q67 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) 6) => have q72 := (fun (q69 : 0 < q3⁻¹) =>
                                                            have q70 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q3 q3 _ _ (@Cash.Proof.normAtom ℝ _ q3)
                                                            (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ q6 q4)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
                                                            (@Cash.Proof.azr ℝ _ _)) q69 :); have q71 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q70) q67 :); (Cash.L.botD _ q71 :) :); (Or.elim (And.left q68) q72 q79 :)
                                                          have q82 := fun (q66 : Cash.L.D q29 6) => Cash.L.Product.conflict _ _ _ q34 _ 1 _ (Cash.L.refute _ _ q80) (Cash.L.packD _ _ q13) q66 rfl
                                                          have q83 := @Cash.L.weaken ℝ _ q29 1 3 rfl (Cash.L.refute _ _ q82)
                                                          have q84 := fun (q56 : Cash.L.D q58 3) => Cash.L.orClash _ _ _ _ q65 q83 q56
                                                          have q85 := @Cash.L.unpackD ℝ q6 q58 Cash.Proof.Kind.eq (Cash.L.refute _ _ q84)
                                                          have q86 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg q29) 1 Cash.Proof.eps)
                                                          have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q86 (@Eq.refl Bool true)
                                                          have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q8) rfl
                                                          have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q57) rfl
                                                          have q90 := Cash.Proof.mulL _ _ _ _ _ _ q88 q89 (@Cash.Proof.aj ℝ _ _ _)
                                                          have q91 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q29) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf
                                                            ⟨1, 0, 0⟩ q57))
                                                          have q92 := Cash.Proof.heqMul _ _ _ q85 (Cash.Proof.mulL _ _ _ _ _ _ q87 q90 q91)
                                                          have q93 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q94 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q3)) q93
                                                          have q95 := @Cash.Proof.cLeaf ℝ q6 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q96 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q4)) q95
                                                          have q97 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q57)
                                                          have q98 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q94 q96 q97) (And.right (And.right (Cash.L.Rules.inv q3)))
                                                          have q99 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q100 := Cash.Proof.both _ _ _ _ _ _ _ q62 q99 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                          have q101 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q57) q46) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q100 (Cash.L.packD _ _ q98))
                                                          have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q57) rfl
                                                          have q103 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)
                                                          have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q103 (@Eq.refl Bool true)
                                                          have q105 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps))
                                                          have q106 := Cash.Proof.heqMul _ _ _ q101 (Cash.Proof.mulL _ _ _ _ _ _ q102 q104 q105)
                                                          have q107 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps))
                                                          have q108 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps))
                                                          have q109 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q95 q107) q108
                                                          have q110 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q29) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf
                                                            ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)))
                                                          have q111 := Cash.Proof.hadd _ _ _ _ _ q92 q106 (Cash.Proof.left1 _ _ _ _ _ q109 q110)
                                                          have q112 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q55 q111 (@Cash.Proof.right1 ℝ _ _ _ q46 _ _ (@Cash.Proof.right1 ℝ _ _ _ q46 _ _ q93 (@Cash.Proof.azr ℝ _ _))
                                                            (@Cash.Proof.aj ℝ _ _ _))
                                                          have q115 := fun (q1 : ¬q4 * Band.ell b ≤ 1) => have q38 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q35 q36 q37) (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                            have q41 := (Cash.L.negD _ _ 2 (@Cash.Proof.both ℝ _ _ _ _ q29 _ _ _ q15 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.negD _ _ 1 q40
                                                            (Cash.L.packD _ _ q38)) :); have q43 := (fun (q28 : Cash.L.D q30 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q29)
                                                            (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q31 (@Cash.Proof.azr ℝ q6 q30) _ 1 1 _ (@Cash.L.topD ℝ q6 q29) q32 q41 q28 rfl :);
                                                            have q44 := (@Cash.L.unpackD ℝ q6 q30 Cash.Proof.Kind.gt (Cash.L.refute _ _ q43) :); have q113 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q44 q112
                                                            (@Cash.Proof.right0 ℝ _ _ _ q30 _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :);
                                                            have q114 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q113 q61 :); (Cash.Proof.hfalse q114 :)
                                                          exact Classical.byContradiction q115)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := rdLog K
   let q3 := b.a * Band.mu b
   let q4 := 1 + log (1 / q3)
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q7 := log (3 / q3)
   let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q9 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q10 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
   have q11 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨198120, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198120, 0, 0⟩) q11 rfl
   have q13 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q13 rfl
   have q15 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 198120, 0⟩) (⟨198120, 0, 0⟩) rfl
   have q16 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨125000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q17 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 0⟩) rfl) q12 q14 (Cash.Proof.left1 _ _ _ _ _ q15 q16) (@Eq.refl Bool true)
   have q18 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 124999⟩) (⟨1, 0, 0⟩) q18 rfl
   have q20 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 198120, 0⟩) (⟨1, 0, 124999⟩) (⟨0, 4953, 3124⟩) q20 rfl
   have q22 := Cash.Proof.mulL _ _ _ _ _ _ q19 q21 (@Cash.Proof.aj ℝ _ _ _)
   have q23 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 124999⟩) rfl) q22 (Cash.L.packD _ _ q17)
   have q24 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4953, 3124⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q23
   have q25 := @Cash.Proof.hpos ℝ q8 (⟨100000000, 0, 69314718⟩) rfl
   have q26 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q27 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q28 := Cash.L.log2Upper _ _ q9 (Cash.Proof.left1 _ _ _ _ _ q26 q27)
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q20 rfl
   have q31 := Cash.Proof.mulL _ _ _ _ _ _ q29 q30 (@Cash.Proof.aj ℝ _ _ _)
   have q32 := Cash.L.posScaleD _ _ _ 1 q25 q31 (Cash.L.packD _ _ q28)
   have q33 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q32
   have q34 := @Cash.Proof.hpos ℝ q8 (⟨5129403514774600313, 0, 156249999999⟩) rfl
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5129403514774600313, 0, 156249999999⟩) (⟨5129403514774600313, 0, 156249999999⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨5129403514774600313, 0, 156249999999⟩) (⟨0, 148003298254, 3124⟩) q20 rfl
   have q37 := Cash.Proof.mulL _ _ _ _ _ _ q35 q36 (@Cash.Proof.aj ℝ _ _ _)
   have q38 := @Cash.Proof.hpos ℝ q8 (⟨50000000, 0, 34657358⟩) rfl
   have q39 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q40 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q41 := Cash.L.log2Lower _ _ q9 (Cash.Proof.left0 _ _ _ _ _ q39 q40)
   have q42 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q43 := Cash.Proof.both _ _ _ _ _ _ _ q39 q42 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q20 rfl
   have q46 := Cash.Proof.mulL _ _ _ _ _ _ q44 q45 (@Cash.Proof.aj ℝ _ _ _)
   have q47 := Cash.L.posScaleD _ _ _ 2 q38 q46 (Cash.L.negD _ _ 1 q43 (Cash.L.packD _ _ q41))
   have q48 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q49 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q50 := Cash.Proof.both _ _ _ _ _ _ _ q48 q49 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q51 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q50 q47)
   have q52 := @Cash.Proof.hpos ℝ q8 (⟨5129403612430850313, 0, 156249999999⟩) rfl
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5129403612430850313, 0, 156249999999⟩) (⟨0, 5129403612430850313, 156249999999⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨5129403612430850313, 0, 156249999999⟩) (⟨148003303207, 0, 3124⟩) q20 rfl
   have q55 := Cash.Proof.mulL _ _ _ _ _ _ q53 q54 (@Cash.Proof.aj ℝ _ _ _)
   let q57 := Cash.Proof.pre q7 1 Cash.Proof.eps
   let q58 := Cash.Proof.leaf ⟨0, 1, 0⟩ q57
   let q59 := Cash.Proof.pre (log (1 / q3)) 1 Cash.Proof.eps
   let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
   let q61 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q58) q60
   let q62 := q3⁻¹
   let q63 := Cash.Proof.pre q62 1 Cash.Proof.eps
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q63) (@Eq.refl Bool true)
   have q65 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (@Cash.Proof.normAtom ℝ q8 q62) q64
   have q66 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 1 q3) q65) (@Cash.Proof.normAtom ℝ _ _)
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q63) rfl
   let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
   have q69 := @Cash.Proof.normMul ℝ _ 3 q62 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q68 (Cash.Proof.leaf ⟨3, 0, 0⟩ q63) (@Cash.Proof.normNat ℝ q8 3) (@Cash.Proof.normAtom ℝ q8 q62) q67
   have q70 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 3 q3) q69) (@Cash.Proof.normAtom ℝ q8 q7)
   have q71 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q60
   have q72 := @Cash.Proof.cLeaf ℝ q8 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q73 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q74 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   have q75 := Cash.Proof.left0 _ _ _ _ _ q73 (@Cash.Proof.azl ℝ q8 q74)
   have q76 := Cash.Proof.both _ _ _ _ _ _ _ q75 q72 (@Cash.Proof.azr ℝ q8 q74)
   have q77 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q10 q66 q70 q67 q71 q76
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q63) (@Eq.refl Bool true)
   have q80 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q3))
   have q82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q83 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q62) q82 (@Cash.Proof.azr ℝ q8 q68)
   let q88 := Cash.Proof.pre (Band.mu b) 1 Cash.Proof.eps
   have q89 := Cash.Proof.preL b.a _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q88)
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 rfl
   have q91 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 b.a) (@Cash.Proof.normAtom ℝ q8 (Band.mu b)) q90
   let q92 := Cash.Proof.pre b.a 1 q88
   have q93 := @Cash.Proof.cLeaf ℝ q8 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q94 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (Cash.Proof.normNeg _ _ _ q91 q93) (@Cash.Proof.azl ℝ _ _)
   have q97 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q98 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b.a 1 Cash.Proof.eps))
   have q99 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 b.a) q97 q98
   have q100 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q99 (Band.pos b)
   have q101 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q88)
   have q102 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Band.mu b)) q97 q101
   have q103 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q102 (Band.mu_pos b)
   have q105 := fun (q96 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q92) 6) => Cash.L.Product.conflict _ _ _ q90 1 1 _ (Cash.L.packD _ _ q100) (Cash.L.packD _ _ q103) q96 rfl
   have q107 := fun (q87 : q3 ≤ 0) => have q95 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q94 q87 :); have q106 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q95) (Cash.L.negD _ _ _ q93 (Cash.L.refute _ _ q105)) :);
     (Cash.L.botD _ q106 :)
   have q108 := fun (q79 : Cash.L.D q68 6) => have q86 := (fun (q81 : 0 < q62) => have q84 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q83 q81 :); have q85 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q84) q79 :);
     (Cash.L.botD _ q85 :) :); (Or.elim (And.left q80) q86 q107 :)
   have q109 := @Cash.L.weaken ℝ _ q68 1 3 rfl (Cash.L.refute _ _ q108)
   have q110 := @Cash.L.posScaleD ℝ _ q68 (Cash.Proof.leaf ⟨3, 0, 0⟩ q63) (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) 3 (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 0⟩) rfl) q78 q109
   have q111 := @Cash.Proof.cLeaf ℝ q8 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q112 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q113 := @Cash.Proof.cLeaf ℝ q8 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q114 := Cash.Proof.both _ _ _ _ _ _ _ q112 q113 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q115 := Cash.Proof.both _ _ _ _ _ _ _ q114 q111 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q117 := fun (q56 : Cash.L.D q61 3) => Cash.L.orClash _ _ _ _ q77 q110 (Cash.L.negD _ _ _ q115 q56)
   have q118 := @Cash.L.unpackD ℝ q8 q61 Cash.Proof.Kind.eq (Cash.L.refute _ _ q117)
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q59) (@Eq.refl Bool true)
   have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q18 rfl
   have q121 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q57) rfl
   have q122 := Cash.Proof.mulL _ _ _ _ _ _ q120 q121 (@Cash.Proof.aj ℝ _ _ q74)
   let q123 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
   have q124 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q74) q123
   have q125 := Cash.Proof.heqMul _ _ _ q118 (Cash.Proof.mulL _ _ _ _ _ _ q122 q119 q124)
   have q126 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q51 q52 q55) q125 (@Cash.Proof.right0 ℝ _ _ q123 _ _ _ (@Cash.Proof.both ℝ _ _ _ _ q74 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q74)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q123))
   have q127 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨5129403514774600313, 0, 156249999999⟩) (⟨0, 5129403612430850313, 156249999999⟩) (⟨0, 5, 7⟩) rfl
   have q128 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 5, 7⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q129 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 148003298254, 3124⟩) (⟨148003303207, 0, 3124⟩) (⟨4953, 0, 3124⟩) rfl
   have q130 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨4953, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q74
   let q131 := Cash.Proof.node (Cash.Proof.leaf ⟨4953, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q74
   have q132 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5, 7⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q131
   have q133 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q127 q128) (Cash.Proof.right0 _ _ _ _ _ q129 q130) q132
   let q134 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5, 7⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q131
   have q135 := Cash.Proof.right0 _ _ _ _ _ q133 (@Cash.Proof.aj ℝ q8 q134 q123)
   have q136 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q33 q34 q37) q126 q135
   let q138 := Cash.Proof.pre (Band.ell b) 1 Cash.Proof.eps
   let q139 := Cash.Proof.leaf ⟨1, 0, 0⟩ q138
   let q140 := Cash.Proof.pre (Cash.L.Lg q139) 1 Cash.Proof.eps
   let q141 := Cash.Proof.leaf ⟨1, 0, 0⟩ q140
   let q142 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
   let q143 := Cash.Proof.leaf ⟨0, 1, 0⟩ q142
   let q144 := Cash.Proof.node q141 q143
   have q145 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 q139 _ _ (@Cash.Proof.normAtom ℝ _ _) (Cash.Proof.normNeg _ _ _ q91 q93) (@Cash.Proof.aj ℝ _ q139 _)) (And.left (band_ell b))
   have q146 := Cash.L.linkGiven _ _ _ q91 (@Cash.Proof.normAtom ℝ q8 (log q3))
   have q147 := @Cash.Proof.cLeaf ℝ q8 q92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q148 := Cash.Proof.left1 _ _ _ _ _ q147 (@Cash.Proof.azr ℝ q8 q139)
   have q149 := @Cash.Proof.cLeaf ℝ q8 q142 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q150 := @Cash.Proof.left1 ℝ _ q141 q143 (Cash.Proof.leaf ⟨1, 0, 0⟩ q142) Cash.Proof.z q141 q149 (@Cash.Proof.azr ℝ q8 q141)
   have q152 := fun (q137 : Cash.L.D q144 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q139) q146 q148 q150 _ _ 5 _ (@Cash.L.topD ℝ q8 q139) (Cash.L.refute _ _ q105) (Cash.L.packD _ _ q145) q137
     (@Eq.refl Bool true)
   have q153 := @Cash.L.unpackD ℝ q8 q144 Cash.Proof.Kind.ge (Cash.L.refute _ _ q152)
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 3⟩) (⟨3, 0, 3⟩) (@Cash.Proof.epsR ℝ q8 q140) rfl
   have q155 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 3⟩) (⟨0, 3, 3⟩) (@Cash.Proof.epsR ℝ q8 q142) (@Eq.refl Bool true)
   have q156 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨3, 0, 3⟩ q140) (Cash.Proof.leaf ⟨0, 3, 3⟩ q142)
   have q157 := Cash.Proof.hmul _ _ _ _ _ q153 (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q154 q155 q156)
   have q158 := @Cash.Proof.cLeaf ℝ q8 q140 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q160 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q161 := Cash.Proof.left0 _ _ _ _ _ q160 (@Cash.Proof.azl ℝ q8 q139)
   have q162 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Band.ell b)) q97 (@Cash.Proof.azr ℝ q8 q139)
   have q163 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q162 (Band.ell_pos b)
   have q164 := @Cash.L.topD ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q165 := @Cash.Proof.cLeaf ℝ q8 q138 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q166 := Cash.Proof.both _ _ _ _ _ _ _ q48 q165 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q167 := @Cash.Proof.cLeaf ℝ q8 q138 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q168 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (Band.ell b)) q167
   have q169 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q138)
   have q170 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) q168 q169
   have q171 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q170 (ell_one _ r)
   have q173 := fun (q159 : Cash.L.D q141 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q139) (@Cash.L.linkOne ℝ q8 Cash.L.Rules.realLaw) q161 (@Cash.Proof.azr ℝ q8 q141) 1 _ 6 _
     (Cash.L.packD _ _ q163) q164 (Cash.L.negD _ _ 5 q166 (Cash.L.packD _ _ q171)) q159 rfl
   have q174 := @Cash.L.unpackD ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q140) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q158 (Cash.L.refute _ _ q173))
   have q175 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 3⟩) (⟨0, 3, 3⟩) (@Cash.Proof.epsR ℝ q8 q140) rfl
   have q176 := Cash.Proof.hmul _ _ _ _ _ q174 (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 3⟩) rfl) q175
   have q177 := Cash.L.packD _ _ (@Cash.L.linkSame ℝ _ _ q68 _ q60 _ (@Cash.L.linkGiven ℝ _ _ _ q68 _ (@Cash.Proof.invOther ℝ _ q3 q3 _ q68 q91 q91 (@Cash.Proof.normAtom ℝ q8 q62)) (@Cash.Proof.normAtom ℝ _ _)) q66
     (@Cash.Proof.left0 ℝ _ q123 _ q60 _ _ q72 (@Cash.Proof.azl ℝ _ _)))
   let q178 := Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps
   have q179 := @Cash.Proof.cLeaf ℝ q8 q178 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q180 := Cash.Proof.both _ _ _ _ _ _ _ q72 q179 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q181 := Cash.Proof.leaf ⟨0, 1, 0⟩ q178
   have q182 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q60 q181) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q180 q177)
   have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 3⟩) (⟨3, 0, 3⟩) (@Cash.Proof.epsR ℝ q8 q59) rfl
   have q184 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 3⟩) (⟨0, 3, 3⟩) (@Cash.Proof.epsR ℝ q8 q178) rfl
   have q185 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨3, 0, 3⟩ q59) (Cash.Proof.leaf ⟨0, 3, 3⟩ q178)
   have q186 := Cash.Proof.heqMul _ _ _ q182 (Cash.Proof.mulL _ _ _ _ _ _ q183 q184 q185)
   have q187 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q176 q186 (@Cash.Proof.aj ℝ _ _ _)
   have q188 := @Cash.Proof.cLeaf ℝ q8 q142 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q189 := @Cash.Proof.normNeg ℝ _ (log q3) (Cash.Proof.leaf ⟨1, 0, 0⟩ q142) q143 (@Cash.Proof.normAtom ℝ q8 (log q3)) q188
   have q190 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q3⁻¹)) q179
   have q191 := Cash.Proof.normSub _ _ _ _ _ q189 q190 (@Cash.Proof.aj ℝ q8 q143 q181)
   have q192 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q191 (And.right (And.right (Cash.L.Rules.inv q3)))
   have q193 := @Cash.Proof.cLeaf ℝ q8 q178 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q194 := Cash.Proof.both _ _ _ _ _ _ _ q149 q193 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q195 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q142) (Cash.Proof.leaf ⟨1, 0, 0⟩ q178)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q194 (Cash.L.packD _ _ q192))
   have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 3⟩) (⟨3, 0, 3⟩) (@Cash.Proof.epsR ℝ q8 q142) rfl
   have q197 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 3⟩) (⟨3, 0, 3⟩) (@Cash.Proof.epsR ℝ q8 q178) rfl
   have q198 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨3, 0, 3⟩ q142) (Cash.Proof.leaf ⟨3, 0, 3⟩ q178)
   have q199 := Cash.Proof.heqMul _ _ _ q195 (Cash.Proof.mulL _ _ _ _ _ _ q196 q197 q198)
   have q200 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q187 q199 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q178 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q201 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q157 q200 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q140 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.cLeaf ℝ _ q142 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _))
   have q202 := @Cash.Proof.aLeaf ℝ q8 q59 (⟨0, 1, 0⟩) (⟨3, 0, 3⟩) (⟨0, 1, 3⟩) rfl
   have q203 := @Cash.Proof.aj ℝ q8 q134 (Cash.Proof.leaf ⟨0, 1, 3⟩ q59)
   have q204 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q136 q201 (Cash.Proof.left1 _ _ _ _ _ q202 q203)
   have q205 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q97 (@Cash.Proof.azr ℝ _ _)) pi
   have q206 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps)
   have q207 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) q206 (@Eq.refl Bool true)
   have q208 := Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q205)) (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 3⟩) rfl) q207
   let q209 := Cash.Proof.pre (DeskTheory.wt K) 1 q138
   have q210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q209) (@Eq.refl Bool true)
   have q211 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q59) rfl
   have q212 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps)
   have q213 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q212 rfl
   have q214 := @Cash.Proof.aj ℝ q8 q60 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps))
   let q215 := Cash.Proof.leaf ⟨2, 0, 0⟩ q209
   let q216 := Cash.Proof.node q60 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps))
   have q217 := Cash.Proof.mulL _ _ _ _ _ _ q210 (Cash.Proof.mulL _ _ _ _ _ _ q211 q213 q214) (@Cash.Proof.aj ℝ q8 q215 q216)
   have q218 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q8 q57) rfl
   have q219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q220 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q206 rfl
   have q221 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))
   let q222 := Cash.Proof.leaf ⟨0, 4, 0⟩ q57
   have q223 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))) q222
   have q224 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q219 q220 q221) q218 q223
   let q225 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))) q222
   let q226 := Cash.Proof.node q215 q216
   have q227 := Cash.Proof.mulL _ _ _ _ _ _ q224 q217 (@Cash.Proof.aj ℝ q8 q225 q226)
   have q228 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q229 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log (2 * π))) q228
   let q230 := Cash.Proof.pre q2 1 Cash.Proof.eps
   let q231 := Cash.Proof.leaf ⟨1, 0, 0⟩ q230
   have q232 := @Cash.Proof.ajs ℝ q8 q231 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))
   have q233 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q229 q232
   have q234 := @Cash.Proof.normAtom ℝ q8 eulerMascheroniConstant
   have q235 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q236 := @Cash.Proof.aj ℝ q8 q231 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps))
   have q237 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps)) (Cash.Proof.node q231 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps)))
   have q238 := Cash.Proof.normSub _ _ _ _ _ q233 (Cash.Proof.normNeg _ _ _ q234 q235) (Cash.Proof.left1 _ _ _ _ _ q236 q237)
   have q239 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q240 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q8 2) q239
   have q241 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q206 rfl
   have q242 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q230) rfl
   have q243 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q212 rfl
   have q244 := Cash.Proof.mulL _ _ _ _ _ _ q242 q243 (@Cash.Proof.aj ℝ _ _ _)
   have q245 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q230) (Cash.Proof.leaf ⟨0, 1, 1⟩
     (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps)))
   have q246 := Cash.Proof.normMul _ _ _ _ _ q238 q240 (Cash.Proof.mulL _ _ _ _ _ _ q241 q244 q245)
   have q247 := Cash.Proof.preL (DeskTheory.wt K) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q138)
   have q248 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q247 rfl
   let q249 := Cash.Proof.leaf ⟨1, 0, 0⟩ q209
   have q250 := @Cash.Proof.normMul ℝ _ (DeskTheory.wt K) (Band.ell b) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (DeskTheory.wt K) 1 Cash.Proof.eps)) q139 q249 (@Cash.Proof.normAtom ℝ q8 (DeskTheory.wt K)) (@Cash.Proof.normAtom ℝ q8
     (Band.ell b)) q248
   have q251 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q246) q250 (@Cash.Proof.left1 ℝ _ _ _ q249 _ _ (@Cash.Proof.ajs ℝ _ _ q249) (@Cash.Proof.aj ℝ _ _ _))
   have q252 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q8 2) q239
   have q253 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q60
   have q254 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (@Cash.Proof.normAtom ℝ _ _) q253
   have q255 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q256 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q59) rfl
   let q257 := Cash.Proof.leaf ⟨1, 0, 1⟩ q59
   have q258 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q257
   have q259 := Cash.Proof.normMul _ _ _ _ _ q254 q252 (Cash.Proof.mulL _ _ _ _ _ _ q255 q256 q258)
   have q260 := Cash.Proof.normAdd _ _ _ _ _ q251 (Eq.trans (@Cash.Rules.div_rule ℝ q8 q4 2) q259) (@Cash.Proof.both ℝ _ _ _ _ q257 _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.left1 ℝ _ q249 _ q257 _ _ (@Cash.Proof.ajs ℝ _ _ q257)
     (@Cash.Proof.aj ℝ _ q249 _)) (@Cash.Proof.aj ℝ _ _ _))
   have q261 := Eq.trans (@Cash.Rules.div_rule ℝ q8 q2 2) (@Cash.Proof.normMul ℝ _ q2 _ q231 _ _ (@Cash.Proof.normAtom ℝ q8 q2) q252 q242)
   have q262 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q57) rfl
   have q263 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 2) (@Cash.Proof.normAtom ℝ q8 q7) q262
   have q264 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 1⟩ q230) (Cash.Proof.leaf ⟨2, 0, 0⟩ q57)
   have q265 := @Cash.Proof.cLeaf ℝ q8 q57 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q266 := @Cash.Proof.cLeaf ℝ q8 q230 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q267 := Cash.Proof.both _ _ _ _ _ _ _ q265 q266 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q268 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q261 q263 q264) q267
   have q269 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps))
   have q270 := @Cash.Proof.aj ℝ q8 q257 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps))
   have q271 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q266 q269) q270
   let q272 := Cash.Proof.node q257 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps))
   have q273 := Cash.Proof.left1 _ _ _ _ _ q271 (@Cash.Proof.aj ℝ q8 q249 q272)
   let q274 := Cash.Proof.leaf ⟨0, 2, 0⟩ q57
   have q275 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))) q274
   have q276 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))) q274) (Cash.Proof.node q249 q272)
   have q277 := Cash.Proof.normSub _ _ _ _ _ q260 q268 (Cash.Proof.both _ _ _ _ _ _ _ q275 q273 q276)
   have q281 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q57) rfl
   have q282 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q283 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) q206 rfl
   have q284 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 3⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))
   have q285 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 3⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))) q58
   have q286 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q282 q283 q284) q281 q285
   have q287 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q209) rfl
   have q288 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q8 q59) rfl
   have q289 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) q212 rfl
   let q290 := Cash.Proof.leaf ⟨1, 0, 3⟩ q59
   have q291 := @Cash.Proof.aj ℝ q8 q290 (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps))
   let q292 := Cash.Proof.leaf ⟨1, 0, 1⟩ q209
   let q293 := Cash.Proof.node q290 (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps))
   have q294 := Cash.Proof.mulL _ _ _ _ _ _ q287 (Cash.Proof.mulL _ _ _ _ _ _ q288 q289 q291) (@Cash.Proof.aj ℝ q8 q292 q293)
   have q295 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 3⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))) q58) (Cash.Proof.node q292 q293)
   have q297 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) q252 q255
   have q298 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q299 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 1 2) q297) q298
   have q300 := Cash.Proof.normSub _ _ _ _ _ q234 q299 (@Cash.Proof.ajs ℝ _ _ _)
   have q301 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q300 one_half_lt_eulerMascheroniConstant
   have q302 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q303 := Cash.Proof.both _ _ _ _ _ _ _ q302 q235 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q304 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q212 rfl
   have q305 := Cash.Proof.mulL _ _ _ _ _ _ q219 q304 (@Cash.Proof.aj ℝ _ _ _)
   have q306 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q305 (Cash.L.negD _ _ 1 q303 (Cash.L.packD _ _ q301))
   have q307 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q308 := Cash.Proof.both _ _ _ _ _ _ _ q48 q307 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q309 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q308 q306)
   have q310 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q311 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 3⟩) q212 rfl
   have q312 := Cash.Proof.mulL _ _ _ _ _ _ q310 q311 (@Cash.Proof.aj ℝ _ _ _)
   have q313 := Cash.Proof.hmul _ _ _ _ _ q309 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 7⟩) rfl) q312
   have q314 := @Cash.Proof.cLeaf ℝ q8 q209 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q315 := @Cash.Proof.normNeg ℝ _ (DeskTheory.wt K * Band.ell b) q249 (Cash.Proof.leaf ⟨0, 1, 0⟩ q209) q250 q314
   have q316 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q209)
   have q317 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) q315 q316
   have q318 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q317 wt
   have q319 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q209) rfl
   let q320 := Cash.Proof.leaf ⟨0, 1, 1⟩ q209
   have q321 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q320
   have q322 := Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q318)) (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q255 q319 q321)
   have q323 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 7⟩) (⟨1, 0, 1⟩) (⟨3, 0, 7⟩) rfl
   have q324 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps)) q320
   have q325 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨3, 0, 7⟩ Cash.Proof.eps) (Cash.Proof.node q320 (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps)))
   have q326 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q313 q322 (Cash.Proof.both _ _ _ _ _ _ _ q323 q324 q325)
   have q327 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 3⟩) (⟨3, 0, 7⟩) (⟨5, 0, 7⟩) rfl
   have q328 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨5, 0, 7⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))
   have q329 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨5, 0, 7⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))) q58
   have q330 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q327 q328) q329
   have q331 := @Cash.Proof.cLeaf ℝ q8 q209 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q332 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps) (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
   have q333 := @Cash.Proof.left1 ℝ _ q290 (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps)) Cash.Proof.z q290 q332
     (@Cash.Proof.azr ℝ q8 q290)
   have q334 := Cash.Proof.both _ _ _ _ _ _ _ q331 q333 (@Cash.Proof.azl ℝ q8 q290)
   have q335 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨5, 0, 7⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))) q58) q290
   have q337 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨5, 0, 7⟩ Cash.Proof.eps) q58
   have q338 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨5, 0, 7⟩ Cash.Proof.eps)
   have q339 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
   have q340 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q339 q338) q337
   have q341 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨5, 0, 7⟩ Cash.Proof.eps) q58) q290
   have q343 := @Cash.Proof.cLeaf ℝ q8 q59 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
   have q344 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 5, 7⟩) (⟨5, 0, 7⟩) rfl
   have q345 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q346 := @Cash.Proof.cLeaf ℝ q8 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q347 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨4953, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q348 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4953, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q349 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q344 q345) (Cash.Proof.left1 _ _ _ _ _ q346 q347) q348
   have q350 := @Cash.Proof.azr ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4953, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q353 := fun (q1 : ¬(q2 - log (2 * π) - eulerMascheroniConstant) / 2 + DeskTheory.wt K * Band.ell b + q4 / 2 ≤ q2 / 2 + 2 * q7) => have q278 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q277 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q279 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q227 (Cash.L.packD _ _ q278) :); have q280 := (@Cash.L.unpackD ℝ q8 (Cash.Proof.node q225 q226) Cash.Proof.Kind.gt q279 :);
     have q296 := (Cash.Proof.hmul _ _ _ _ _ q280 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q286 q294 q295) :); have q336 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q296 q326
     (Cash.Proof.both _ _ _ _ _ _ _ q330 q334 q335) :); have q342 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q208 q336 (Cash.Proof.right0 _ _ _ _ _ q340 q341) :);
     have q351 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q204 q342 (Cash.Proof.both _ _ _ _ _ _ _ q349 q343 q350) :); have q352 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q351
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q112 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q352 :)
   exact Classical.byContradiction q353)

theorem coarse_target (b : Band) (r : b.b ≤ 2*b.a) :
    b.a * b.target K ≤ rdLog K / 2 + 10 := by
  apply (mul_le_mul_of_nonneg_left (target b r) b.pos.le).trans
  have h : b.a*b.mu ≤ 1 := (band_ell b).1.trans (ell_one b r)
  rw [←mul_assoc]
  generalize hp : b.a*b.mu = p at h ⊢
  have pp : 0 < p := hp ▸ mul_pos b.pos b.mu_pos
  have t : p * log (3/p) ≤ 3 := by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                    let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                    let q5 := Cash.Proof.pre p⁻¹ 1 Cash.Proof.eps
                                    let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                    let q7 := Cash.Proof.pre (log (3 / p)) 1 Cash.Proof.eps
                                    have q8 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q5) rfl
                                    have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 3) (@Cash.Proof.normAtom ℝ q3 (p⁻¹)) q8
                                    have q10 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 3 p) q9) (@Cash.Proof.normAtom ℝ q3 (log (3 / p)))
                                    let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                    have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q14 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p 1 Cash.Proof.eps))
                                    have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p) q13 q14
                                    have q16 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q15 pp
                                    let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p 1 q7)
                                    have q19 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
                                    have q20 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                    have q21 := Cash.Proof.left0 _ _ _ _ _ q20 (@Cash.Proof.azl ℝ q3 q18)
                                    have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                    have q23 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                    have q24 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q3 (⟨3, 0, 0⟩) rfl) q22 q23
                                    have q25 := Cash.Proof.preL p _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q7)
                                    have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                    have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p) (@Cash.Proof.normAtom ℝ q3 (log (3 / p))) q26
                                    have q28 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                    have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 3) q28
                                    have q30 := @Cash.Proof.ajs ℝ q3 q18 (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps)
                                    have q32 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre p 1 q7) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q33 := Cash.Proof.both _ _ _ _ _ _ _ q20 q32 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q34 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                    have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ q3 (Cash.Proof.pre p 1 q7)) (@Eq.refl Bool true)
                                    have q36 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 2⟩ (Cash.Proof.pre p 1 q7))
                                    have q38 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q39 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre p 1 q7) (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                    have q40 := Cash.Proof.both _ _ _ _ _ _ _ q38 q39 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                    have q42 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps) q18
                                    have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 (Cash.Proof.pre p 1 q7)) rfl
                                    have q45 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let q46 := Cash.Proof.pre (Cash.L.Lg q18) 1 Cash.Proof.eps
                                    have q47 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q46)
                                    have q48 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q49 := @Cash.Proof.cLeaf ℝ q3 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q50 := Cash.Proof.both _ _ _ _ _ _ _ q48 q49 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
                                    have q52 := @Cash.L.topD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q51)
                                    have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                                    have q58 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨3, 0, 0⟩) rfl) q57 (@Cash.L.topD ℝ q3 q6)
                                    have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                                    have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
                                    have q61 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 3, 0⟩ q5) q12
                                    have q62 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q63 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                    have q64 := Cash.Proof.both _ _ _ _ _ _ _ q62 q63 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    let q67 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7))
                                      (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log p⁻¹) 1 Cash.Proof.eps))
                                    have q68 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p) (@Cash.Proof.normAtom ℝ q3 p) (@Cash.Proof.normAtom ℝ q3 (p⁻¹))
                                    have q69 := Cash.L.linkGiven _ _ _ q68 (@Cash.Proof.normAtom ℝ q3 (log p⁻¹))
                                    have q70 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                      (log p⁻¹) 1 Cash.Proof.eps))
                                    have q71 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log p⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q72 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ q12 _ _ q12 q45 (@Cash.Proof.azl ℝ _ q12)) q71 (@Cash.Proof.azr ℝ q3 q12)
                                    have q73 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q19 q69 q10 q8 q70 q72
                                    have q75 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 p))
                                    have q77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (p⁻¹)) q77 (@Cash.Proof.azr ℝ q3 q6)
                                    have q83 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre p 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q84 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 p) q83
                                    have q85 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p 1 Cash.Proof.eps))
                                    have q86 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q84 q85
                                    have q89 := fun (q82 : p ≤ 0) => have q87 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q86 q82 :); have q88 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q87) (Cash.L.negD _ _ 1 q83
                                      (Cash.L.packD _ _ q16)) :); (Cash.L.botD _ q88 :)
                                    have q90 := fun (q74 : Cash.L.D q6 6) => have q81 := (fun (q76 : 0 < p⁻¹) => have q79 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q78 q76 :); have q80 := (Cash.L.intersect _ 1 _
                                      (Cash.L.packD _ _ q79) q74 :); (Cash.L.botD _ q80 :) :); (Or.elim (And.left q75) q81 q89 :)
                                    have q91 := @Cash.L.weaken ℝ _ q6 1 3 rfl (Cash.L.refute _ _ q90)
                                    have q92 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨3, 0, 0⟩) rfl) q57 q91
                                    have q93 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log p⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q94 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q95 := Cash.Proof.both _ _ _ _ _ _ _ q48 q94 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q96 := Cash.Proof.both _ _ _ _ _ _ _ q95 q93 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q98 := fun (q66 : Cash.L.D q67 3) => Cash.L.orClash _ _ _ _ q73 q92 (Cash.L.negD _ _ _ q96 q66)
                                    have q99 := @Cash.L.unpackD ℝ q3 q67 Cash.Proof.Kind.eq (Cash.L.refute _ _ q98)
                                    let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log p) 1 Cash.Proof.eps)
                                    let q102 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps)) q51) q101
                                    have q103 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q3 p) (@Cash.Proof.normAtom ℝ q3 (log p))
                                    have q104 := @Cash.Proof.ajs ℝ q3 q101 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps))
                                    have q105 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log p) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q106 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q107 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q46)
                                    have q108 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q106 q47) q105 q107
                                    have q109 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q103 (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q12) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q18) q26 q104 q108
                                    have q111 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log p) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q112 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q113 := Cash.Proof.both _ _ _ _ _ _ _ q112 q49 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q114 := Cash.Proof.both _ _ _ _ _ _ _ q113 q111 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q122 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps))
                                    have q123 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps)) q101
                                    have q124 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q49 q122) q123
                                    have q125 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩
                                      (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps)) q101)
                                    have q127 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ q101 _ (@Cash.Proof.normAtom ℝ q3 (log p)) q111) (@Cash.Proof.normNeg ℝ _ _ _ _
                                      (@Cash.Proof.normAtom ℝ q3 (log p⁻¹)) q93) (@Cash.Proof.ajs ℝ _ _ _)) (And.right (And.right (Cash.L.Rules.inv p)))
                                    have q128 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ _ q101 _ _ _ q71 q105 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q127)
                                    have q129 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log p⁻¹) 1 Cash.Proof.eps)) q101) Cash.Proof.Kind.eq q128
                                    have q130 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (log p⁻¹) 1 Cash.Proof.eps)
                                    have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q130 rfl
                                    have q132 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (log p) 1 Cash.Proof.eps)
                                    have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q132 rfl
                                    have q134 := Cash.Proof.mulL _ _ _ _ _ _ q131 q133 (@Cash.Proof.aj ℝ _ _ _)
                                    have q135 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p⁻¹) 1 Cash.Proof.eps))
                                    have q136 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p⁻¹) 1 Cash.Proof.eps))
                                    have q137 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q111 q135) q136
                                    have q138 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩
                                      (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p⁻¹) 1 Cash.Proof.eps)))
                                    have q141 := Cash.Proof.both _ _ _ _ _ _ _ q94 q112 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q143 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q144 := Cash.Proof.both _ _ _ _ _ _ _ q143 q106 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
                                    have q148 := Cash.Proof.mulL _ _ _ _ _ _ q57 q147 (@Cash.Proof.aj ℝ _ _ _)
                                    let q151 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 3, 0⟩ q5)
                                    have q152 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q153 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨3, 0, 0⟩ q5)
                                    have q154 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨3, 0, 0⟩) rfl) q57 (Cash.L.refute _ _ q90)
                                    have q155 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                    have q156 := Cash.Proof.both _ _ _ _ _ _ _ q38 q155 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q158 := @Cash.L.topD ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                    have q164 := Cash.Proof.both _ _ _ _ _ _ _ q156 q143 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q165 := Cash.L.linkNeg _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.both ℝ _ _ q12 _ _ _ _ _ q155 q143 (@Cash.Proof.azl ℝ q3 Cash.Proof.z))
                                    have q166 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨3, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                                    have q167 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q152 q153) q166
                                    have q168 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 0⟩ q5) q12)) 1 Cash.Proof.eps))
                                    have q169 := @Cash.L.topD ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 0⟩ q5) q12)) 1 Cash.Proof.eps))
                                    have q171 := fun (q1 : ¬p * log (3 / p) ≤ 3) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q27 q29 q30) (Cash.Proof.negLE _ _ _ q1) :);
                                      have q37 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q34 q35 q36) (Cash.L.negD _ _ 1 q33 (Cash.L.packD _ _ q31)) :);
                                      have q44 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q3 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q41 q43 q42) (Cash.L.negD _ _ _ q40 q37) :); have q54 := (fun (q17 : Cash.L.D q18 6) =>
                                      Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q18) q19 q21 (Cash.Proof.left0 _ _ _ _ _ q45 q47) _ _ _ 7 q17 q24 q44 (Cash.L.negD _ _ _ q50 q52)
                                      (@Eq.refl Bool true) :); have q56 := (fun (q11 : Cash.L.D q12 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ q7 _ _ _ _ (@Cash.Proof.preL ℝ _ p _ q7 q7 1
                                      (@Cash.Proof.epsL ℝ _ q7)) rfl) 1 _ _ (Cash.L.packD _ _ q16) q11 (Cash.L.refute _ _ q54) rfl :); have q110 := (@Cash.L.weaken ℝ _ q18 1 3 rfl (Cash.L.refute _ _ q54) :); have q116 := (fun
                                      (q100 : Cash.L.D q102 3) => Cash.L.orClash _ _ _ _ q109 q110 (Cash.L.negD _ _ _ q114 q100) :); have q117 := (@Cash.L.unpackD ℝ q3 q102 Cash.Proof.Kind.eq (Cash.L.refute _ _ q116) :); have q120 := (fun
                                      (q118 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q51) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                      (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q18) q19 q21 (Cash.Proof.left0 _ _ _ _ _ q45 q47) _ _ _ 6 (@Cash.L.topD ℝ q3 q18) q24 q44 (@Cash.L.negD ℝ _ _ _ 5 q50 q118) rfl :);
                                      have q121 := (@Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                      ⟨1, 0, 0⟩ q46)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q50 (Cash.L.refute _ _ q120)) :); have q126 := (Cash.Proof.hadd _ _ _ _ _ q117 q121 (Cash.Proof.right1 _ _ _ _ _ q124 q125) :);
                                      have q139 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q126 (Cash.Proof.heqMul _ _ _ q129 q134) (Cash.Proof.left1 _ _ _ _ _ q137 q138) :);
                                      have q140 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q99 q139 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q48 (@Cash.Proof.azl ℝ _ _))
                                      (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q93 q122) (@Cash.Proof.aj ℝ _ _ _)) :); have q142 := (Cash.L.negD _ _ 1 q141 (Cash.L.packD _ Cash.Proof.Kind.gt q140) :); have q146 := (fun (q4 : Cash.L.D
                                      (Cash.Proof.node q6 (Cash.Proof.leaf ⟨0, 1, 2⟩ q7)) 5) => have q65 := (Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q3 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q59 q60 q61)
                                      (Cash.L.negD _ _ _ q64 q4) :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) q10 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q5 _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                      (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q7 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) _ _ _ 1 (Cash.L.refute _ _ q56) q58 q65 (Cash.L.negD _ _ 2 q144 q142) rfl :) :);
                                      have q149 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨3, 0, 0⟩) rfl) q148 (Cash.L.refute _ _ q146) :); have q160 := (fun (q157 : Cash.L.D q151 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q10
                                      (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q152 q153) (@Cash.Proof.azr ℝ q3 q12) _ _ 6 _ q154 q158 (@Cash.L.negD ℝ _ q151 _ 5 q156 q157) (Cash.L.refute _ _ q56) rfl :);
                                      have q161 := (@Cash.L.weaken ℝ _ q151 2 3 rfl (Cash.L.refute _ _ q160) :); have q163 := (fun (q150 : Cash.L.D (Cash.Proof.node q151 q12) 5) => Cash.L.tangent _ _ _ _ q10
                                      (Cash.Proof.left0 _ _ _ _ _ q152 q153) (@Cash.Proof.left1 ℝ _ _ _ q12 _ _ q94 (@Cash.Proof.azr ℝ _ _)) q154 (Cash.L.negD _ _ _ q156 q161) (@Cash.L.negD ℝ _ _ _ 5
                                      (@Cash.Proof.both ℝ _ q151 q12 _ _ _ _ _ q156 q143 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) q150) :);
                                      (Cash.L.OrderBox.conflict _ _ _ _ _ _ q165 (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q167 q168 _ 1 1 _ q149 q23 (Cash.L.negD _ _ _ q164 (Cash.L.refute _ _ q163)) q169 (@Eq.refl Bool true) :)
                                    exact Classical.byContradiction q171)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q8 := fun (q1 : ¬p * (rdLog K / 2 + 2 * log (3 / p)) ≤ rdLog K / 2 + 10) => have q5 : (0 : ℝ) ≤ (rdLog K) := ((@rdLog_nonneg _ _ qi2) :);
     have q6 : ((rdLog K / 2 + 10) : ℝ) < (p * (rdLog K / 2 + 2 * log (3 / p))) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr q5) (sub_nonneg.mpr h)) + 4 * t + 2 * q6 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q8)


variable (t : Wing)
theorem Wing.ratio : t.b.b ≤ 2*t.b.a := by (set_option backward.isDefEq.respectTransparency false in
                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 15)
                                            have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                            have q10 := fun (q1 : ¬t.b.b ≤ 2 * t.b.a) => have q5 : (t.b.b : ℝ) ≤ (17 / 10 * t.b.a) := ((And.right (And.right (And.right (span t)))) :); have q6 : (0 : ℝ) < t.a := ((And.left (span t)) :);
                                              have q7 : ((2 * t.b.a) : ℝ) < t.b.b := ((not_le.mp q1) :); have q8 : ((t.a / 2) : ℝ) ≤ t.b.a := ((And.left (And.right (span t))) :);
                                              (lt_irrefl _ (by linear_combination q5 + (3 / 20) * q6 + q7 + (3 / 10) * q8 : (0 : ℝ) < 0) :)
                                            exact Classical.byContradiction q10)

theorem Wing.target {p : ℝ} (pos : 0 < p) (small : p ≤ 1) (lo : p ≤ t.p) :
    t.a * t.b.target K ≤ t.p * (rdLog K / 2 + 4 * log (3/p)) := by
  apply (mul_le_mul_of_nonneg_left (Protocols.target t.b t.ratio) t.scale.freq.le).trans
  rw [←mul_assoc,←Wing.p]
  apply mul_le_mul_of_nonneg_left _ (price t).1.le
  have h : p ≤ 2 * (t.b.a*t.b.mu) := by
    apply lo.trans
    rw [Wing.p]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q7 := fun (q1 : ¬t.a * Band.mu t.b ≤ 2 * (t.b.a * Band.mu t.b)) => have q3 : (0 : ℝ) < (Band.mu t.b) := ((Band.mu_pos t.b) :); have q4 : ((t.a / 2) : ℝ) ≤ t.b.a := ((And.left (And.right (span t))) :);
       have q5 : ((2 * (t.b.a * Band.mu t.b)) : ℝ) < (t.a * Band.mu t.b) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination 2 * (mul_nonneg (le_of_lt (sub_pos.mpr q3)) (sub_nonneg.mpr q4)) + q5 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q7)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := rdLog K
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q5 := t.b.a * Band.mu t.b
   let q6 := log (3 / q5)
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q9 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q10 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
   have q11 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨198120, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198120, 0, 0⟩) q11 rfl
   have q13 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q13 rfl
   have q15 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 198120, 0⟩) (⟨198120, 0, 0⟩) rfl
   have q16 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨125000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q17 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 0⟩) rfl) q12 q14 (Cash.Proof.left0 _ _ _ _ _ q15 q16) (@Eq.refl Bool true)
   have q18 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨125000, 0, 0⟩) (⟨0, 125000, 0⟩) rfl
   have q19 := Cash.Proof.both _ _ _ _ _ _ _ q15 q18 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q20 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨198120, 0, 0⟩) (⟨1, 0, 198119⟩) (⟨1, 0, 0⟩) q20 rfl
   have q22 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 125000, 0⟩) (⟨1, 0, 198119⟩) (⟨0, 3125, 4952⟩) q22 rfl
   have q24 := Cash.Proof.mulL _ _ _ _ _ _ q21 q23 (@Cash.Proof.aj ℝ _ _ _)
   have q25 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 198119⟩) rfl) q24 (Cash.L.negD _ _ 1 q19 (Cash.L.packD _ _ q17))
   have q26 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q27 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) rfl
   have q28 := Cash.Proof.both _ _ _ _ _ _ _ q26 q27 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q29 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3125, 0, 4952⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q28 q25)
   have q30 := @Cash.Proof.hpos ℝ q8 (⟨100000000, 0, 69314718⟩) rfl
   have q31 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q32 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q33 := Cash.L.log2Upper _ _ q9 (Cash.Proof.left1 _ _ _ _ _ q31 q32)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q20 rfl
   have q36 := Cash.Proof.mulL _ _ _ _ _ _ q34 q35 (@Cash.Proof.aj ℝ _ _ _)
   have q37 := Cash.L.posScaleD _ _ _ 1 q30 q36 (Cash.L.packD _ _ q33)
   have q38 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q37
   have q39 := @Cash.Proof.hpos ℝ q8 (⟨365945050289258099, 0, 20637499999⟩) rfl
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨365945050289258099, 0, 20637499999⟩) (⟨365945050289258099, 0, 20637499999⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨365945050289258099, 0, 20637499999⟩) (⟨0, 42235768168, 1650⟩) q20 rfl
   have q42 := Cash.Proof.mulL _ _ _ _ _ _ q40 q41 (@Cash.Proof.aj ℝ _ _ _)
   let q44 := Cash.Proof.pre (log (3 / p)) 1 Cash.Proof.eps
   let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
   let q46 := Cash.Proof.node q45 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q47 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre p⁻¹ 1 Cash.Proof.eps)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q47 rfl
   have q49 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 3) (@Cash.Proof.normAtom ℝ q8 (p⁻¹)) q48
   have q50 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 3 p) q49) (@Cash.Proof.normAtom ℝ q8 (log (3 / p)))
   have q51 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q8 p) (@Cash.Proof.normAtom ℝ q8 p) (@Cash.Proof.normAtom ℝ q8 (p⁻¹))
   have q52 := Cash.L.linkGiven _ _ _ q51 (@Cash.Proof.normAtom ℝ q8 (log p⁻¹))
   have q53 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log p⁻¹) 1 Cash.Proof.eps))
   have q54 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (log p⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q55 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q56 := Cash.Proof.both _ _ _ _ _ _ _ q54 q55 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q57 := Cash.Proof.left1 _ _ _ _ _ q56 (@Cash.Proof.azr ℝ q8 q45)
   have q58 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q10 q52 q50 q48 q53 q57
   have q59 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre p⁻¹ 1 Cash.Proof.eps)
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q59 rfl
   let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p⁻¹ 1 Cash.Proof.eps)
   have q63 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 p))
   have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (p⁻¹)) q65 (@Cash.Proof.azr ℝ q8 q62)
   let q71 := Cash.Proof.pre p 1 Cash.Proof.eps
   have q72 := @Cash.Proof.cLeaf ℝ q8 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q73 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 p) q72
   have q74 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q71)
   have q75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q73 q74
   have q77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q78 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q71)
   have q79 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 p) q77 q78
   have q80 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q79 pos
   have q82 := fun (q70 : p ≤ 0) => have q76 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q75 q70 :); have q81 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q76) (Cash.L.negD _ _ 1 q72 (Cash.L.packD _ _ q80)) :); (Cash.L.botD _ q81 :)
   have q83 := fun (q61 : Cash.L.D q62 6) => have q69 := (fun (q64 : 0 < p⁻¹) => have q67 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q66 q64 :); have q68 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q67) q61 :);
     (Cash.L.botD _ q68 :) :); (Or.elim (And.left q63) q69 q82 :)
   have q84 := @Cash.L.weaken ℝ _ q62 1 3 rfl (Cash.L.refute _ _ q83)
   have q85 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 0⟩) rfl) q60 q84
   have q86 := fun (q43 : Cash.L.D q46 3) => Cash.L.orClash _ _ _ _ q58 q85 q43
   have q87 := @Cash.L.unpackD ℝ q8 q46 Cash.Proof.Kind.eq (Cash.L.refute _ _ q86)
   have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6250, 0, 4952⟩) (⟨6250, 0, 4952⟩) (@Cash.Proof.epsR ℝ q8 q44) rfl
   have q89 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (log p⁻¹) 1 Cash.Proof.eps)
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6250, 0, 4952⟩) (⟨0, 6250, 4952⟩) q89 rfl
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6250, 0, 4952⟩) (⟨0, 6250, 4952⟩) q22 rfl
   have q92 := Cash.Proof.mulL _ _ _ _ _ _ q90 q91 (@Cash.Proof.aj ℝ _ _ _)
   have q93 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨6250, 0, 4952⟩ q44) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6250, 4952⟩ (Cash.Proof.pre (log p⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 6250, 4952⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q94 := Cash.Proof.heqMul _ _ _ q87 (Cash.Proof.mulL _ _ _ _ _ _ q88 q92 q93)
   have q95 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q38 q39 q42) q94 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   let q96 := Cash.Proof.pre (log p) 1 Cash.Proof.eps
   have q97 := @Cash.Proof.cLeaf ℝ q8 q96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q98 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log p)) q97
   have q99 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (log p⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q100 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log p⁻¹)) q99
   have q101 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q96) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p⁻¹) 1 Cash.Proof.eps))
   have q102 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q98 q100 q101) (And.right (And.right (Cash.L.Rules.inv p)))
   have q103 := @Cash.Proof.cLeaf ℝ q8 q96 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q104 := Cash.Proof.both _ _ _ _ _ _ _ q103 q54 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q105 := Cash.Proof.leaf ⟨1, 0, 0⟩ q96
   have q106 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q105 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log p⁻¹) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q104 (Cash.L.packD _ _ q102))
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6250, 0, 4952⟩) (⟨6250, 0, 4952⟩) (@Cash.Proof.epsR ℝ q8 q96) rfl
   have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6250, 0, 4952⟩) (⟨6250, 0, 4952⟩) q89 rfl
   have q109 := Cash.Proof.mulL _ _ _ _ _ _ q107 q108 (@Cash.Proof.aj ℝ _ _ _)
   let q111 := Cash.Proof.pre t.b.a 1 (Cash.Proof.pre (Band.mu t.b) 1 Cash.Proof.eps)
   let q112 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ q111)) 1 Cash.Proof.eps
   let q113 := Cash.Proof.leaf ⟨1, 0, 0⟩ q112
   let q114 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
   let q115 := Cash.Proof.node q113 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q114))
   have q116 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Band.mu t.b) 1 Cash.Proof.eps)
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t.b.a _ _ _ 1 q116) rfl
   have q118 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 t.b.a) (@Cash.Proof.normAtom ℝ q8 (Band.mu t.b)) q117
   have q119 := Cash.L.linkGiven _ _ _ q118 (@Cash.Proof.normAtom ℝ q8 (log q5))
   have q120 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q111) rfl
   have q121 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ q111)
   let q122 := Cash.Proof.leaf ⟨1, 0, 0⟩ q114
   have q123 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q122
   have q124 := @Cash.Proof.cLeaf ℝ q8 q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q125 := Cash.Proof.both _ _ _ _ _ _ _ q31 q124 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q126 := Cash.Proof.left1 _ _ _ _ _ q125 (@Cash.Proof.azr ℝ q8 q113)
   have q127 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q9 q119 q121 q120 q123 q126
   have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q111) rfl
   let q130 := Cash.Proof.leaf ⟨1, 0, 0⟩ q111
   have q131 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 t.b.a) q77 (@Cash.Proof.azr ℝ _ _)) (Band.pos t.b)
   have q132 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Band.mu t.b)) q77 (@Cash.Proof.azr ℝ _ _)) (Band.mu_pos t.b)
   have q134 := fun (q129 : Cash.L.D q130 6) => Cash.L.Product.conflict _ _ _ q117 1 1 _ (Cash.L.packD _ _ q131) (Cash.L.packD _ _ q132) q129 rfl
   have q135 := @Cash.L.weaken ℝ _ q130 1 3 rfl (Cash.L.refute _ _ q134)
   have q136 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q128 q135
   have q137 := fun (q110 : Cash.L.D q115 3) => Cash.L.orClash _ _ _ _ q127 q136 q110
   have q138 := @Cash.L.unpackD ℝ q8 q115 Cash.Proof.Kind.eq (Cash.L.refute _ _ q137)
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3125, 4952⟩) (⟨0, 3125, 4952⟩) (@Cash.Proof.epsR ℝ q8 q112) rfl
   have q140 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) q20 rfl
   have q141 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) (@Cash.Proof.epsR ℝ q8 q114) rfl
   have q142 := Cash.Proof.mulL _ _ _ _ _ _ q140 q141 (@Cash.Proof.aj ℝ _ _ _)
   have q143 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 3125, 4952⟩ q112) (Cash.Proof.node (Cash.Proof.leaf ⟨3125, 0, 4952⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨3125, 0, 4952⟩ q114))
   have q144 := Cash.Proof.heqMul _ _ _ q138 (Cash.Proof.mulL _ _ _ _ _ _ q139 q142 q143)
   have q145 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q106 q109) q144 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q146 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q147 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q8 2) q146
   have q148 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre q2 1 Cash.Proof.eps)
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q148 rfl
   have q150 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q147 q149
   have q151 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre q6 1 Cash.Proof.eps)
   have q152 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q151 (@Eq.refl Bool true)
   have q153 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 2) (@Cash.Proof.normAtom ℝ q8 q6) q152
   have q154 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps))
   have q155 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 q2 2) q150) q153 q154
   have q156 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q44) rfl
   have q157 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 4) (@Cash.Proof.normAtom ℝ q8 (log (3 / p))) q156
   have q158 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ q44)
   have q159 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 q2 2) q150) q157 q158
   have q160 := @Cash.Proof.cLeaf ℝ q8 q44 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q161 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q162 := Cash.Proof.both _ _ _ _ _ _ _ q160 q161 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q163 := Cash.Proof.normSub _ _ _ _ _ q155 (Cash.Proof.normNeg _ _ _ q159 q162) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) q161 (@Cash.Proof.azr ℝ _ _))
   have q165 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q8 q44) rfl
   have q166 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre q6 1 Cash.Proof.eps)
   have q167 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q166 (@Eq.refl Bool true)
   let q168 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps)
   have q169 := @Cash.Proof.aj ℝ q8 q168 (Cash.Proof.leaf ⟨0, 2, 0⟩ q44)
   have q172 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨3125, 0, 4952⟩) (⟨0, 6250, 4952⟩) (@Cash.Proof.epsR ℝ q8 q44) rfl
   have q173 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3125, 0, 4952⟩) (⟨3125, 0, 4952⟩) q166 rfl
   have q174 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨3125, 0, 4952⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 6250, 4952⟩ q44)
   have q176 := @Cash.Proof.hpos ℝ q8 (⟨50000000, 0, 34657358⟩) rfl
   have q177 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q178 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q179 := Cash.L.log2Lower _ _ q9 (Cash.Proof.left0 _ _ _ _ _ q177 q178)
   have q180 := Cash.Proof.both _ _ _ _ _ _ _ q177 q26 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q181 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q182 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q20 rfl
   have q183 := Cash.Proof.mulL _ _ _ _ _ _ q181 q182 (@Cash.Proof.aj ℝ _ _ _)
   have q184 := Cash.L.posScaleD _ _ _ 2 q176 q183 (Cash.L.negD _ _ 1 q180 (Cash.L.packD _ _ q179))
   have q185 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q186 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q187 := Cash.Proof.both _ _ _ _ _ _ _ q185 q186 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q188 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q187 q184)
   have q189 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨365945050289258099, 0, 20637499999⟩) (⟨0, 365945050289258099, 20637499999⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q190 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨365945050289258099, 0, 20637499999⟩) (⟨126707306332, 0, 4952⟩) q20 rfl
   have q191 := Cash.Proof.mulL _ _ _ _ _ _ q189 q190 (@Cash.Proof.aj ℝ _ _ _)
   have q193 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 p) (@Cash.Proof.normAtom ℝ q8 (log p))
   have q194 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q195 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q71)
   have q196 := @Cash.L.topD ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q197 := @Cash.Proof.cLeaf ℝ q8 q71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q198 := Cash.Proof.both _ _ _ _ _ _ _ q185 q197 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q199 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ p _ _ _ (@Cash.Proof.normOne ℝ _) q73 (@Cash.Proof.aj ℝ _ _ _)) small
   have q201 := fun (q192 : Cash.L.D q105 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q193 (@Cash.L.linkOne ℝ q8 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q194 q195) (@Cash.Proof.azr ℝ q8 q105) 1 _ 6 _ (Cash.L.packD _ _ q80) q196
     (Cash.L.negD _ _ 5 q198 (Cash.L.packD _ _ q199)) q192 rfl
   have q202 := @Cash.L.unpackD ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q96) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q97 (Cash.L.refute _ _ q201))
   have q203 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3125, 0, 4952⟩) (⟨0, 3125, 4952⟩) (@Cash.Proof.epsR ℝ q8 q96) rfl
   have q204 := Cash.Proof.hmul _ _ _ _ _ q202 (@Cash.Proof.hpos ℝ q8 (⟨3125, 0, 4952⟩) rfl) q203
   have q205 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q188 q39 q191) q204 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q207 := @Cash.Proof.aLeaf ℝ q8 q96 (⟨6250, 0, 4952⟩) (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) rfl
   have q208 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨3125, 0, 4952⟩ q96) (Cash.Proof.leaf ⟨0, 3125, 4952⟩ q112)
   have q209 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3125, 0, 4952⟩) (⟨126707306332, 0, 4952⟩) (⟨42235769819, 0, 1650⟩) rfl
   have q210 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨42235769819, 0, 1650⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3125, 0, 4952⟩ q114)
   have q211 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 6250, 4952⟩ q44) (Cash.Proof.node (Cash.Proof.leaf ⟨42235769819, 0, 1650⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨3125, 0, 4952⟩ q114))
   have q212 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q209 q210) q211
   have q213 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨3125, 0, 4952⟩ q96) (Cash.Proof.leaf ⟨0, 3125, 4952⟩ q112)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6250, 4952⟩ q44) (Cash.Proof.node (Cash.Proof.leaf
     ⟨42235769819, 0, 1650⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3125, 0, 4952⟩ q114)))
   have q214 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q207 q208) q212 q213
   have q215 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 365945050289258099, 20637499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨3125, 0, 4952⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨3125, 0, 4952⟩ q96) (Cash.Proof.leaf ⟨0, 3125, 4952⟩ q112)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6250, 4952⟩ q44) (Cash.Proof.node (Cash.Proof.leaf ⟨42235769819, 0, 1650⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3125, 0, 4952⟩ q114))))
   have q216 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 365945050289258099, 20637499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨3125, 0, 4952⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps))) (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.leaf ⟨3125, 0, 4952⟩ q96) (Cash.Proof.leaf ⟨0, 3125, 4952⟩ q112)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6250, 4952⟩ q44) (Cash.Proof.node (Cash.Proof.leaf ⟨42235769819, 0, 1650⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3125, 0, 4952⟩ q114))))) (Cash.Proof.leaf ⟨6250, 0, 4952⟩ (Cash.Proof.pre (log p⁻¹) 1 Cash.Proof.eps))
   have q217 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q214 q215) q216
   have q219 := @Cash.Proof.cLeaf ℝ q8 q44 (⟨6250, 0, 4952⟩) (⟨0, 6250, 4952⟩) rfl
   have q220 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 42235768168, 1650⟩) (⟨42235769819, 0, 1650⟩) (⟨1, 0, 0⟩) rfl
   have q221 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3125, 0, 4952⟩ q114)
   have q222 := @Cash.Proof.azl ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3125, 0, 4952⟩ q114))
   have q223 := Cash.Proof.both _ _ _ _ _ _ _ q219 (Cash.Proof.right0 _ _ _ _ _ q220 q221) q222
   have q224 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨3125, 0, 4952⟩ q96) (Cash.Proof.leaf ⟨0, 3125, 4952⟩ q112)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3125, 0, 4952⟩ q114))
   have q225 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨365945050289258099, 0, 20637499999⟩) (⟨0, 365945050289258099, 20637499999⟩) rfl
   have q226 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨3125, 0, 4952⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps))
   have q227 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨3125, 0, 4952⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨3125, 0, 4952⟩ q96) (Cash.Proof.leaf ⟨0, 3125, 4952⟩ q112)) (Cash.Proof.node
     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3125, 0, 4952⟩ q114)))
   have q228 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q225 q226) (Cash.Proof.right1 _ _ _ _ _ q223 q224) q227
   have q229 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (log p⁻¹) 1 Cash.Proof.eps) (⟨0, 6250, 4952⟩) (⟨6250, 0, 4952⟩) rfl
   have q230 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 6250, 4952⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q231 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨3125, 0, 4952⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨3125, 0, 4952⟩ q96) (Cash.Proof.leaf ⟨0, 3125, 4952⟩ q112))
     (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3125, 0, 4952⟩ q114)))) (Cash.Proof.leaf ⟨0, 6250, 4952⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q232 := Cash.Proof.both _ _ _ _ _ _ _ q228 (Cash.Proof.left0 _ _ _ _ _ q229 q230) q231
   let q235 := Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps
   let q236 := Cash.Proof.node q168 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q235) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q237 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre q5⁻¹ 1 Cash.Proof.eps)
   have q238 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q237 (@Eq.refl Bool true)
   have q239 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 3) (@Cash.Proof.normAtom ℝ q8 (q5⁻¹)) q238
   have q240 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 3 q5) q239) (@Cash.Proof.normAtom ℝ q8 q6)
   have q241 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q5 q5 q130 _ q118 q118 (@Cash.Proof.normAtom ℝ q8 (q5⁻¹))) (@Cash.Proof.normAtom ℝ _ _)
   have q242 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q235)
   have q243 := @Cash.Proof.cLeaf ℝ q8 q235 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q244 := Cash.Proof.both _ _ _ _ _ _ _ q243 q55 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q245 := Cash.Proof.left1 _ _ _ _ _ q244 (@Cash.Proof.azr ℝ q8 q168)
   have q246 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q10 q241 q240 q238 q242 q245
   let q248 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5⁻¹ 1 Cash.Proof.eps)
   have q249 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q5))
   have q251 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (q5⁻¹)) q65 (@Cash.Proof.azr ℝ q8 q248)
   have q256 := @Cash.Proof.cLeaf ℝ q8 q111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q257 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q111)
   have q258 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (Cash.Proof.normNeg _ _ _ q118 q256) q257
   have q261 := fun (q255 : q5 ≤ 0) => have q259 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q258 q255 :); have q260 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q259) (@Cash.L.negD ℝ _ q130 _ 1 q256 (Cash.L.refute _ _ q134)) :);
     (Cash.L.botD _ q260 :)
   have q262 := fun (q247 : Cash.L.D q248 6) => have q254 := (fun (q250 : 0 < q5⁻¹) => have q252 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q251 q250 :); have q253 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q252) q247 :);
     (Cash.L.botD _ q253 :) :); (Or.elim (And.left q249) q254 q261 :)
   have q263 := @Cash.L.weaken ℝ _ q248 1 3 rfl (Cash.L.refute _ _ q262)
   have q264 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre q5⁻¹ 1 Cash.Proof.eps)
   have q265 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q264 (@Eq.refl Bool true)
   have q266 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 0⟩) rfl) q265 q263
   have q267 := fun (q234 : Cash.L.D q236 3) => Cash.L.orClash _ _ _ _ q246 q266 q234
   have q268 := @Cash.L.unpackD ℝ q8 q236 Cash.Proof.Kind.eq (Cash.L.refute _ _ q267)
   have q269 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3125, 4952⟩) (⟨0, 3125, 4952⟩) q166 rfl
   have q270 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) (@Cash.Proof.epsR ℝ q8 q235) rfl
   have q271 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) q22 rfl
   have q272 := Cash.Proof.mulL _ _ _ _ _ _ q270 q271 (@Cash.Proof.aj ℝ _ _ _)
   have q273 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 3125, 4952⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨3125, 0, 4952⟩ q235) (Cash.Proof.leaf ⟨3125, 0, 4952⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q274 := Cash.Proof.heqMul _ _ _ q268 (Cash.Proof.mulL _ _ _ _ _ _ q269 q272 q273)
   have q275 := @Cash.Proof.cLeaf ℝ q8 q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q276 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q5)) q275
   have q277 := @Cash.Proof.cLeaf ℝ q8 q235 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q278 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q277
   have q279 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q114) (Cash.Proof.leaf ⟨0, 1, 0⟩ q235)
   have q280 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q276 q278 q279) (And.right (And.right (Cash.L.Rules.inv q5)))
   have q281 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ q122 _ _ _ _ q124 q243 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (Cash.L.packD _ _ q280)
   have q282 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q122 (Cash.Proof.leaf ⟨1, 0, 0⟩ q235)) Cash.Proof.Kind.eq q281
   have q283 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3125, 4952⟩) (⟨0, 3125, 4952⟩) (@Cash.Proof.epsR ℝ q8 q114) rfl
   have q284 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3125, 4952⟩) (⟨0, 3125, 4952⟩) (@Cash.Proof.epsR ℝ q8 q235) rfl
   have q285 := Cash.Proof.mulL _ _ _ _ _ _ q283 q284 (@Cash.Proof.aj ℝ _ _ _)
   have q286 := Cash.Proof.hadd _ _ _ _ _ q274 (Cash.Proof.heqMul _ _ _ q282 q285) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q235 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q288 := Cash.Proof.left0 _ _ _ _ _ q103 (@Cash.Proof.azl ℝ q8 q113)
   have q289 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ p _ _ _ (@Cash.Proof.normMul ℝ _ _ q5 _ q130 _ (@Cash.Proof.normNat ℝ q8 2) q118 q120) q73 (@Cash.Proof.aj ℝ _ _ _)) h
   have q290 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q111) rfl
   have q291 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q71) rfl
   have q292 := @Cash.Proof.aj ℝ q8 q130 (Cash.Proof.leaf ⟨0, 1, 1⟩ q71)
   have q293 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q290 q291 q292) (Cash.L.packD _ _ q289)
   have q294 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q71) rfl
   have q295 := Cash.Proof.mulL _ _ _ _ _ _ q128 q294 (@Cash.Proof.aj ℝ _ _ _)
   have q296 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q295 q293
   have q297 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨2, 0, 0⟩ q111)
   have q298 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q128 (@Cash.L.topD ℝ q8 q130)
   have q299 := @Cash.Proof.cLeaf ℝ q8 q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q300 := Cash.Proof.both _ _ _ _ _ _ _ q97 q299 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q302 := fun (q287 : Cash.L.D (Cash.Proof.node q105 (Cash.Proof.leaf ⟨0, 1, 0⟩ q112)) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q121 q193 (Cash.Proof.left1 _ _ _ _ _ q197 q297) q288 _ 1 _ 2 q298 (Cash.L.packD _ _ q80) q296
     (Cash.L.negD _ _ _ q300 q287) (@Eq.refl Bool true)
   have q303 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q96) q113) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q300 (Cash.L.refute _ _ q302))
   have q304 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3125, 0, 4952⟩) (⟨3125, 0, 4952⟩) (@Cash.Proof.epsR ℝ q8 q112) rfl
   have q305 := Cash.Proof.mulL _ _ _ _ _ _ q203 q304 (@Cash.Proof.aj ℝ _ _ _)
   have q306 := Cash.Proof.hmul _ _ _ _ _ q303 (@Cash.Proof.hpos ℝ q8 (⟨3125, 0, 4952⟩) rfl) q305
   have q307 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q286 q306 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q308 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre q6 1 Cash.Proof.eps) (⟨3125, 0, 4952⟩) (⟨0, 3125, 4952⟩) rfl
   have q309 := @Cash.Proof.cLeaf ℝ q8 q96 (⟨3125, 0, 4952⟩) (⟨0, 3125, 4952⟩) rfl
   have q310 := @Cash.Proof.cLeaf ℝ q8 q112 (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) rfl
   have q311 := Cash.Proof.both _ _ _ _ _ _ _ q309 q310 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q312 := @Cash.Proof.cLeaf ℝ q8 q114 (⟨3125, 0, 4952⟩) (⟨0, 3125, 4952⟩) rfl
   have q313 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q314 := Cash.Proof.both _ _ _ _ _ _ _ q311 (Cash.Proof.left1 _ _ _ _ _ q312 q313) q178
   have q315 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6250, 4952⟩) (⟨3125, 0, 4952⟩) (⟨0, 3125, 4952⟩) rfl
   have q316 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q308 q314 q178) q315 (@Cash.Proof.aj ℝ _ _ _)
   have q319 := fun (q1 : ¬q2 / 2 + 2 * q6 ≤ q2 / 2 + 4 * log (3 / p)) => have q164 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q163 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q170 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8
     (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q167 q165 q169) (Cash.L.packD _ _ q164) :); have q171 := (@Cash.L.unpackD ℝ q8 (Cash.Proof.node q168 (Cash.Proof.leaf ⟨0, 2, 0⟩ q44)) Cash.Proof.Kind.gt q170 :);
     have q175 := (Cash.Proof.hmul _ _ _ _ _ q171 (@Cash.Proof.hpos ℝ q8 (⟨3125, 0, 4952⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q173 q172 q174) :); have q206 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q175 q205
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q218 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q145 q206 q217 :); have q233 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q95 q218 q232 :);
     have q317 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q233 q307 q316 :); have q318 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q29 q317 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q31 (@Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q318 :)
   exact Classical.byContradiction q319)

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
