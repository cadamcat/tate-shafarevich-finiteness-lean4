-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Sink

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

variable {ι : K →+* F} {w : ℝ} {x : Batch P K}

theorem entropy_bound [Laws P] {t : Wing} (f : t.Fly ι w x)
    (big : 4 * HR.rad K ≤ exp w) :
    t.e x ≤ (w+1)/t.L := by
  have c := f.cubic.cap x.desk big
  rw [x.desk.H_inj x.inj,←lane_e] at c
  have e : x.e ≤ dimℚ K * (w+1) :=
    (le_of_mul_le_mul_left c (by (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1 qi2 qi3 _ _
                                  have q2 := @lane_pos _ _ (@Batch.lanes_ne _ _ qi2 S P K qi3 x)
                                  let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                  have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                    (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q2
                                  have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast (Fintype.card x.I)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q6 := @Cash.Proof.normAtom ℝ q3 (Nat.cast (Fintype.card x.I))
                                  have q7 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast (Fintype.card x.I)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q8 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (Fintype.card x.I)) 1 Cash.Proof.eps))
                                  have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q6 q7) q8
                                  have q12 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast (Fintype.card x.I)))) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (Cash.Proof.negLT _ _ _ q1) :); have q11 := (Cash.L.intersect _ 1 6
                                    (Cash.L.packD _ _ q4) (Cash.L.negD _ _ 5 q5 (Cash.L.packD _ _ q10)) :); (Cash.L.botD _ q11 :)
                                  exact Classical.byContradiction q12))).trans
      (mul_le_mul_of_nonneg_left (by (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1 qi2 _
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                      let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                      have q5 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                        (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@rdLog_nonneg _ _ qi2)
                                      let q7 := Cash.Proof.pre (HR.rad K) 1 (Cash.Proof.pre (rexp w)⁻¹ 1 Cash.Proof.eps)
                                      let q8 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 4, 0⟩ q7)
                                      have q9 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                      let q11 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                                      let q12 := Cash.Proof.leaf ⟨4, 0, 0⟩ q11
                                      let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps)
                                      let q14 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps)) q13
                                      let q15 := Cash.Proof.pre (rexp w) 1 Cash.Proof.eps
                                      have q16 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q17 := Cash.Proof.left1 _ _ _ _ _ q16 (@Cash.Proof.azr ℝ q4 q12)
                                      have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q11) rfl
                                      let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                      have q21 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q22 := Cash.Proof.left0 _ _ _ _ _ q21 (@Cash.Proof.azl ℝ q4 q20)
                                      have q23 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q24 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      have q26 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q27 := Cash.Proof.both _ _ _ _ _ _ _ q21 q26 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q20 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q23)
                                        (@Cash.Proof.ajs ℝ _ q20 _)) (@HR.one_le_rad _ _ qi2)
                                      have q29 := Cash.L.negD _ _ 6 q25 (Cash.L.negD _ _ 5 q27 (Cash.L.packD _ _ q28))
                                      have q31 := fun (q19 : Cash.L.D q20 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q20) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q22
                                        (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q19 q9 q29 (@Cash.L.topD ℝ _ _) rfl
                                      have q32 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q18 (Cash.L.refute _ _ q31)
                                      let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                                      have q34 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                      have q35 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q36 := Cash.Proof.both _ _ _ _ _ _ _ q34 q35 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      have q37 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q11) rfl
                                      have q38 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 4) (@Cash.Proof.normAtom ℝ q4 (HR.rad K)) q37
                                      have q39 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                      have q40 := @Cash.Proof.ajs ℝ q4 q33 (Cash.Proof.leaf ⟨0, 4, 0⟩ q11)
                                      have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) (Cash.Proof.normNeg _ _ _ q38 q39) q40
                                      have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 big
                                      have q43 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q11) rfl
                                      have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q4 q15) rfl
                                      have q45 := @Cash.Proof.aj ℝ q4 q20 (Cash.Proof.leaf ⟨0, 1, 3⟩ q15)
                                      have q46 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q43 q44 q45) (Cash.L.negD _ _ 5 q36 (Cash.L.packD _ _ q42))
                                      have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q15) rfl
                                      have q48 := @Cash.Proof.aj ℝ q4 q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                                      have q49 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q18 q47 q48) q46
                                      have q50 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) (@Cash.Proof.normAtom ℝ q4 (log (rexp w)))
                                      have q51 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q52 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps))
                                      have q53 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q54 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q55 := Cash.Proof.both _ _ _ _ _ _ _ q53 q54 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      have q57 := fun (q10 : Cash.L.D q14 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q12) q50 q17 (Cash.Proof.left0 _ _ _ _ _ q51 q52) _ _ _ 1 q32
                                        (@Cash.L.topD ℝ q4 q33) q49 (Cash.L.negD _ _ _ q55 q10) (@Eq.refl Bool true)
                                      have q58 := @Cash.L.unpackD ℝ q4 q14 Cash.Proof.Kind.ge (Cash.L.refute _ _ q57)
                                      let q60 := Cash.Proof.leaf ⟨4, 0, 0⟩ q7
                                      let q61 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q60) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log
                                        (rexp w)⁻¹) 1 Cash.Proof.eps)) q13)
                                      have q62 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (rexp w)⁻¹ 1 Cash.Proof.eps)
                                      have q63 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (Cash.Proof.preL (HR.rad K) _ _ _ 1 q62) rfl
                                      have q64 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ q33 _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) (@Cash.Proof.normAtom ℝ q4 (rexp w)) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normAtom ℝ q4
                                        (log (rexp w)⁻¹))
                                      have q65 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps))
                                      have q66 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q67 := Cash.Proof.both _ _ _ _ _ _ _ q66 q54 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      have q68 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q60) 1 Cash.Proof.eps))
                                      have q69 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q12) q64 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q60) q63 q65 (Cash.Proof.left1 _ _ _ _ _ q67 q68)
                                      have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                                      let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                      have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (HR.rad K) _ _ _ 1 q62) rfl
                                      have q75 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 (rexp w)))
                                      have q81 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) q35
                                      have q82 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                                      have q83 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q81 q82
                                      have q85 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      have q86 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) q85 (@Cash.Proof.azr ℝ q4 q33)
                                      have q87 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q86 (And.left (Cash.L.Rules.exp w))
                                      have q89 := fun (q80 : rexp w ≤ 0) => have q84 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q83 q80 :); have q88 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q84) (Cash.L.negD _ _ 1 q35
                                        (Cash.L.packD _ _ q87)) :); (Cash.L.botD _ q88 :)
                                      have q90 := fun (q74 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w)⁻¹ 1 Cash.Proof.eps)) 6) => have q79 := (fun (q76 : 0 < (rexp w)⁻¹) =>
                                        have q77 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                        (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q76 :); have q78 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q77) q74 :); (Cash.L.botD _ q78 :) :); (Or.elim (And.left q75) q79 q89 :)
                                      have q92 := fun (q71 : Cash.L.D q72 6) => Cash.L.Product.conflict _ _ _ q73 _ _ _ (Cash.L.refute _ _ q31) (Cash.L.refute _ _ q90) q71 rfl
                                      have q93 := @Cash.L.weaken ℝ _ q72 1 3 rfl (Cash.L.refute _ _ q92)
                                      have q94 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q70 q93
                                      have q95 := fun (q59 : Cash.L.D q61 3) => Cash.L.orClash _ _ _ _ q69 q94 q59
                                      have q96 := @Cash.L.unpackD ℝ q4 q61 Cash.Proof.Kind.eq (Cash.L.refute _ _ q95)
                                      have q97 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg q60) 1 Cash.Proof.eps)
                                      have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q97 (@Eq.refl Bool true)
                                      have q99 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps)
                                      have q100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q99 rfl
                                      have q101 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps)
                                      have q102 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q101 (@Eq.refl Bool true)
                                      have q103 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps))
                                      have q104 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q60) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log
                                        (rexp w)⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps)))
                                      have q105 := Cash.Proof.mulL _ _ _ _ _ _ q98 (Cash.Proof.mulL _ _ _ _ _ _ q100 q102 q103) q104
                                      have q106 := Cash.Proof.hadd _ _ _ _ _ q58 (Cash.Proof.heqMul _ _ _ q96 q105) (@Cash.Proof.both ℝ _ _ q13 _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.right1 ℝ _ _ _ q13 _ _ q54
                                        (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                      have q107 := And.right (And.right (Cash.L.Rules.inv (rexp w)))
                                      have q108 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp w))) q53
                                      have q109 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q110 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp w)⁻¹)) q109
                                      have q111 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps))
                                      have q112 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q108 q110 q111) q107
                                      have q113 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q51 q66 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (Cash.L.packD _ _ q112)
                                      have q114 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log
                                        (rexp w)⁻¹) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq q113
                                      have q115 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps)
                                      have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q115 rfl
                                      have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q99 rfl
                                      have q118 := Cash.Proof.heqMul _ _ _ q114 (Cash.Proof.mulL _ _ _ _ _ _ q116 q117 q111)
                                      have q119 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q106 q118 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q53 (@Cash.Proof.azl ℝ _ _)) q109 (@Cash.Proof.azr ℝ _ _))
                                      have q120 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q60) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q121 := Cash.L.negD _ _ 5 q120 (Cash.L.packD _ Cash.Proof.Kind.ge q119)
                                      have q122 := Cash.Proof.left0 _ _ _ _ _ q21 (@Cash.Proof.azl ℝ q4 q60)
                                      have q123 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q70 (@Cash.L.topD ℝ q4 q72)
                                      have q124 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                      have q125 := Cash.Proof.both _ _ _ _ _ _ _ q23 q124 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      have q127 := fun (q6 : Cash.L.D q8 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q60) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q122 q68 _ 1 1 6 q123 q9
                                        (Cash.L.negD _ _ _ q125 q6) q121 (@Eq.refl Bool true)
                                      have q128 := @Cash.L.unpackD ℝ q4 q8 Cash.Proof.Kind.ge (Cash.L.refute _ _ q127)
                                      have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                      have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                                      have q131 := Cash.Proof.mulL _ _ _ _ _ _ q129 q130 (@Cash.Proof.aj ℝ _ _ _)
                                      have q132 := Cash.Proof.hmul _ _ _ _ _ q128 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q131
                                      have q133 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                      have q134 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q133
                                      let q135 := Cash.Proof.pre (rdLog K) 1 Cash.Proof.eps
                                      have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q135) rfl
                                      have q137 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rdLog K)) q134 q136
                                      have q138 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (rdLog K) 2) q137
                                      have q139 := @Cash.Proof.cLeaf ℝ q4 q135 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                      have q140 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 w) (Cash.Proof.normNeg _ _ _ q138 q139) (@Cash.Proof.ajs ℝ _ _ _)
                                      have q141 := Cash.Proof.normAdd _ _ _ _ _ q140 (@Eq.trans ℝ _ _ q60 (@Cash.Rules.div_rule ℝ _ _ _) (@Cash.Proof.normMul ℝ _ _ _ q12 _ q60 q38 (@Cash.Proof.normAtom ℝ _ _) q63))
                                        (@Cash.Proof.left1 ℝ _ _ _ q60 _ _ (@Cash.Proof.ajs ℝ _ _ q60) (@Cash.Proof.aj ℝ _ _ _))
                                      have q142 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre w 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q143 := Cash.Proof.both _ _ _ _ _ _ _ q23 q142 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      have q144 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ w _ _ _ _ (@Cash.Proof.normAtom ℝ q4 w) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q143
                                      have q145 := Cash.Proof.left1 _ _ _ _ _ q142 (@Cash.Proof.azr ℝ q4 q60)
                                      have q146 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 1⟩ q135) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                      have q147 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q135)) q60
                                      have q148 := Cash.Proof.normSub _ _ _ _ _ q141 q144 (Cash.Proof.both _ _ _ _ _ _ _ q146 q145 q147)
                                      have q150 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                      have q151 := @Cash.Proof.cLeaf ℝ q4 q135 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                      have q152 := Cash.Proof.both _ _ _ _ _ _ _ q21 q151 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      have q153 := Cash.Proof.both _ _ _ _ _ _ _ q152 q150 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      have q154 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q23 q139 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) q124 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      have q157 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                                      have q158 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                      have q159 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q135) rfl
                                      have q160 := Cash.Proof.mulL _ _ _ _ _ _ q158 q159 (@Cash.Proof.aj ℝ _ _ _)
                                      have q161 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q135)) (Cash.Proof.leaf ⟨8, 0, 0⟩ q7)
                                      have q164 := @Cash.Proof.cLeaf ℝ q4 q135 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q166 := fun (q1 : ¬w - rdLog K / 2 + 4 * HR.rad K / rexp w ≤ w + 1) => have q149 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q148 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                        have q155 := (Cash.L.negD _ _ 2 q154 (Cash.L.negD _ _ 1 q153 (Cash.L.packD _ _ q149)) :); have q156 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
                                        ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q135)) q60) Cash.Proof.Kind.gt q155 :); have q162 := (Cash.Proof.hmul _ _ _ _ _ q156 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl)
                                        (Cash.Proof.mulL _ _ _ _ _ _ q160 q157 q161) :); have q163 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q132 q162 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                        (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ q7 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :);
                                        have q165 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q5)) q163 q164 :); (Cash.Proof.hfalse q165 :)
                                      exact Classical.byContradiction q166)) (by positivity))
  unfold Wing.e; (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1 qi2 qi3 qi4 _
                  have q2 := @NumberField.to_charZero _ _ qi4
                  let q3 : ℝ := Nat.cast t.L
                  let q4 := Nat.cast (finrank ℚ K) * q3
                  let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                  let q7 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))
                  let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps)
                  let q9 := Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps
                  let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                  let q11 := Cash.Proof.node q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 q9))
                  let q12 := Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps
                  let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                  let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps)
                  let q15 := Cash.Proof.node (Cash.Proof.node q8 q13) q14
                  have q16 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q3 q3 _ q10 (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normAtom ℝ q6 (log q3⁻¹))
                  have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q9) rfl
                  have q18 := Cash.Proof.preL w _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q9)
                  have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                  have q20 := @Cash.Proof.aj ℝ q6 q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 q9))
                  have q21 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q22 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q23 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
                  have q24 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
                  have q25 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q22 q23) q21 q24
                  have q26 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q7) q16 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q11) (Cash.Proof.mulL _ _ _ _ _ _ q17 q19 q20) (@Cash.Proof.aj ℝ q6 q8 q14) q25
                  let q29 := q4⁻¹
                  let q30 := Cash.Proof.pre q29 1 Cash.Proof.eps
                  let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Batch.e x) 1 q30)
                  let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Batch.e x) 1 Cash.Proof.eps)
                  let q35 : ℝ := Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps
                  let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
                  let q37 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 q35)) q36
                  have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q35) rfl
                  have q39 := Cash.Proof.preR w _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q35)
                  have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
                  have q41 := @Cash.Proof.ajs ℝ q6 q36 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 q35))
                  have q43 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q44 := Cash.Proof.left0 _ _ _ _ _ q43 (@Cash.Proof.azl ℝ q6 q36)
                  have q45 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
                  have q46 := @Cash.Proof.normAtom ℝ q6 (Nat.cast (finrank ℚ K))
                  have q47 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q6) q47
                  have q49 := @Cash.Proof.ajs ℝ q6 q36 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                  have q50 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q46 q48 q49) (@deg_one _ _ qi4)
                  have q51 := @Cash.Proof.cLeaf ℝ q6 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q52 := Cash.Proof.both _ _ _ _ _ _ _ q43 q51 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  have q53 := @Cash.Proof.cLeaf ℝ q6 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q54 := Cash.Proof.both _ _ _ _ _ _ _ q47 q53 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  have q55 := Cash.L.negD _ _ 6 q54 (Cash.L.negD _ _ 5 q52 (Cash.L.packD _ _ q50))
                  have q57 := fun (q42 : Cash.L.D q36 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q36) (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q44 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q42 q45 q55
                    (@Cash.L.topD ℝ _ _) rfl
                  have q60 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q3))
                  have q62 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (q3⁻¹)) q62 (@Cash.Proof.azr ℝ q6 q10)
                  have q68 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q69 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q68
                  have q70 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                  have q71 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q69 q70
                  have q75 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q48 (@Cash.Proof.ajs ℝ _ _ _)) (And.left (mL t))
                  have q76 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q77 := Cash.Proof.both _ _ _ _ _ _ _ q43 q76 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  have q78 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q79 := Cash.Proof.both _ _ _ _ _ _ _ q47 q78 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  have q80 := Cash.L.negD _ _ 6 q79 (Cash.L.negD _ _ 5 q77 (Cash.L.packD _ _ q75))
                  have q82 := fun (q74 : Cash.L.D (K := ℝ) (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (Nat.cast t.m) (nat_lit 1) Cash.Proof.eps)) (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                    (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q43 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q74 q45 q80 (@Cash.L.topD ℝ _ _) rfl
                  have q83 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q76) (@Cash.Proof.aj ℝ _ _ _)) (Lm t)
                  have q84 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q68 q78 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.packD _ _ q83)
                  have q85 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps))
                  have q86 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 (log q3))
                  have q87 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q88 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps))
                  have q89 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q90 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                  have q91 := @Cash.L.topD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                    ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)))
                  have q93 := fun (q73 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q85 q86 (Cash.Proof.left0 _ _ _ _ _ q87 q88)
                    (Cash.Proof.left1 _ _ _ _ _ q89 q90) _ _ 6 _ (Cash.L.refute _ _ q82) q73 q84 q91 (@Eq.refl Bool true)
                  have q95 := fun (q67 : q3 ≤ 0) => have q72 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q71 q67 :); have q94 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q72) (Cash.L.negD _ _ _ q68 (Cash.L.refute _ _ q93)) :);
                    (Cash.L.botD _ q94 :)
                  have q96 := fun (q59 : Cash.L.D q10 6) => have q66 := (fun (q61 : 0 < q3⁻¹) => have q64 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q63 q61 :); have q65 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q64) q59 :);
                    (Cash.L.botD _ q65 :) :); (Or.elim (And.left q60) q66 q95 :)
                  let q99 := Cash.Proof.pre (Cash.L.Lg q33) 1 Cash.Proof.eps
                  let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ q99
                  let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q4⁻¹) 1 Cash.Proof.eps)
                  let q102 := Cash.Proof.pre (Cash.L.Lg q31) 1 Cash.Proof.eps
                  let q103 := Cash.Proof.leaf ⟨0, 1, 0⟩ q102
                  let q104 := Cash.Proof.node (Cash.Proof.node q100 q101) q103
                  have q105 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q35)
                  have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 rfl
                  have q107 := Cash.Proof.normMul _ _ _ _ _ q46 (@Cash.Proof.normAtom ℝ q6 q3) q106
                  have q108 := Cash.Proof.invOther _ _ _ _ q107 q107 (@Cash.Proof.normAtom ℝ q6 q29)
                  have q109 := Cash.L.linkGiven _ _ _ q108 (@Cash.Proof.normAtom ℝ _ _)
                  have q110 := Cash.Proof.preL (Batch.e x) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q30)
                  have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q110 rfl
                  have q112 := @Cash.Proof.cLeaf ℝ q6 q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q113 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q4⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q114 := Cash.Proof.both _ _ _ _ _ _ _ q112 q113 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  have q115 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q102)
                  have q116 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q33) q109 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q31) q111 (@Cash.Proof.aj ℝ q6 q100 q101)
                    (Cash.Proof.left0 _ _ _ _ _ q114 q115)
                  have q118 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                  have q119 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 w) (@Cash.Proof.normOne ℝ q6) q118
                  have q120 := Cash.Proof.normMul _ _ _ _ _ q119 (@Cash.Proof.normAtom ℝ q6 (q3⁻¹)) (Cash.Proof.mulL _ _ _ _ _ _ q17 q19 q20)
                  have q121 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (w + 1) q3) q120
                  have q122 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q123 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre w 1 q9) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q124 := Cash.Proof.both _ _ _ _ _ _ _ q122 q123 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  have q125 := Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ q31 (@Cash.Rules.div_rule ℝ _ _ q4) (@Cash.Proof.normMul ℝ _ _ q29 q33 _ q31 (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q6 q29) q111))
                    (Cash.Proof.normNeg _ _ _ q121 q124) (@Cash.Proof.right1 ℝ _ _ _ q31 _ _ (@Cash.Proof.aj ℝ _ q31 _) (@Cash.Proof.aj ℝ _ _ _))
                  have q127 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q128 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Batch.e x) 1 q30) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q129 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre w 1 q9) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q130 := Cash.Proof.both _ _ _ _ _ _ _ q128 q129 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  have q131 := Cash.Proof.both _ _ _ _ _ _ _ q127 q130 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  have q132 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Batch.e x) 1 q30) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q133 := Cash.Proof.both _ _ _ _ _ _ _ q132 q123 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  have q134 := Cash.Proof.both _ _ _ _ _ _ _ q122 q133 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  have q136 := Cash.Proof.both _ _ _ _ _ _ _ q127 (@Cash.Proof.left1 ℝ _ q31 _ _ _ q31 q129 (@Cash.Proof.azr ℝ _ q31)) (@Cash.Proof.azl ℝ q6 q31)
                  have q137 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q138 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q139 := @Cash.Proof.cLeaf ℝ q6 q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q140 := Cash.Proof.both _ _ _ _ _ _ _ q138 q139 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  let q141 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) q103
                  have q145 := @Cash.Proof.cLeaf ℝ q6 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q146 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q4⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q147 := Cash.Proof.both _ _ _ _ _ _ _ q145 q146 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  have q148 := Cash.Proof.both _ _ _ _ _ _ _ q147 q139 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  let q153 := Cash.Proof.pre (Cash.L.Lg q37) 1 Cash.Proof.eps
                  let q154 := Cash.Proof.leaf ⟨0, 1, 0⟩ q153
                  let q155 := Cash.Proof.node q100 q154
                  have q158 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q4))
                  have q164 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q3 1 q35) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q165 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 q35))
                  have q166 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (Cash.Proof.normNeg _ _ _ q107 q164) q165
                  have q170 := fun (q168 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 q35)) 6) => Cash.L.Product.conflict _ _ _ q106 _ _ _ (Cash.L.refute _ _ q57) (Cash.L.refute _ _ q93) q168 rfl
                  have q172 := fun (q163 : q4 ≤ 0) => have q167 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q166 q163 :); have q171 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q167) (Cash.L.negD _ _ _ q164 (Cash.L.refute _ _ q170)) :);
                    (Cash.L.botD _ q171 :)
                  have q173 := fun (q157 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) 6) => have q162 := (fun (q159 : 0 < q29) => have q160 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q29 _ _ _ _
                    (@Cash.Proof.normAtom ℝ q6 q29) q62 (@Cash.Proof.azr ℝ _ _)) q159 :); have q161 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q160) q157 :); (Cash.L.botD _ q161 :) :); (Or.elim (And.left q158) q162 q172 :)
                  have q176 := Cash.Proof.normMul _ _ _ _ _ q46 q119 (Cash.Proof.mulR _ _ _ _ _ _ q38 q40 q41)
                  have q177 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Batch.e x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q178 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (Batch.e x)) q177
                  have q179 := Cash.Proof.normSub _ _ _ _ _ q176 q178 (@Cash.Proof.left1 ℝ _ _ q36 _ _ _ (@Cash.Proof.ajs ℝ _ q36 _) (@Cash.Proof.aj ℝ _ _ _))
                  have q180 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q179 e
                  have q181 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Batch.e x) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q182 := Cash.Proof.left0 _ _ _ _ _ q181 (@Cash.Proof.azl ℝ q6 q36)
                  have q183 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 q35)) q36
                  have q184 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q153)
                  have q185 := @Cash.Proof.cLeaf ℝ q6 q153 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q186 := Cash.Proof.both _ _ _ _ _ _ _ q145 q185 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  have q191 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q192 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q193 := Cash.Proof.both _ _ _ _ _ _ _ q192 q137 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  have q194 := Cash.Proof.both _ _ _ _ _ _ _ q193 q191 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  have q198 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps)
                  have q199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q198 rfl
                  have q200 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q12) rfl
                  have q201 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps)
                  have q202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q201 (@Eq.refl Bool true)
                  have q203 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
                  have q204 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                    (log q3⁻¹) 1 Cash.Proof.eps))
                  have q205 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q202 q200 q203) q199 q204
                  let q207 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
                  have q208 := @Cash.Proof.cLeaf ℝ q6 q207 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q209 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q4)) q208
                  have q210 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q146
                  have q211 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q207) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q4⁻¹) 1 Cash.Proof.eps))
                  have q212 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q209 q210 q211) (And.right (And.right (Cash.L.Rules.inv q4)))
                  have q213 := @Cash.Proof.cLeaf ℝ q6 q207 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q214 := Cash.Proof.both _ _ _ _ _ _ _ q113 q213 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  let q215 := Cash.Proof.leaf ⟨1, 0, 0⟩ q207
                  have q216 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q101 q215) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q214 (Cash.L.packD _ _ q212))
                  have q217 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q207) rfl
                  have q218 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (log q4⁻¹) 1 Cash.Proof.eps)
                  have q219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q218 (@Eq.refl Bool true)
                  have q220 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q4⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q207)
                  have q221 := Cash.Proof.heqMul _ _ _ q216 (Cash.Proof.mulL _ _ _ _ _ _ q219 q217 q220)
                  let q223 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q36) 1 Cash.Proof.eps)
                  let q224 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)
                  let q225 := Cash.Proof.node q223 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q207) q224)
                  have q226 := Cash.L.linkGiven _ _ _ q107 (@Cash.Proof.normAtom ℝ q6 (log q4))
                  have q227 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg q36) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q228 := Cash.Proof.left1 _ _ _ _ _ q89 (@Cash.Proof.azr ℝ q6 q215)
                  have q229 := Cash.Proof.both _ _ _ _ _ _ _ q227 q228 (@Cash.Proof.azl ℝ q6 q215)
                  have q230 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q36) q86 q226 q106 (@Cash.Proof.aj ℝ q6 q223 q224) q229
                  have q231 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg q36) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q232 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q233 := Cash.Proof.both _ _ _ _ _ _ _ q213 q232 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  have q234 := Cash.Proof.both _ _ _ _ _ _ _ q231 q233 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  have q236 := fun (q222 : Cash.L.D q225 3) => Cash.L.orClash _ _ _ _ q230 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (Cash.L.refute _ _ q170)) (Cash.L.negD _ _ _ q234 q222)
                  have q237 := @Cash.L.unpackD ℝ q6 q225 Cash.Proof.Kind.eq (Cash.L.refute _ _ q236)
                  have q238 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg q36) 1 Cash.Proof.eps)
                  have q239 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q238 (@Eq.refl Bool true)
                  have q240 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q207) rfl
                  have q241 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)
                  have q242 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q241 rfl
                  have q243 := Cash.Proof.mulL _ _ _ _ _ _ q240 q242 (@Cash.Proof.aj ℝ _ q215 _)
                  have q244 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q36) 1 Cash.Proof.eps)) (Cash.Proof.node q215 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)))
                  have q245 := Cash.Proof.heqMul _ _ _ q237 (Cash.Proof.mulL _ _ _ _ _ _ q239 q243 q244)
                  have q251 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q4⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q36) 1 Cash.Proof.eps)) q13)
                  have q252 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps))
                  have q253 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q102)
                  have q254 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q213 q252) q253
                  have q255 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q4⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                    (Cash.L.Lg q36) 1 Cash.Proof.eps)) q13)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q102))
                  have q257 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q36) 1 Cash.Proof.eps))
                  have q258 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q4⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q36) 1 Cash.Proof.eps))
                  have q259 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q138 q257) q258
                  have q260 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q99) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                    (log q4⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q36) 1 Cash.Proof.eps)))
                  have q261 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps))
                  have q262 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q153) (Cash.Proof.leaf ⟨1, 0, 0⟩ q102)
                  have q263 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps))) (Cash.Proof.node
                    (Cash.Proof.leaf ⟨1, 0, 0⟩ q102) (Cash.Proof.leaf ⟨1, 0, 0⟩ q153))
                  have q264 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q99) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩
                    (Cash.Proof.pre (log q4⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q36) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                    (log q3⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q102) (Cash.Proof.leaf ⟨1, 0, 0⟩ q153)))
                  have q265 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q259 q260) (Cash.Proof.both _ _ _ _ _ _ _ q261 q262 q263) q264
                  have q267 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ q224 _ (@Cash.Proof.normAtom ℝ q6 (log q3)) q232) (@Cash.Proof.normNeg ℝ _ _ q14 _
                    (@Cash.Proof.normAtom ℝ q6 (log q3⁻¹)) q191) (@Cash.Proof.ajs ℝ _ _ _)) (And.right (And.right (Cash.L.Rules.inv q3)))
                  have q268 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ q14 q224 _ _ _ q21 q89 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.packD _ _ q267)
                  have q269 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q14 q224) Cash.Proof.Kind.eq q268
                  let q271 := Cash.Proof.node (Cash.Proof.node q8 q223) q154
                  have q283 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q99)
                  have q284 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q4⁻¹) 1 Cash.Proof.eps))
                  have q285 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q99) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q4⁻¹) 1 Cash.Proof.eps))
                  have q286 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q22 q283) (Cash.Proof.left1 _ _ _ _ _ q227 q284) q285
                  have q287 := Cash.Proof.both _ _ _ _ _ _ _ q21 q89 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  have q288 := @Cash.Proof.cLeaf ℝ q6 q153 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q289 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q102)
                  have q290 := Cash.Proof.both _ _ _ _ _ _ _ q287 (Cash.Proof.left1 _ _ _ _ _ q288 q289) q115
                  have q291 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q99) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q4⁻¹) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ q102)
                  have q326 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q102) rfl
                  have q327 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q99) rfl
                  have q328 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q327 q219 q285) q326 q291
                  have q334 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q153) rfl
                  have q335 := Cash.Proof.mulL _ _ _ _ _ _ (@Cash.Proof.mulL ℝ _ q8 q223 _ _ _ _ q202 q239 (@Cash.Proof.aj ℝ _ _ _)) q334 (@Cash.Proof.aj ℝ _ _ _)
                  have q337 := Cash.Proof.hadd _ _ _ _ _ q216 q237 (@Cash.Proof.both ℝ _ q101 q215 q223 _ _ q224 _ (@Cash.Proof.aj ℝ _ q101 q223) (@Cash.Proof.right0 ℝ _ _ q224 q215 _ q224 q208 (@Cash.Proof.azl ℝ _ q224))
                    (@Cash.Proof.aj ℝ _ _ q224))
                  have q349 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ q100 _ _ q112 (@Cash.Proof.azl ℝ _ _)) q203
                  have q350 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps))
                  have q351 := @Cash.Proof.cLeaf ℝ q6 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q352 := Cash.Proof.both _ _ _ _ _ _ _ q351 q288 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  have q353 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q232 q350) q352 q350
                  have q356 := fun (q1 : ¬Batch.e x / q4 ≤ (w + 1) / q3) => have q126 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q125 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q135 := (Cash.L.negD _ _ 2 q134 (Cash.L.negD _ _ 1 q131
                    (Cash.L.packD _ _ q126)) :); have q294 := (fun (q97 : Cash.L.D q11 1) => have q143 := (fun (q117 : Cash.L.D q31 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q31)
                    (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q11) q136 (Cash.Proof.left0 _ _ _ _ _ q137 q115) _ _ 1 7 q117 q97 q135 (Cash.L.negD _ _ _ q140 (@Cash.L.topD ℝ q6 q141)) (@Eq.refl Bool true) :);
                    have q144 := (@Cash.L.weaken ℝ _ q31 1 3 rfl (Cash.L.refute _ _ q143) :); have q150 := (fun (q98 : Cash.L.D q104 3) => Cash.L.orClash _ _ _ _ q116 q144 (Cash.L.negD _ _ _ q148 q98) :);
                    have q151 := (@Cash.L.unpackD ℝ q6 q104 Cash.Proof.Kind.eq (Cash.L.refute _ _ q150) :); have q175 := (fun (q156 : Cash.L.D q33 6) => Cash.L.Product.conflict _ _ _ q111 _ _ _ q156 (Cash.L.refute _ _ q173)
                    (Cash.L.refute _ _ q143) rfl :); have q188 := (fun (q152 : Cash.L.D q155 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q37) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q33)
                    (Cash.Proof.left1 _ _ _ _ _ q182 q183) (Cash.Proof.left0 _ _ _ _ _ q112 q184) _ _ 5 2 (@Cash.L.topD ℝ q6 q37) (Cash.L.refute _ _ q175) (Cash.L.packD _ _ q180) (Cash.L.negD _ _ _ q186 q152) (@Eq.refl Bool true) :);
                    have q189 := (@Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q99) (Cash.Proof.leaf ⟨1, 0, 0⟩ q153)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q186 (Cash.L.refute _ _ q188)) :); have q196 := (fun
                    (q190 : Cash.L.D q15 3) => Cash.L.orClash _ _ _ _ q26 (@Cash.L.weaken ℝ _ q11 1 3 rfl q97) (Cash.L.negD _ _ _ q194 q190) :); have q197 := (@Cash.L.unpackD ℝ q6 q15 Cash.Proof.Kind.eq (Cash.L.refute _ _ q196) :);
                    have q206 := (Cash.Proof.hadd _ _ _ _ _ q189 (Cash.Proof.heqMul _ _ _ q197 q205) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                    (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q248 := (fun (q246 : Cash.L.D q141 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q31)
                    (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q11) q136 (Cash.Proof.left0 _ _ _ _ _ q137 q115) _ _ 1 6 (@Cash.L.topD ℝ q6 q31) q97 q135 (@Cash.L.negD ℝ _ q141 _ 5 q140 q246) rfl :); have q249 := (@Cash.L.unpackD ℝ q6
                    (Cash.Proof.node q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ q102)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q140 (Cash.L.refute _ _ q248)) :); have q250 := (Cash.Proof.hadd _ _ _ _ _ q245 q249 (@Cash.Proof.both ℝ _ _ _ q13 _ _ _ _
                    (@Cash.Proof.aj ℝ _ _ q13) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q256 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q221 q250 (Cash.Proof.both _ _ _ _ _ _ _ q251 q254 q255) :);
                    have q266 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q206 q256 q265 :); have q275 := (fun (q273 : Cash.L.D q7 6) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q17 q19 q20) _ _ _ q273
                    (Cash.L.refute _ _ q96) q97 rfl :); have q277 := (fun (q272 : Cash.L.D q37 6) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q38 q40 q41) _ _ _ (Cash.L.refute _ _ q57) (Cash.L.refute _ _ q275) q272 rfl :);
                    have q278 := (@Cash.L.weaken ℝ _ q37 1 3 rfl (Cash.L.refute _ _ q277) :); have q280 := (fun (q270 : Cash.L.D q271 3) => Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked ℝ _ _ q36 q7 q37 q223 q8 _ _ _
                    (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q36) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q7) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q37) (Cash.Proof.mulR _ _ _ _ _ _ q38 q40 q41) (@Cash.Proof.ajs ℝ _ q223 q8)
                    (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ q8 q223 _ _ _ q22 q227 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q184)) q278 (@Cash.L.negD ℝ _ q271 _ 3 (@Cash.Proof.both ℝ _ _ q154 _ _ _ _ _
                    (@Cash.Proof.both ℝ _ q8 q223 _ _ _ _ _ q192 q231 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q185 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q270) :); have q281 := (@Cash.L.unpackD ℝ q6 q271 Cash.Proof.Kind.eq
                    (Cash.L.refute _ _ q280) :); have q282 := (Cash.Proof.hadd _ _ _ _ _ q269 q281 (@Cash.Proof.right1 ℝ _ _ q154 _ _ _ (@Cash.Proof.aj ℝ _ _ q154) (@Cash.Proof.aj ℝ _ _ _)) :);
                    have q292 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q266 q282 (Cash.Proof.both _ _ _ _ _ _ _ q286 q290 q291) :); have q293 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q151 q292 q148 :);
                    (Cash.Proof.hfalse q293 :) :); have q296 := (fun (q58 : Cash.L.D q7 1) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q17 q19 q20) _ _ _ q58 (Cash.L.refute _ _ q96) (Cash.L.refute _ _ q294) rfl :);
                    have q298 := (fun (q34 : Cash.L.D q37 1) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q38 q40 q41) _ _ _ (Cash.L.refute _ _ q57) (Cash.L.refute _ _ q296) q34 rfl :); have q300 := (fun
                    (q32 : Cash.L.D q33 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q33) (@Cash.Proof.left1 ℝ _ _ _ q33 _ _ (@Cash.Proof.left0 ℝ _ _ _ q33 _ _
                    (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) _ _ 5 7 (Cash.L.refute _ _ q298) q32
                    (Cash.L.packD _ _ q180) (@Cash.L.negD ℝ _ q155 _ 7 q186 (@Cash.L.topD ℝ _ q155)) rfl :); have q302 := (fun (q28 : Cash.L.D q31 1) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ q30 _ _ _ _
                    (@Cash.Proof.preL ℝ _ _ _ q30 q30 1 (@Cash.Proof.epsL ℝ _ q30)) rfl) _ _ _ (Cash.L.refute _ _ q300) (Cash.L.refute _ _ q173) q28 rfl :); have q304 := (fun (q27 : Cash.L.D q11 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                    (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q11) (@Cash.Proof.both ℝ _ _ _ q10 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                    (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.left0 ℝ _ q13 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q12 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) _ _ 1 7 (Cash.L.refute _ _ q302) q27 q135 (Cash.L.negD _ _ _ q140
                    (@Cash.L.topD ℝ q6 q141)) rfl :); have q305 := (@Cash.L.weaken ℝ _ q11 2 3 rfl (Cash.L.refute _ _ q304) :); have q307 := (fun (q5 : Cash.L.D q15 3) => Cash.L.orClash _ _ _ _ q26 q305
                    (@Cash.L.negD ℝ _ q15 _ 3 q194 q5) :); have q308 := (@Cash.L.unpackD ℝ q6 q15 Cash.Proof.Kind.eq (Cash.L.refute _ _ q307) :); have q315 := (fun (q313 : Cash.L.D q7 5) => Cash.L.Product.conflict _ _ _
                    (Cash.Proof.mulL _ _ _ _ _ _ q17 q19 q20) _ _ _ q313 (Cash.L.refute _ _ q96) (Cash.L.refute _ _ q304) rfl :); have q317 := (fun (q312 : Cash.L.D q37 5) => Cash.L.Product.conflict _ _ _
                    (Cash.Proof.mulR _ _ _ _ _ _ q38 q40 q41) _ _ _ (Cash.L.refute _ _ q57) (Cash.L.refute _ _ q315) q312 rfl :); have q319 := (fun (q311 : Cash.L.D q33 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                    (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q37) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q33) (Cash.Proof.left1 _ _ _ _ _ q182 q183) (Cash.Proof.left0 _ _ _ _ _ q112 q184) _ _ 5 7 (Cash.L.refute _ _ q317) q311
                    (Cash.L.packD _ _ q180) (@Cash.L.negD ℝ _ q155 _ 7 q186 (@Cash.L.topD ℝ _ q155)) rfl :); have q321 := (fun (q310 : Cash.L.D q31 5) => Cash.L.Product.conflict _ _ _ q111 _ _ _ (Cash.L.refute _ _ q319)
                    (Cash.L.refute _ _ q173) q310 rfl :); have q322 := (@Cash.L.weaken ℝ _ q31 2 3 rfl (Cash.L.refute _ _ q321) :); have q324 := (fun (q309 : Cash.L.D q104 3) => Cash.L.orClash _ _ _ _ q116 q322
                    (@Cash.L.negD ℝ _ q104 _ 3 q148 q309) :); have q325 := (@Cash.L.unpackD ℝ q6 q104 Cash.Proof.Kind.eq (Cash.L.refute _ _ q324) :); have q330 := (@Cash.L.weaken ℝ _ q37 2 3 rfl (Cash.L.refute _ _ q317) :);
                    have q332 := (fun (q329 : Cash.L.D q271 3) => Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked ℝ _ _ q36 q7 q37 q223 q8 _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q36) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q7)
                    (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q37) (Cash.Proof.mulR _ _ _ _ _ _ q38 q40 q41) (@Cash.Proof.ajs ℝ _ q223 q8) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ q8 q223 _ _ _ q22 q227
                    (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q184)) q330 (@Cash.L.negD ℝ _ q271 _ 3 (@Cash.Proof.both ℝ _ _ q154 _ _ _ _ _ (@Cash.Proof.both ℝ _ q8 q223 _ _ _ _ _ q192 q231 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q185
                    (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q329) :); have q333 := (@Cash.L.unpackD ℝ q6 q271 Cash.Proof.Kind.eq (Cash.L.refute _ _ q332) :); have q336 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q325 q328)
                    (Cash.Proof.heqMul _ _ _ q333 q335) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) q258 q260) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
                    have q338 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q336 q337 (@Cash.Proof.both ℝ _ _ _ _ q224 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ q101 q223 _ _ _ q113 q227
                    (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.ajs ℝ _ _ q224) (@Cash.Proof.aj ℝ _ _ _)) :); have q341 := (fun (q339 : Cash.L.D q141 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                    (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q31) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q11) q136 (Cash.Proof.left0 _ _ _ _ _ q137 q115) _ _ 1 5 (Cash.L.refute _ _ q321) (@Cash.L.topD ℝ q6 q11) q135
                    (@Cash.L.negD ℝ _ q141 _ 6 q140 q339) rfl :); have q342 := (@Cash.L.unpackD ℝ q6 q141 Cash.Proof.Kind.gt (Cash.L.refute _ _ q341) :); have q345 := (fun (q343 : Cash.L.D q155 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                    (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q37) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q33) (Cash.Proof.left1 _ _ _ _ _ q182 q183) (Cash.Proof.left0 _ _ _ _ _ q112 q184) _ _ 5 1 (Cash.L.refute _ _ q317)
                    (@Cash.L.topD ℝ q6 q33) (Cash.L.packD _ _ q180) (@Cash.L.negD ℝ _ q155 _ 2 q186 q343) rfl :); have q346 := (@Cash.L.unpackD ℝ q6 q155 Cash.Proof.Kind.ge (Cash.L.refute _ _ q345) :);
                    have q347 := (Cash.Proof.hadd _ _ _ _ _ q342 q346 (@Cash.Proof.both ℝ _ _ q103 q100 q154 _ _ _ (@Cash.Proof.ajs ℝ _ _ q100) (@Cash.Proof.aj ℝ _ q103 q154) (@Cash.Proof.aj ℝ _ _ _)) :);
                    have q348 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.heqMul ℝ _ _ _ _ q269 (@Cash.Proof.mulL ℝ _ q14 q224 _ _ _ _ q199 q242 q261)) q347 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                    (@Cash.Proof.aj ℝ _ _ _)) :); have q354 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q338 q348 (Cash.Proof.both _ _ _ _ _ _ _ q349 q353 q204) :);
                    have q355 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q308 q354 q194 :); (Cash.Proof.hfalse q355 :)
                  exact Classical.byContradiction q356)

namespace Kite

variable (k : Kite) {u : ℝ} (h : u ∈ Set.Icc (0:ℝ) 1)
include h

theorem ell :
    (k.wing u).b.ell - k.base.b.ell ≤ 4*k.r := by
  have d : k.drift u ≤ k.base.a * k.r := by
    rw [k.drift_eq ⟨h.1,h.2.trans (by norm_num)⟩]
    (set_option backward.isDefEq.respectTransparency false in
     let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q4 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps)
     let q5 := Cash.Proof.pre (Cash.L.Lg q4) 1 Cash.Proof.eps
     have q6 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q7 := Cash.Proof.left0 _ _ _ _ _ q6 (@Cash.Proof.azl ℝ q3 q4)
     have q9 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre u 1 Cash.Proof.eps)
     have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL k.r _ _ _ 1 q9) rfl
     have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k.r 1 Cash.Proof.eps)
     have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 k.r) q11 (@Cash.Proof.azr ℝ q3 q12)
     have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (And.left (spread k))
     let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k.r 1 (Cash.Proof.pre u 1 Cash.Proof.eps))
     have q17 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre k.r 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q18 := Cash.Proof.left1 _ _ _ _ _ q17 (@Cash.Proof.azr ℝ q3 q16)
     have q20 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre k.r 1 (Cash.Proof.pre u 1 Cash.Proof.eps))
     have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR k.base.a _ _ _ 1 q20) rfl
     have q22 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre k.r 1 Cash.Proof.eps)
     have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR k.base.a _ _ _ 1 q22) rfl
     have q24 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k.base.a 1 (Cash.Proof.pre k.r 1 (Cash.Proof.pre u 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre k.base.a 1
       (Cash.Proof.pre k.r 1 Cash.Proof.eps)))
     have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q11 (@Cash.Proof.azr ℝ _ _)) (And.left (span k.base))
     have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 k.r) (@Cash.Proof.normAtom ℝ q3 u) q10
     have q27 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre k.r 1 (Cash.Proof.pre u 1 Cash.Proof.eps))
     have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL k.base.a _ _ _ 1 q27) rfl
     have q29 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 k.base.a) q26 q28
     have q30 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre k.r 1 Cash.Proof.eps)
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL k.base.a _ _ _ 1 q30) rfl
     have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 k.base.a) (@Cash.Proof.normAtom ℝ q3 k.r) q31
     have q33 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre k.base.a 1 (Cash.Proof.pre k.r 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q34 := Cash.Proof.normSub _ _ _ _ _ q29 (Cash.Proof.normNeg _ _ _ q32 q33) q24
     have q38 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q16) 1 Cash.Proof.eps)
     have q40 := Cash.Proof.left1 _ _ _ _ _ q38 (@Cash.Proof.azr ℝ q3 q39)
     let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps)
     let q42 := Cash.Proof.node q39 q41
     have q47 := @Cash.L.topD ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have q48 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q49 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q50 := Cash.Proof.both _ _ _ _ _ _ _ q48 q49 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q51 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 u) q51
     have q53 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps))
     have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q52 q53
     have q55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q54 (And.right h)
     have q58 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
     let q62 := Cash.Proof.node q39 (Cash.Proof.node q59 q41)
     have q63 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q12) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q4) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q16) q10 (@Cash.Proof.ajs ℝ _ _ _)
       (@Cash.Proof.left1 ℝ _ q39 _ _ _ q39 (@Cash.Proof.both ℝ _ q59 q41 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q5 _ _ (@Eq.refl Bool true)) q38 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ q3 q39))
     have q67 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg q16) 1 Cash.Proof.eps)
     have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q67 (@Eq.refl Bool true)
     have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
     have q70 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps)
     have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q70 (@Eq.refl Bool true)
     have q72 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps))
     have q73 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q16) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
       (Cash.L.Lg q12) 1 Cash.Proof.eps)))
     have q74 := Cash.Proof.mulL _ _ _ _ _ _ q68 (Cash.Proof.mulL _ _ _ _ _ _ q69 q71 q72) q73
     have q80 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q82 := fun (q1 : ¬k.base.a * (k.r * u) ≤ k.base.a * k.r) => have q35 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q34 (Cash.Proof.negLE _ _ _ q1) :); have q37 := (fun (q19 : Cash.L.D (Cash.Proof.node q16 (Cash.Proof.leaf
       ⟨0, 1, 0⟩ (Cash.Proof.pre k.r 1 Cash.Proof.eps))) 6) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q21 q23 q24) _ 1 1 q19 (Cash.L.packD _ _ q25) (Cash.L.packD _ _ q35) rfl :); have q44 := (fun
       (q15 : Cash.L.D q16 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q16) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q12) q18 q40 _ 1 _ _ q15 (Cash.L.packD _ _ q14) (Cash.L.refute _ _ q37)
       (@Cash.L.topD ℝ q3 q42) (@Eq.refl Bool true) :); have q46 := (fun (q8 : Cash.L.D q4 6) => Cash.L.Product.conflict _ _ _ q10 1 _ _ (Cash.L.packD _ _ q14) q8 (Cash.L.refute _ _ q44) rfl :); have q57 := (fun (q2 : Cash.L.D
       (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q4) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q7 (@Cash.Proof.azr ℝ _ _) _ _ 6 _ (Cash.L.refute _ _ q46) q47
       (Cash.L.negD _ _ 5 q50 (Cash.L.packD _ _ q55)) q2 rfl :); have q60 := (@Cash.L.unpackD ℝ q3 q59 Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q58 (Cash.L.refute _ _ q57)) :); have q64 := (@Cash.L.weaken ℝ _ q16 1 3 rfl
       (Cash.L.refute _ _ q44) :); have q65 := (fun (q61 : Cash.L.D q62 3) => Cash.L.orClash _ _ _ _ q63 q64 q61 :); have q66 := (@Cash.L.unpackD ℝ q3 q62 Cash.Proof.Kind.eq (Cash.L.refute _ _ q65) :); have q77 := (fun
       (q75 : Cash.L.D q42 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q16) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q12) q18 q40 _ 1 _ _ (@Cash.L.topD ℝ q3 q16) (Cash.L.packD _ _ q14)
       (Cash.L.refute _ _ q37) q75 rfl :); have q78 := (@Cash.L.unpackD ℝ q3 q42 Cash.Proof.Kind.gt (Cash.L.refute _ _ q77) :); have q79 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q66 q74) q78
       (@Cash.Proof.both ℝ _ _ _ q39 q41 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.left1 ℝ _ _ _ q41 _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :);
       have q81 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q60 q79 q80 :); (Cash.Proof.hfalse q81 :)
     exact Classical.byContradiction q82)
  have a : k.base.b.a / (k.wing u).b.a ≤ 1 + 2*k.r := by
    apply (div_le_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                            let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                            have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                              (@Cash.Proof.azr ℝ _ _)) (Band.pos ((wing k u).b))
                            have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (wing k u).b.a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (wing k u).b.a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 ((wing k u).b.a)) q5
                            have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (wing k u).b.a 1 Cash.Proof.eps))
                            have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                            have q11 := fun (q1 : ¬0 < (wing k u).b.a) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (Cash.Proof.negLT _ _ _ q1) :); have q10 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q3)
                              (Cash.L.negD _ _ 5 q4 (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q10 :)
                            exact Classical.byContradiction q11))).mpr
    have s := (k.wing u).fit.lower
    rw [k.a] at s
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q8 := fun (q1 : ¬k.base.b.a ≤ (1 + 2 * k.r) * (wing k u).b.a) => have q3 : (0 : ℝ) < k.r := ((And.left (spread k)) :); have q4 : (((1 + 2 * k.r) * (wing k u).b.a) : ℝ) < k.base.b.a := ((not_le.mp q1) :);
       have q5 : (((wing k u).b.a) : ℝ) = (k.base.b.a - drift k u) := ((And.left (endpoints k u)) :); have q6 : (((wing k u).b.a) : ℝ) = (k.base.b.a - drift k u) := ((And.left (endpoints k u)) :);
       (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (sub_pos.mpr q3)) (sub_nonneg.mpr s)) + (1 / 2) * d + (1 / 2) * q4 + (-(1 / 2)) * q6 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q8)
  have b : (k.wing u).b.b / k.base.b.b ≤ 1 + 2*k.r := by
    apply (div_le_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                            let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                            have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                              (@Cash.Proof.azr ℝ _ _)) (Band.pos k.base.b)
                            have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre k.base.b.b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre k.base.b.b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 k.base.b.b) q5
                            have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre k.base.b.b 1 Cash.Proof.eps))
                            have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                            have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre k.base.b.a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 k.base.b.a) q10
                            have q12 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k.base.b.b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre k.base.b.a 1 Cash.Proof.eps))
                            have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 k.base.b.b) q11 q12
                            have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (Band.lt k.base.b)
                            have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre k.base.b.a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q16 := Cash.Proof.both _ _ _ _ _ _ _ q15 q5 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                            have q17 := @Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k.base.b.a 1 Cash.Proof.eps))
                            have q18 := @Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k.base.b.b 1 Cash.Proof.eps))
                            have q19 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k.base.b.a 1 Cash.Proof.eps))
                            have q20 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k.base.b.b 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q21 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k.base.b.a 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                            have q22 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k.base.b.b 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q23 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k.base.b.a 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                            have q25 := @Cash.L.topD ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k.base.b.b 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                              ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k.base.b.a 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                            have q27 := fun (q1 : ¬0 < k.base.b.b) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (Cash.Proof.negLT _ _ _ q1) :);
                              (Cash.L.OrderBox.conflict _ _ _ _ _ _ q17 q18 (Cash.Proof.left1 _ _ _ _ _ q4 q19) (Cash.Proof.left0 _ _ _ _ _ q20 q21) 1 6 2 7 (Cash.L.packD _ _ q3) (Cash.L.negD _ _ 5 q4 (Cash.L.packD _ _ q9))
                                 (Cash.L.negD _ _ 1 q16 (Cash.L.packD _ _ q14)) (Cash.L.negD _ _ _ q24 q25) (@Eq.refl Bool true) :)
                            exact Classical.byContradiction q27))).mpr
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 15)
     have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q19 := fun (q1 : ¬(wing k u).b.b ≤ (1 + 2 * k.r) * k.base.b.b) => have q3 : (0 : ℝ) < k.r := ((And.left (spread k)) :); have q4 : (k.base.b.a : ℝ) < k.base.b.b := ((Band.lt k.base.b) :);
       have q5 : (((wing k u).b.b) : ℝ) = (k.base.b.b + drift k u) := ((And.right (endpoints k u)) :); have q6 : (k.base.b.a : ℝ) = k.base.a := ((left k) :); have q7 : (k.base.b.a : ℝ) = k.base.a := ((left k) :);
       have q8 : (k.base.b.a : ℝ) = k.base.a := ((left k) :); have q9 : (k.base.b.a : ℝ) = k.base.a := ((left k) :); have q10 : (0 : ℝ) < k.r := ((And.left (spread k)) :); have q13 : (k.base.b.b : ℝ) ≤ (17 / 10 * k.base.b.a) := ((And.right
       (And.right (And.right (span k.base)))) :); have q14 : (k.base.b.a : ℝ) < k.base.b.b := ((Band.lt k.base.b) :); have q15 : (((1 + 2 * k.r) * k.base.b.b) : ℝ) < ((wing k u).b.b) := ((not_le.mp q1) :);
       have q16 : (k.base.b.a : ℝ) = k.base.a := ((left k) :); have q17 : (k.base.b.a : ℝ) = k.base.a := ((left k) :);
       (lt_irrefl _ (by linear_combination (mul_pos (sub_pos.mpr q3) (sub_pos.mpr q4)) + q5 + (1 / 2) * (1 + 2 * k.r) * (-(1)) * q9 + (mul_pos (sub_pos.mpr q10) (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num : (0 : ℝ) ≤ (10 / 7))
                          (sub_nonneg.mpr q13)) (mul_pos (by norm_num : (0 : ℝ) < (17 / 7)) (sub_pos.mpr q14)))) + d + q15 + (1 / 2) * q17 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q19)
  unfold Band.ell
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (wing k u).b.b
   let q3 := (wing k u).b.a
   let q4 := log (q2 / q3)
   let q5 := k.base.b.b
   let q6 := k.base.b.a
   let q7 := log (q5 / q6)
   have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q10 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q11 := Cash.Proof.pre k.r 1 Cash.Proof.eps
   let q12 := Cash.Proof.leaf ⟨2, 0, 0⟩ q11
   let q13 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q12
   let q14 := Cash.Proof.pre (Cash.L.Lg q13) 1 Cash.Proof.eps
   let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   let q16 := Cash.Proof.leaf ⟨0, 2, 0⟩ q11
   have q17 := @Cash.Proof.ajs ℝ q10 q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q19 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q20 := Cash.L.linkNeg _ _ _ (@Cash.L.linkOne ℝ q10 Cash.L.Rules.realLaw) q19
   have q21 := Cash.Proof.left0 _ _ _ _ _ q19 (@Cash.Proof.azl ℝ q10 q12)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q11) rfl
   have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q10) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q24 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
   have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 k.r) q23 q24
   have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (And.left (spread k))
   have q27 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q10 (⟨2, 0, 0⟩) rfl) q22 (Cash.L.packD _ _ q26)
   have q28 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 0⟩) rfl)
   have q30 := fun (q18 : Cash.L.D q13 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q12) q20 q21 (@Cash.Proof.azr ℝ _ _) _ 2 _ _ q27 (Cash.L.negD _ _ 1 q19 q28) q18 (@Cash.L.topD ℝ _ _) rfl
   have q31 := @Cash.Proof.cLeaf ℝ q10 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q32 := Cash.Proof.left0 _ _ _ _ _ q31 (@Cash.Proof.azl ℝ q10 q12)
   have q33 := @Cash.Proof.cLeaf ℝ q10 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q34 := @Cash.Proof.cLeaf ℝ q10 q11 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q35 := Cash.Proof.both _ _ _ _ _ _ _ q33 q34 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q37 := fun (q9 : Cash.L.D (Cash.Proof.node q15 q16) 1) => Cash.L.tangentWeak _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q13) q17 q32 (Cash.L.refute _ _ q30) (Cash.L.negD _ _ _ q35 q9)
   let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q39 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q38 q12) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q35 (Cash.L.refute _ _ q37))
   let q41 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
   let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
   let q43 := Cash.Proof.pre q7 1 Cash.Proof.eps
   let q44 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
   let q45 := Cash.Proof.node q42 q44
   let q46 := Cash.Proof.pre (log q6⁻¹) 1 Cash.Proof.eps
   let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
   let q48 := Cash.Proof.node q45 q47
   let q49 := q6⁻¹
   let q50 := Cash.Proof.pre q49 1 Cash.Proof.eps
   have q51 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q50)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
   have q53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q5) (@Cash.Proof.normAtom ℝ q10 q49) q52
   have q54 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q10 q5 q6) q53) (@Cash.Proof.normAtom ℝ q10 q7)
   have q55 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q10 q5) (@Cash.Proof.normAtom ℝ q10 (log q5))
   have q56 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q6 q6 _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normAtom ℝ q10 q49)) (@Cash.Proof.normAtom ℝ q10 (log q6⁻¹))
   have q57 := @Cash.Proof.cLeaf ℝ q10 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q58 := @Cash.Proof.cLeaf ℝ q10 q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
   have q60 := Cash.Proof.left0 _ _ _ _ _ q58 (@Cash.Proof.azl ℝ q10 q59)
   have q61 := Cash.Proof.both _ _ _ _ _ _ _ q60 q57 (@Cash.Proof.azr ℝ q10 q59)
   have q62 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q55 q56 q54 q52 (@Cash.Proof.aj ℝ q10 q42 q47) q61
   let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 1 q50)
   let q66 := Cash.Proof.pre q5 1 Cash.Proof.eps
   let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
   have q68 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) q23 (@Cash.Proof.azr ℝ _ _)) (Band.pos k.base.b)
   let q69 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q70 := @Cash.Proof.cLeaf ℝ q10 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q6) q70
   have q72 := @Cash.Proof.aj ℝ q10 q67 (Cash.Proof.leaf ⟨0, 1, 0⟩ q69)
   have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q5) q71 q72
   have q74 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q73 (Band.lt k.base.b)
   have q75 := @Cash.Proof.cLeaf ℝ q10 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q76 := @Cash.Proof.cLeaf ℝ q10 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q77 := Cash.Proof.both _ _ _ _ _ _ _ q75 q76 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q78 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q10 q6) (@Cash.Proof.normAtom ℝ q10 (log q6))
   have q79 := @Cash.Proof.cLeaf ℝ q10 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q80 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q69)
   let q81 := Cash.Proof.pre (log q6) 1 Cash.Proof.eps
   let q82 := Cash.Proof.leaf ⟨1, 0, 0⟩ q81
   have q83 := Cash.Proof.left0 _ _ _ _ _ q58 (@Cash.Proof.azl ℝ q10 q82)
   have q84 := @Cash.Proof.cLeaf ℝ q10 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q85 := @Cash.Proof.cLeaf ℝ q10 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q86 := Cash.Proof.both _ _ _ _ _ _ _ q84 q85 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   let q87 := Cash.Proof.leaf ⟨0, 1, 0⟩ q81
   have q88 := Cash.L.negD _ _ _ q86 (@Cash.L.topD ℝ q10 (Cash.Proof.node q42 q87))
   have q90 := fun (q65 : Cash.L.D q67 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q78 q55 (Cash.Proof.left0 _ _ _ _ _ q79 q80) q83 1 _ 2 7 (Cash.L.packD _ _ q68) q65 (Cash.L.negD _ _ 1 q77 (Cash.L.packD _ _ q74)) q88 (@Eq.refl Bool true)
   have q92 := And.right (And.right (@Cash.Rules.inv_rule ℝ q10 q6))
   have q100 := fun (q97 : q6 ≤ 0) => have q98 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q6 _ _ _ (@Cash.Proof.normZero ℝ q10) q71 (@Cash.Proof.azl ℝ _ _)) q97 :); have q99 := (Cash.L.intersect _ 5 2
     (Cash.L.packD _ _ q98) (@Cash.L.negD ℝ _ _ _ 1 q70 (Cash.L.packD _ _ q68)) :); (Cash.L.botD _ q99 :)
   have q101 := fun (q91 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q50) 6) => have q96 := (fun (q93 : 0 < q49) => have q94 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q49 _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q49)
     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q10) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q93 :); have q95 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q94) q91 :); (Cash.L.botD _ q95 :) :);
     (Or.elim (And.left q92) q96 q100 :)
   have q103 := fun (q63 : Cash.L.D q64 6) => Cash.L.Product.conflict _ _ _ q52 _ _ _ (Cash.L.refute _ _ q90) (Cash.L.refute _ _ q101) q63 rfl
   have q104 := @Cash.L.weaken ℝ _ q64 1 3 rfl (Cash.L.refute _ _ q103)
   have q105 := @Cash.Proof.cLeaf ℝ q10 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q106 := @Cash.Proof.cLeaf ℝ q10 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q107 := Cash.Proof.both _ _ _ _ _ _ _ q84 q106 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q108 := Cash.Proof.both _ _ _ _ _ _ _ q107 q105 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q110 := fun (q40 : Cash.L.D q48 3) => Cash.L.orClash _ _ _ _ q62 q104 (Cash.L.negD _ _ _ q108 q40)
   have q111 := @Cash.L.unpackD ℝ q10 q48 Cash.Proof.Kind.eq (Cash.L.refute _ _ q110)
   have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q10 q46) (@Eq.refl Bool true)
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q10 q41) rfl
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q43) rfl
   have q115 := Cash.Proof.mulL _ _ _ _ _ _ q113 q114 (@Cash.Proof.aj ℝ _ _ q59)
   let q116 := Cash.Proof.leaf ⟨0, 1, 0⟩ q41
   let q117 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
   have q118 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q116 q59) q117
   have q119 := Cash.Proof.heqMul _ _ _ q111 (Cash.Proof.mulL _ _ _ _ _ _ q115 q112 q118)
   let q121 := q5⁻¹
   let q122 := Cash.Proof.pre q121 1 Cash.Proof.eps
   let q123 := Cash.Proof.pre q2 1 q122
   let q124 := Cash.Proof.leaf ⟨1, 0, 0⟩ q123
   let q125 := Cash.Proof.pre (Cash.L.Lg q124) 1 Cash.Proof.eps
   let q126 := Cash.Proof.leaf ⟨1, 0, 0⟩ q125
   let q127 := Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps
   let q128 := Cash.Proof.leaf ⟨0, 1, 0⟩ q127
   let q129 := Cash.Proof.pre q2 1 Cash.Proof.eps
   let q130 := Cash.Proof.leaf ⟨1, 0, 0⟩ q129
   let q131 := Cash.Proof.pre (Cash.L.Lg q130) 1 Cash.Proof.eps
   let q132 := Cash.Proof.leaf ⟨0, 1, 0⟩ q131
   let q133 := Cash.Proof.node (Cash.Proof.node q126 q128) q132
   have q134 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q122)
   have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q134 rfl
   have q136 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q5 q5 q67 _ (@Cash.Proof.normAtom ℝ q10 q5) (@Cash.Proof.normAtom ℝ q10 q5) (@Cash.Proof.normAtom ℝ _ q121)) (@Cash.Proof.normAtom ℝ q10 (log q5⁻¹))
   let q137 := Cash.Proof.leaf ⟨1, 0, 0⟩ q131
   let q138 := Cash.Proof.leaf ⟨1, 0, 0⟩ q127
   have q139 := @Cash.Proof.cLeaf ℝ q10 q127 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q140 := @Cash.Proof.left1 ℝ _ q126 q128 q138 Cash.Proof.z q126 q139 (@Cash.Proof.azr ℝ q10 q126)
   have q141 := @Cash.Proof.cLeaf ℝ q10 q131 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q142 := @Cash.Proof.both ℝ _ (Cash.Proof.node q126 q128) q132 q138 q137 q126 Cash.Proof.z q126 q140 q141 (@Cash.Proof.azr ℝ q10 q126)
   have q143 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q130) q136 (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q124) q135 (@Cash.Proof.ajs ℝ q10 q137 q138) q142
   have q146 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) q23 (@Cash.Proof.azr ℝ _ _)) (Band.pos ((wing k u).b))
   let q147 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q148 := @Cash.Proof.cLeaf ℝ q10 q147 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q149 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q3) q148
   have q150 := @Cash.Proof.aj ℝ q10 q130 (Cash.Proof.leaf ⟨0, 1, 0⟩ q147)
   have q151 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q2) q149 q150
   have q152 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q151 (Band.lt ((wing k u).b))
   let q153 := log q3
   have q154 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q10 q3) (@Cash.Proof.normAtom ℝ q10 q153)
   have q155 := @Cash.Proof.cLeaf ℝ q10 q147 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q156 := Cash.Proof.left1 _ _ _ _ _ q155 (@Cash.Proof.azr ℝ q10 q130)
   have q157 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre q153 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q158 := Cash.Proof.left1 _ _ _ _ _ q157 (@Cash.Proof.azr ℝ q10 q137)
   have q159 := @Cash.L.topD ℝ q10 (Cash.Proof.node q137 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q153 1 Cash.Proof.eps)))
   have q161 := fun (q145 : Cash.L.D q130 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q130) q154 q156 q158 _ 1 1 _ q145 (Cash.L.packD _ _ q146) (Cash.L.packD _ _ q152) q159 (@Eq.refl Bool true)
   have q163 := And.right (And.right (@Cash.Rules.inv_rule ℝ q10 q5))
   have q171 := fun (q168 : q5 ≤ 0) => have q169 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q5 _ _ _ (@Cash.Proof.normZero ℝ q10) (@Cash.Proof.normNeg ℝ _ q5 q67 _ (@Cash.Proof.normAtom ℝ q10 q5) q75)
     (@Cash.Proof.azl ℝ _ _)) q168 :); have q170 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q169) (@Cash.L.negD ℝ _ q67 _ 1 q75 (Cash.L.refute _ _ q90)) :); (Cash.L.botD _ q170 :)
   have q172 := fun (q162 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q122) 6) => have q167 := (fun (q164 : 0 < q121) => have q165 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q121 _ _ _ _
     (@Cash.Proof.normAtom ℝ _ q121) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q10) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q164 :); have q166 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q165) q162 :);
     (Cash.L.botD _ q166 :) :); (Or.elim (And.left q163) q167 q171 :)
   have q174 := fun (q144 : Cash.L.D q124 6) => Cash.L.Product.conflict _ _ _ q135 _ _ _ (Cash.L.refute _ _ q161) (Cash.L.refute _ _ q172) q144 rfl
   have q175 := @Cash.L.weaken ℝ _ q124 1 3 rfl (Cash.L.refute _ _ q174)
   have q176 := fun (q120 : Cash.L.D q133 3) => Cash.L.orClash _ _ _ _ q143 q175 q120
   have q177 := @Cash.L.unpackD ℝ q10 q133 Cash.Proof.Kind.eq (Cash.L.refute _ _ q176)
   have q178 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 q11) rfl
   have q179 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q10 2) (@Cash.Proof.normAtom ℝ q10 k.r) q178
   have q180 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q12
   have q181 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q10) q179 q180
   let q182 := q3⁻¹
   let q183 := Cash.Proof.pre q182 1 Cash.Proof.eps
   have q184 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q183)
   have q185 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q184 (@Eq.refl Bool true)
   have q186 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q6) (@Cash.Proof.normAtom ℝ q10 q182) q185
   let q187 := Cash.Proof.pre q6 1 q183
   have q188 := @Cash.Proof.cLeaf ℝ q10 q187 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q189 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q10 q6 q3) q186) q188
   have q190 := Cash.Proof.normSub _ _ _ _ _ q181 q189 (@Cash.Proof.left1 ℝ _ _ q12 _ _ _ (@Cash.Proof.ajs ℝ _ q12 _) (@Cash.Proof.aj ℝ _ _ _))
   have q191 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q190 a
   have q192 := Cash.Proof.hadd _ _ _ _ _ q177 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q191)) (@Cash.Proof.both ℝ _ _ q132 _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.right1 ℝ _ _ q12 q132 _ _ (@Cash.Proof.ajs ℝ _ q132 q12)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q193 := Cash.Proof.both _ _ _ _ _ _ _ q58 q139 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q194 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 (log q5)) q84
   have q195 := @Cash.Proof.cLeaf ℝ q10 q127 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q196 := @Cash.Proof.normNeg ℝ _ (log q5⁻¹) q138 q128 (@Cash.Proof.normAtom ℝ q10 (log q5⁻¹)) q195
   have q197 := @Cash.Proof.normSub ℝ _ (-log q5) (log q5⁻¹) q116 q128 (Cash.Proof.node q116 q128) q194 q196 (@Cash.Proof.aj ℝ q10 q116 q128)
   have q198 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q197 (And.right (And.right (Cash.L.Rules.inv q5)))
   have q199 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q42 q138) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q193 (Cash.L.packD _ _ q198))
   have q200 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 q11) rfl
   have q201 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q10 4) (@Cash.Proof.normAtom ℝ q10 k.r) q200
   have q202 := @Cash.Proof.cLeaf ℝ q10 q11 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q203 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub ℝ _ q4 q7 _ q44 _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ q7 q59 q44 (@Cash.Proof.normAtom ℝ q10 q7) (@Cash.Proof.cLeaf ℝ _ q43 _ _ (@Eq.refl Bool true)))
     (@Cash.Proof.ajs ℝ _ _ q44)) (Cash.Proof.normNeg _ _ _ q201 q202) (@Cash.Proof.aj ℝ _ _ _)
   have q205 := @Cash.Proof.cLeaf ℝ q10 q11 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   let q206 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q207 := @Cash.Proof.cLeaf ℝ q10 q206 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q208 := Cash.Proof.both _ _ _ _ _ _ _ q106 q207 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q209 := Cash.Proof.both _ _ _ _ _ _ _ q208 q205 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q210 := @Cash.Proof.cLeaf ℝ q10 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q211 := @Cash.Proof.cLeaf ℝ q10 q206 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q212 := Cash.Proof.leaf ⟨0, 1, 0⟩ q206
   let q213 := Cash.Proof.leaf ⟨1, 0, 0⟩ q206
   have q214 := @Cash.Proof.both ℝ _ q59 q212 q44 q213 Cash.Proof.z Cash.Proof.z Cash.Proof.z q210 q211 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q215 := Cash.Proof.both _ _ _ _ _ _ _ q214 q202 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   let q217 := Cash.Proof.leaf ⟨0, 4, 0⟩ q11
   have q221 := Cash.Proof.left1 _ _ _ _ _ q31 (@Cash.Proof.azr ℝ q10 q126)
   have q222 := @Cash.Proof.cLeaf ℝ q10 q123 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q223 := Eq.trans (@Cash.Rules.div_rule ℝ q10 q2 q5) (@Cash.Proof.normMul ℝ _ q2 q121 q130 _ q124 (@Cash.Proof.normAtom ℝ q10 q2) (@Cash.Proof.normAtom ℝ _ q121) q135)
   have q224 := Cash.Proof.normSub _ _ _ _ _ q181 (Cash.Proof.normNeg _ _ _ q223 q222) (@Cash.Proof.left0 ℝ _ _ q12 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q12))
   have q225 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q224 b
   have q226 := @Cash.Proof.cLeaf ℝ q10 q11 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q227 := @Cash.Proof.cLeaf ℝ q10 q123 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q228 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q123) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q124 Cash.Proof.z Cash.Proof.z Cash.Proof.z q19 q227
     (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q229 := Cash.Proof.both _ _ _ _ _ _ _ q228 q226 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q230 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q231 := Cash.Proof.left0 _ _ _ _ _ q230 (@Cash.Proof.azl ℝ q10 q124)
   have q232 := Cash.Proof.both _ _ _ _ _ _ _ q231 q34 (@Cash.Proof.azr ℝ q10 q124)
   have q234 := fun (q220 : Cash.L.D (Cash.Proof.node q126 q38) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q124) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q13) q232 q221 _ _ 6 _
     (Cash.L.refute _ _ q174) (@Cash.L.topD ℝ q10 q13) (Cash.L.negD _ _ 5 q229 (Cash.L.packD _ _ q225)) q220 (@Eq.refl Bool true)
   have q235 := @Cash.Proof.cLeaf ℝ q10 q125 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q236 := Cash.Proof.both _ _ _ _ _ _ _ q235 q31 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   let q237 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q125) q15
   have q238 := @Cash.L.unpackD ℝ q10 q237 Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q236 (Cash.L.refute _ _ q234))
   let q240 := Cash.Proof.leaf ⟨1, 0, 0⟩ q187
   let q241 := Cash.Proof.pre (Cash.L.Lg q240) 1 Cash.Proof.eps
   let q242 := Cash.Proof.leaf ⟨1, 0, 0⟩ q241
   let q243 := Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps
   let q244 := Cash.Proof.leaf ⟨0, 1, 0⟩ q243
   let q245 := Cash.Proof.node (Cash.Proof.node q242 q244) q87
   have q246 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q78 (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q3 q3 _ _ (@Cash.Proof.normAtom ℝ q10 q3) (@Cash.Proof.normAtom ℝ q10 q3) (@Cash.Proof.normAtom ℝ q10 q182))
     (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q240) q185 (@Cash.Proof.ajs ℝ _ q82 _) (@Cash.Proof.both ℝ _ _ q87 _ q82 q242 _ q242 (@Cash.Proof.left1 ℝ _ q242 q244 _ _ q242 (@Cash.Proof.cLeaf ℝ _ q243 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q242)) q85 (@Cash.Proof.azr ℝ _ q242))
   have q249 := And.right (And.right (@Cash.Rules.inv_rule ℝ q10 q3))
   have q257 := fun (q254 : q3 ≤ 0) => have q255 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ _ _ (@Cash.Proof.normZero ℝ q10) q149 (@Cash.Proof.azl ℝ _ _)) q254 :); have q256 := (Cash.L.intersect _ 5 2
     (Cash.L.packD _ _ q255) (@Cash.L.negD ℝ _ _ _ 1 q148 (Cash.L.packD _ _ q146)) :); (Cash.L.botD _ q256 :)
   have q258 := fun (q248 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q183) 6) => have q253 := (fun (q250 : 0 < q182) => have q251 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q182 _ _ _ _
     (@Cash.Proof.normAtom ℝ q10 q182) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q10) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q250 :); have q252 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q251) q248 :);
     (Cash.L.botD _ q252 :) :); (Or.elim (And.left q249) q253 q257 :)
   have q260 := fun (q247 : Cash.L.D q240 6) => Cash.L.Product.conflict _ _ _ q185 1 _ _ (Cash.L.packD _ _ q68) (Cash.L.refute _ _ q258) q247 rfl
   have q261 := @Cash.L.weaken ℝ _ q240 1 3 rfl (Cash.L.refute _ _ q260)
   have q262 := fun (q239 : Cash.L.D q245 3) => Cash.L.orClash _ _ _ _ q246 q261 q239
   have q263 := @Cash.L.unpackD ℝ q10 q245 Cash.Proof.Kind.eq (Cash.L.refute _ _ q262)
   have q264 := Cash.Proof.hadd _ _ _ _ _ q238 q263 (@Cash.Proof.right0 ℝ _ _ q87 q237 _ _ (@Cash.Proof.aj ℝ _ q237 _) (@Cash.Proof.aj ℝ _ _ q87))
   let q265 := Cash.Proof.node q242 q213
   let q266 := Cash.Proof.node q138 q244
   have q267 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q213 q242) (@Cash.Proof.aj ℝ q10 q138 q244) (@Cash.Proof.aj ℝ q10 q265 q266)
   let q268 := Cash.Proof.node q265 q266
   have q269 := Cash.Proof.right1 _ _ _ _ _ q267 (@Cash.Proof.aj ℝ q10 q237 q268)
   let q270 := Cash.Proof.node q237 q268
   have q271 := Cash.Proof.left1 _ _ _ _ _ q269 (@Cash.Proof.aj ℝ q10 q45 q270)
   have q272 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q45 q270) (Cash.Proof.node q87 q217)
   have q273 := Cash.Proof.both _ _ _ _ _ _ _ q271 (@Cash.Proof.ajs ℝ q10 q217 q87) q272
   have q275 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q45
   have q276 := Cash.Proof.right0 _ _ _ _ _ q235 (@Cash.Proof.azl ℝ q10 q15)
   have q277 := Cash.Proof.right0 _ _ _ _ _ q139 (@Cash.Proof.azl ℝ q10 q244)
   let q278 := Cash.Proof.node q265 q244
   have q279 := @Cash.Proof.right1 ℝ _ q265 q266 q128 q244 q278 q277 (@Cash.Proof.aj ℝ q10 q265 q244)
   have q280 := Cash.Proof.both _ _ _ _ _ _ _ q276 q279 (@Cash.Proof.aj ℝ q10 q15 q278)
   let q281 := Cash.Proof.node q15 q278
   have q282 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q45) q281
   have q283 := @Cash.Proof.aLeaf ℝ q10 q11 (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
   have q284 := Cash.Proof.left0 _ _ _ _ _ q283 (@Cash.Proof.aj ℝ q10 q16 q132)
   let q285 := Cash.Proof.node q16 q132
   have q286 := Cash.Proof.right1 _ _ _ _ _ q284 (@Cash.Proof.aj ℝ q10 q87 q285)
   let q287 := Cash.Proof.leaf ⟨0, 1, 0⟩ q187
   have q288 := @Cash.Proof.aj ℝ q10 q287 (Cash.Proof.node q87 q285)
   have q289 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q275 q280 q282) (Cash.Proof.left1 _ _ _ _ _ q286 q288) (@Cash.Proof.aj ℝ _ _ _)
   have q291 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q281
   have q292 := Cash.Proof.both _ _ _ _ _ _ _ q58 q210 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q293 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q294 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q292 q293) q291
   let q295 := Cash.Proof.node q117 q87
   have q296 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q117 q87) (@Cash.Proof.aj ℝ q10 q295 q285)
   let q297 := Cash.Proof.node q295 q285
   have q298 := Cash.Proof.right1 _ _ _ _ _ q296 (@Cash.Proof.aj ℝ q10 q287 q297)
   have q299 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q281) (Cash.Proof.node q287 q297)
   have q302 := Cash.Proof.left0 _ _ _ _ _ q230 (@Cash.Proof.azl ℝ q10 q240)
   have q303 := @Cash.Proof.cLeaf ℝ q10 q187 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q304 := @Cash.Proof.cLeaf ℝ q10 q241 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q305 := Cash.Proof.both _ _ _ _ _ _ _ q19 q304 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q306 := Cash.Proof.both _ _ _ _ _ _ _ q305 q303 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q307 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q240
   have q308 := @Cash.Proof.cLeaf ℝ q10 q241 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q309 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q310 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q308 q309) q307
   have q312 := fun (q301 : Cash.L.D (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q242) q287) 1) => Cash.L.tangentWeak _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q240) q302 q310
     (Cash.L.refute _ _ q260) (Cash.L.negD _ _ _ q306 q301)
   let q313 := Cash.Proof.leaf ⟨0, 1, 0⟩ q241
   have q314 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q313) q240) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q306 (Cash.L.refute _ _ q312))
   have q315 := Cash.Proof.both _ _ _ _ _ _ _ q57 q85 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q316 := @Cash.Proof.cLeaf ℝ q10 q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q317 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 (log q6)) q316
   have q318 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 (log q6⁻¹)) q105
   have q319 := @Cash.Proof.normSub ℝ _ (-log q6) (log q6⁻¹) q87 q117 q295 q317 q318 (@Cash.Proof.ajs ℝ q10 q87 q117)
   have q320 := @Cash.Proof.certify ℝ _ Cash.Proof.Kind.eq (log q6⁻¹) (-log q6) q295 q319 (And.right (And.right (Cash.L.Rules.inv q6)))
   let q321 := Cash.Proof.node q47 q82
   have q322 := @Cash.L.unpackD ℝ q10 q321 Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q315 (Cash.L.packD _ _ q320))
   let q324 := Cash.Proof.node (Cash.Proof.node q213 q244) q132
   have q325 := Cash.Proof.preR q182 _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q129)
   have q326 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q325 rfl
   have q327 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q2) (@Cash.Proof.normAtom ℝ q10 q182) q326
   have q328 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q10 q2 q3) q327) (@Cash.Proof.normAtom ℝ q10 q4)
   have q329 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q130) (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q3 q3 _ _ (@Cash.Proof.normAtom ℝ q10 q3) (@Cash.Proof.normAtom ℝ q10 q3)
     (@Cash.Proof.normAtom ℝ q10 q182)) (@Cash.Proof.normAtom ℝ _ _)) q328 q326 (@Cash.Proof.ajs ℝ _ q137 _) (@Cash.Proof.both ℝ _ _ q132 _ q137 q213 _ q213 (@Cash.Proof.left1 ℝ _ q213 q244 _ _ q213 (@Cash.Proof.cLeaf ℝ _ q243 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q213)) q141 (@Cash.Proof.azr ℝ _ q213))
   let q331 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q182 1 q129)
   have q333 := fun (q330 : Cash.L.D q331 6) => Cash.L.Product.conflict _ _ _ q326 _ _ _ (Cash.L.refute _ _ q161) (Cash.L.refute _ _ q258) q330 rfl
   have q334 := @Cash.L.weaken ℝ _ q331 1 3 rfl (Cash.L.refute _ _ q333)
   have q335 := fun (q323 : Cash.L.D q324 3) => Cash.L.orClash _ _ _ _ q329 q334 q323
   have q336 := @Cash.L.unpackD ℝ q10 q324 Cash.Proof.Kind.eq (Cash.L.refute _ _ q335)
   have q337 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q131) (@Eq.refl Bool true)
   have q338 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q10 q206) (@Eq.refl Bool true)
   have q339 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q243) (@Eq.refl Bool true)
   let q340 := Cash.Proof.leaf ⟨1, 0, 0⟩ q243
   have q341 := Cash.Proof.mulL _ _ _ _ _ _ q338 q339 (@Cash.Proof.aj ℝ q10 q212 q340)
   have q342 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q212 q340) q137
   have q343 := Cash.Proof.heqMul _ _ _ q336 (Cash.Proof.mulL _ _ _ _ _ _ q341 q337 q342)
   have q344 := Cash.Proof.hadd _ _ _ _ _ q322 q343 (@Cash.Proof.right1 ℝ _ _ q137 q321 _ _ (@Cash.Proof.aj ℝ _ q321 q137) (@Cash.Proof.aj ℝ _ _ _))
   let q345 := Cash.Proof.node q313 q212
   have q346 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q313 q212) (@Cash.Proof.aj ℝ q10 q345 q340)
   let q347 := Cash.Proof.node q345 q340
   have q348 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q347
   let q349 := Cash.Proof.node q321 q137
   have q350 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q347) (Cash.Proof.node q240 q349)
   have q351 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q346 q348) (@Cash.Proof.aj ℝ q10 q240 q349) q350
   have q352 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q314 q344 q351
   have q353 := Cash.Proof.both _ _ _ _ _ _ _ q304 q207 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q354 := @Cash.Proof.cLeaf ℝ q10 q243 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q355 := @Cash.Proof.both ℝ _ q265 q244 q345 q340 Cash.Proof.z Cash.Proof.z Cash.Proof.z q353 q354 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q356 := @Cash.Proof.left1 ℝ _ q15 q278 q347 Cash.Proof.z q15 q355 (@Cash.Proof.azr ℝ q10 q15)
   have q357 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q281 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q347 Cash.Proof.z q15 q15 q19 q356 (@Cash.Proof.azl ℝ q10 q15)
   have q358 := Cash.Proof.left1 _ _ _ _ _ q141 (@Cash.Proof.azr ℝ q10 q16)
   have q359 := Cash.Proof.both _ _ _ _ _ _ _ q315 q358 (@Cash.Proof.azl ℝ q10 q16)
   have q360 := Cash.Proof.both _ _ _ _ _ _ _ q303 q359 (@Cash.Proof.azl ℝ q10 q16)
   have q361 := Cash.Proof.both _ _ _ _ _ _ _ q357 q360 (@Cash.Proof.aj ℝ q10 q15 q16)
   have q363 := Cash.Proof.both _ _ _ _ _ _ _ q31 q226 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q365 := fun (q1 : ¬q4 - q7 ≤ 4 * k.r) => have q204 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q203 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q216 := (Cash.L.negD _ _ 2 q215 (Cash.L.negD _ _ 1 q209 (Cash.L.packD _ _ q204)) :);
     have q218 := (@Cash.L.unpackD ℝ q10 (Cash.Proof.node (Cash.Proof.node q44 q213) q217) Cash.Proof.Kind.gt q216 :); have q219 := (Cash.Proof.hadd _ _ _ _ _ q199 q218 (@Cash.Proof.right0 ℝ _ _ q217 _ _ _
     (@Cash.Proof.both ℝ _ q42 q138 q44 q213 q45 _ _ (@Cash.Proof.aj ℝ _ q42 q44) (@Cash.Proof.ajs ℝ _ q138 q213) (@Cash.Proof.aj ℝ _ q45 _)) (@Cash.Proof.aj ℝ _ _ q217)) :);
     have q274 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q219 q264 q273 :); have q290 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q192 q274 q289 :);
     have q300 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q119 q290 (Cash.Proof.both _ _ _ _ _ _ _ q294 q298 q299) :); have q362 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q300 q352 q361 :);
     have q364 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q362 q363 :); (Cash.Proof.hfalse q364 :)
   exact Classical.byContradiction q365)

theorem fold [Laws P] (f : (k.wing u).Fly ι w x)
    (big : 4 * HR.rad K ≤ exp w) :
    k.base.Fly ι w x ∧
    k.base.cost x ≤ (k.wing u).cost x + 16*k.r*(w+1) ∧
    k.base.deficit w x ≤ (k.wing u).deficit w x + 4*k.r := by
  refine ⟨f.narrow (k.high u),?_,?_⟩
  · have q : 0 ≤ (k.wing u).q - k.base.q ∧
        (k.wing u).q - k.base.q ≤ 16*k.r := by
      rw [Wing.q_eq,Wing.q_eq,k.m,k.L,←mul_sub]
      have r := k.bounds ⟨h.1,h.2.trans (by norm_num)⟩
      constructor <;> (first
                       | (set_option backward.isDefEq.respectTransparency false in
                          let q2 : ℝ := Nat.cast k.base.m
                          let q3 : ℝ := Nat.cast k.base.L
                          let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                          have q5 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Wing.p (wing k u)) 1 Cash.Proof.eps)
                          let q6 := q3⁻¹
                          have q7 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preL q6 _ _ _ 1 q5)
                          have q8 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 (@Eq.refl Bool true)
                          have q9 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Wing.p k.base) 1 Cash.Proof.eps)
                          have q10 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preL q6 _ _ _ 1 q9)
                          have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q10 (@Eq.refl Bool true)
                          have q12 := Cash.Proof.mulR _ _ _ _ _ _ q8 q11 (@Cash.Proof.aj ℝ _ _ _)
                          have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                            (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q4 k.base.m)
                          have q21 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q21
                          have q23 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                          have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q22 q23
                          have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ _ _))
                            (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q4 k.base.L)
                          have q28 := fun (q20 : q3 < 0) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 q20 :); have q27 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q25) (Cash.L.negD _ _ 5 q21 (Cash.L.packD _ _ q26)) :);
                            (Cash.L.botD _ q27 :)
                          have q30 := fun (q15 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps)) 2) => have q19 := (fun (q16 : 0 ≤ q6) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _
                            (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q16 :);
                            have q18 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q17) q15 :); (Cash.L.botD _ q18 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ q4 q3)) q19 q28 :)
                          have q31 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q6 1 Cash.Proof.eps)
                          have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q31) rfl
                          have q34 := fun (q13 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q6 1 Cash.Proof.eps))) 2) => Cash.L.Product.conflict _ _ _ q32 5 _ _ (Cash.L.packD _ _ q14)
                            (Cash.L.refute _ _ q30) q13 (@Eq.refl Bool true)
                          have q35 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Wing.p k.base) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Wing.p k.base)) q35
                          have q37 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Wing.p (wing k u)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Wing.p k.base) 1 Cash.Proof.eps))
                          have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Wing.p (wing k u))) q36 q37
                          have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 (And.left r)
                          have q40 := Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ q2 q3) (@Cash.Proof.normMul ℝ _ q2 q6 _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ q6) q32)) q38 q12
                          have q41 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 (Cash.Proof.pre q6 1 (Cash.Proof.pre (Wing.p (wing k u)) 1 Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q42 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 (Cash.Proof.pre q6 1 (Cash.Proof.pre (Wing.p k.base) 1 Cash.Proof.eps))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q43 := Cash.Proof.both _ _ _ _ _ _ _ q41 q42 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                          have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (Cash.Proof.normNeg _ _ _ q40 q43) (@Cash.Proof.azl ℝ _ _)
                          have q46 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 (Cash.Proof.pre q6 1 (Cash.Proof.pre (Wing.p (wing k u)) 1 Cash.Proof.eps))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q47 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 (Cash.Proof.pre q6 1 (Cash.Proof.pre (Wing.p k.base) 1 Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q48 := Cash.Proof.both _ _ _ _ _ _ _ q46 q47 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                          have q50 := fun (q1 : ¬0 ≤ q2 / q3 * (Wing.p (wing k u) - Wing.p k.base)) => have q45 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q44 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                            (Cash.L.Product.conflict _ _ _ q12 _ 5 2 (Cash.L.refute _ _ q34) (Cash.L.packD _ _ q39) (Cash.L.negD _ _ 1 q48 (Cash.L.packD _ _ q45)) rfl :)
                          exact Classical.byContradiction q50)
                       | (set_option backward.isDefEq.respectTransparency false in
                          let q2 : ℝ := Nat.cast k.base.m
                          let q3 : ℝ := Nat.cast k.base.L
                          have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
                          let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                          let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)
                          let q8 := Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps
                          let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                          have q11 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q12 := Cash.Proof.left0 _ _ _ _ _ q11 (@Cash.Proof.azl ℝ q6 q7)
                          have q13 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
                          have q14 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q6) q14
                          have q16 := @Cash.Proof.ajs ℝ q6 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                          have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q15 q16
                          have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 (And.left (mL k.base))
                          have q19 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q20 := Cash.Proof.both _ _ _ _ _ _ _ q11 q19 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                          have q21 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q22 := Cash.Proof.both _ _ _ _ _ _ _ q14 q21 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                          have q23 := Cash.L.negD _ _ 6 q22 (Cash.L.negD _ _ 5 q20 (Cash.L.packD _ _ q18))
                          have q25 := fun (q10 : Cash.L.D q7 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q7) (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q12
                            (@Cash.Proof.azr ℝ q6 q9) _ 1 5 _ q10 q13 q23 (@Cash.L.topD ℝ q6 q9) rfl
                          have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 q2 _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ q2 q7 _ (@Cash.Proof.normAtom ℝ q6 q2) q19)
                            (@Cash.Proof.aj ℝ _ _ _)) (And.left (And.right (mL k.base)))
                          have q27 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q28 := Cash.Proof.both _ _ _ _ _ _ _ q27 q21 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                          have q30 := fun (q5 : Cash.L.D (Cash.Proof.node q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps))) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q7)
                            (@Cash.L.linkGiven ℝ _ _ q3 _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left0 ℝ _ _ q7 _ _ q7 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ q7))
                            (@Cash.Proof.left1 ℝ _ q9 _ _ _ q9 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q9)) _ _ 6 _ (Cash.L.refute _ _ q25) (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 q28 (Cash.L.packD _ _ q26)) q5 rfl
                          have q31 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q32 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q33 := Cash.Proof.both _ _ _ _ _ _ _ q31 q32 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                          let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)
                          have q35 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q34) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q33 (Cash.L.refute _ _ q30))
                          let q37 := Cash.Proof.pre (Wing.p k.base) 1 Cash.Proof.eps
                          let q38 := Cash.Proof.pre (Wing.p (wing k u)) 1 Cash.Proof.eps
                          let q39 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q37) (Cash.Proof.leaf ⟨1, 0, 0⟩ q38))) 1 Cash.Proof.eps
                          let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
                          let q41 := q3⁻¹
                          let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q41 1 Cash.Proof.eps))
                          let q43 := Cash.Proof.pre (Cash.L.Lg q42) 1 Cash.Proof.eps
                          let q44 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q41 1 q38))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q41 1 q37)))
                          let q45 := Cash.Proof.pre (Cash.L.Lg q44) 1 Cash.Proof.eps
                          let q46 := Cash.Proof.node (Cash.Proof.node q40 (Cash.Proof.leaf ⟨1, 0, 0⟩ q43)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q45)
                          have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q2 _ q37 _ 1 (@Cash.Proof.preL ℝ _ q41 _ q37 q37 1 (@Cash.Proof.epsL ℝ _ q37))) rfl
                          have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q2 _ q38 _ 1 (@Cash.Proof.preL ℝ _ q41 _ q38 q38 1 (@Cash.Proof.epsL ℝ _ q38))) rfl
                          have q49 := Cash.Proof.mulR _ _ _ _ _ _ q47 q48 (@Cash.Proof.ajs ℝ _ _ _)
                          have q50 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q37) (Cash.Proof.leaf ⟨1, 0, 0⟩ q38))
                          have q51 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q43) q40
                          have q52 := @Cash.Proof.cLeaf ℝ q6 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q53 := @Cash.Proof.cLeaf ℝ q6 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q54 := Cash.Proof.both _ _ _ _ _ _ _ q52 q53 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                          have q55 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q45)
                          have q56 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q42) q50 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q44) q49 q51 (Cash.Proof.left0 _ _ _ _ _ q54 q55)
                          let q58 := Cash.Proof.pre k.r 1 Cash.Proof.eps
                          have q59 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨16, 0, 0⟩ q58)
                          have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q58) rfl
                          have q61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                          have q62 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q58)
                          have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 k.r) q61 q62
                          have q64 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q63 (And.left (spread k))
                          have q65 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨16, 0, 0⟩) rfl) q60 (Cash.L.packD _ _ q64)
                          have q66 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre q41 1 Cash.Proof.eps)
                          have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q66) rfl
                          have q68 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 q41) q67
                          have q69 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 q2 q3) q68) (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                            (@Cash.Proof.cLeaf ℝ _ q37 _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q49
                          have q70 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q58) rfl
                          have q71 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 16) (@Cash.Proof.normAtom ℝ q6 k.r) q70
                          have q72 := @Cash.Proof.cLeaf ℝ q6 q58 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                          have q73 := Cash.Proof.normSub _ _ _ _ _ q69 (Cash.Proof.normNeg _ _ _ q71 q72) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                          have q75 := @Cash.Proof.cLeaf ℝ q6 q58 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                          have q76 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q41 1 q37)))
                          have q77 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q41 1 q38))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q41 1 q37)))
                          have q78 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q75 q76) q77
                          let q79 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨16, 0, 0⟩ q58)) 1 Cash.Proof.eps
                          have q80 := @Cash.Proof.cLeaf ℝ q6 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q81 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q45)
                          let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ q79
                          let q83 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q45) q82
                          have q87 := @Cash.Proof.cLeaf ℝ q6 q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q88 := @Cash.Proof.cLeaf ℝ q6 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q89 := @Cash.Proof.cLeaf ℝ q6 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q90 := Cash.Proof.both _ _ _ _ _ _ _ q88 q89 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                          have q91 := Cash.Proof.both _ _ _ _ _ _ _ q90 q87 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                          let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps)
                          let q101 := Cash.Proof.node (Cash.Proof.node q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q43)) q100
                          have q102 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q3 q3 _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ q6 q41)) (@Cash.Proof.normAtom ℝ q6 (log q3⁻¹))
                          have q103 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q104 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q43)
                          have q105 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q106 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q43)
                          have q107 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q103 q104) q105 q106
                          have q108 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q7) q102 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q42) q67 (@Cash.Proof.aj ℝ q6 q9 q100) q107
                          have q111 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q3))
                          have q119 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 (log q3))
                          have q120 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q121 := Cash.Proof.left0 _ _ _ _ _ q120 (@Cash.Proof.azl ℝ q6 q7)
                          have q122 := Cash.Proof.left1 _ _ _ _ _ q32 (@Cash.Proof.azr ℝ q6 q9)
                          have q123 := @Cash.L.topD ℝ q6 (Cash.Proof.node q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)))
                          have q125 := fun (q118 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q7) q119 q121 q122 _ _ 6 _
                            (Cash.L.refute _ _ q25) q118 (Cash.L.negD _ _ 5 q28 (Cash.L.packD _ _ q26)) q123 (@Eq.refl Bool true)
                          have q127 := fun (q116 : q3 ≤ 0) => have q117 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.normNeg ℝ _ q3 _ _
                            (@Cash.Proof.normAtom ℝ _ q3) q27) (@Cash.Proof.azl ℝ _ _)) q116 :); have q126 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q117) (Cash.L.negD _ _ _ q27 (Cash.L.refute _ _ q125)) :); (Cash.L.botD _ q126 :)
                          have q128 := fun (q110 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q41 1 Cash.Proof.eps)) 6) => have q115 := (fun (q112 : 0 < q41) => have q113 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                            (@Cash.Proof.normSub ℝ _ q41 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q41) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q112 :);
                            have q114 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q113) q110 :); (Cash.L.botD _ q114 :) :); (Or.elim (And.left q111) q115 q127 :)
                          have q130 := fun (q109 : Cash.L.D q42 6) => Cash.L.Product.conflict _ _ _ q67 _ _ _ (Cash.L.refute _ _ q25) (Cash.L.refute _ _ q128) q109 rfl
                          have q131 := @Cash.L.weaken ℝ _ q42 1 3 rfl (Cash.L.refute _ _ q130)
                          have q133 := fun (q99 : Cash.L.D q101 3) => Cash.L.orClash _ _ _ _ q108 q131 (@Cash.L.negD ℝ _ q101 _ 3 (@Cash.Proof.both ℝ _ _ q100 _ _ _ _ _ (@Cash.Proof.both ℝ _ q9 _ _ _ _ _ _ q31 q53
                            (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q99)
                          have q134 := @Cash.L.unpackD ℝ q6 q101 Cash.Proof.Kind.eq (Cash.L.refute _ _ q133)
                          have q136 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ q83 q40 q82 _ (@Cash.Proof.left1 ℝ _ q40 _ _ _ q40 q89 (@Cash.Proof.azr ℝ _ q40)) (@Cash.Proof.right0 ℝ _ _ q82 _ _ q82 q87
                            (@Cash.Proof.azl ℝ _ q82)) (@Cash.Proof.aj ℝ _ q40 q82)) (@Cash.Proof.aj ℝ _ q9 _)
                          have q137 := Cash.Proof.right0 _ _ _ _ _ q136 (@Cash.Proof.aj ℝ _ _ q100)
                          have q139 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q140 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q3)) q139
                          have q141 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q142 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q3⁻¹)) q141
                          have q143 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps))
                          have q144 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q140 q142 q143) (And.right (And.right (Cash.L.Rules.inv q3)))
                          have q145 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ q34 q100 _ _ _ q32 q105 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.packD _ _ q144)
                          have q146 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q34 q100) Cash.Proof.Kind.eq q145
                          have q147 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)
                          have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q147 rfl
                          have q149 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps)
                          have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q149 (@Eq.refl Bool true)
                          have q151 := Cash.Proof.heqMul _ _ _ q146 (Cash.Proof.mulL _ _ _ _ _ _ q148 q150 q143)
                          have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q2 _ q37 _ 1 (@Cash.Proof.preL ℝ _ q41 _ q37 q37 1 (@Cash.Proof.epsL ℝ _ q37))) rfl
                          have q155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q2 _ q38 _ 1 (@Cash.Proof.preL ℝ _ q41 _ q38 q38 1 (@Cash.Proof.epsL ℝ _ q38))) rfl
                          have q156 := Cash.Proof.mulR _ _ _ _ _ _ q154 q155 (@Cash.Proof.ajs ℝ _ _ _)
                          have q159 := @Cash.Proof.cLeaf ℝ q6 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q160 := @Cash.Proof.cLeaf ℝ q6 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q161 := Cash.Proof.both _ _ _ _ _ _ _ q159 q160 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                          have q162 := @Cash.L.topD ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q58)
                          have q163 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨16, 0, 0⟩) rfl) q60 q162
                          have q164 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Wing.p k.base)) q71 (@Cash.Proof.aj ℝ _ _ _)
                          have q165 := @Cash.Proof.cLeaf ℝ q6 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q166 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (Wing.p (wing k u))) q165
                          have q167 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨16, 0, 0⟩ q58) (Cash.Proof.leaf ⟨0, 1, 0⟩ q38)
                          have q168 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ q58) (Cash.Proof.leaf ⟨0, 1, 0⟩ q38))
                          have q169 := Cash.Proof.normSub _ _ _ _ _ q164 q166 (Cash.Proof.left1 _ _ _ _ _ q167 q168)
                          have q170 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q169 (And.right r)
                          have q171 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q159 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q72 q160 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.packD _ _ q170)
                          have q179 := fun (q1 : ¬q2 / q3 * (Wing.p (wing k u) - Wing.p k.base) ≤ 16 * k.r) => have q74 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q73 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q85 := (fun
                            (q57 : Cash.L.D q44 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q44) q59 q78 (Cash.Proof.left1 _ _ _ _ _ q80 q81) _ _ 1 _ q57 q65 (Cash.L.packD _ _ q74)
                            (@Cash.L.topD ℝ q6 q83) (@Eq.refl Bool true) :); have q86 := (@Cash.L.weaken ℝ _ q44 1 3 rfl (Cash.L.refute _ _ q85) :); have q93 := (fun (q36 : Cash.L.D q46 3) => Cash.L.orClash _ _ _ _ q56 q86
                            (Cash.L.negD _ _ _ q91 q36) :); have q94 := (@Cash.L.unpackD ℝ q6 q46 Cash.Proof.Kind.eq (Cash.L.refute _ _ q93) :); have q97 := (fun (q95 : Cash.L.D q83 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                            (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q44) q59 q78 (Cash.Proof.left1 _ _ _ _ _ q80 q81) _ _ 1 _ (@Cash.L.topD ℝ q6 q44) q65 (Cash.L.packD _ _ q74) q95 rfl :);
                            have q98 := (@Cash.L.unpackD ℝ q6 q83 Cash.Proof.Kind.gt (Cash.L.refute _ _ q97) :); have q135 := (Cash.Proof.hadd _ _ _ _ _ q98 q134 (@Cash.Proof.right0 ℝ _ _ q100 q83 _ _ (@Cash.Proof.right1 ℝ _ q9 _ q83 _ _
                            (@Cash.Proof.ajs ℝ _ q83 _) (@Cash.Proof.aj ℝ _ q9 _)) (@Cash.Proof.aj ℝ _ _ q100)) :); have q138 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q94 q135 q137 :); have q158 := (fun (q153 : Cash.L.D
                            (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) (Cash.Proof.leaf ⟨0, 1, 0⟩ q38)) 5) => Cash.L.Product.conflict _ _ _ q156 _ _ 2 (Cash.L.refute _ _ q130) q153 (@Cash.L.negD ℝ _ q44 _ 1
                            (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.refute _ _ q85)) rfl :);
                            have q173 := (fun (q152 : Cash.L.D (Cash.Proof.node q40 q82) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q50 q59 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q75 (@Cash.Proof.azl ℝ _ _))
                            (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left1 ℝ _ q40 q82 _ _ q40 q80 (@Cash.Proof.azr ℝ _ q40)) 1 _ 6 _ (Cash.L.negD _ _ _ q161 (Cash.L.refute _ _ q158)) q163 q171 q152 rfl :); have q174 := (Cash.L.negD _ _ _
                            (@Cash.Proof.both ℝ _ q40 q82 _ _ _ _ _ q88 q80 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.refute _ _ q173) :); have q175 := (@Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
                            (Cash.Proof.leaf ⟨1, 0, 0⟩ q79)) Cash.Proof.Kind.ge q174 :); have q176 := (Cash.Proof.hadd _ _ _ _ _ q151 q175 (@Cash.Proof.ajs ℝ _ _ _) :);
                            have q177 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q138 q176 (@Cash.Proof.both ℝ _ _ q100 _ _ q9 _ _ (@Cash.Proof.left1 ℝ _ q9 _ _ _ q9 (@Cash.Proof.both ℝ _ q40 q82 _ _ _ _ _ q88 q80
                            (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ q6 q9)) (@Cash.Proof.right1 ℝ _ _ _ q100 _ _ q141 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ q9 _)) :);
                            have q178 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q35 q177 (@Cash.Proof.both ℝ _ _ q34 q9 _ _ _ _ q103 q139 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q178 :)
                          exact Classical.byContradiction q179))
    have b : 0 ≤ w+1 := by (set_option backward.isDefEq.respectTransparency false in
                            rename_i qqi1 qqi2 _
                            let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                            let qq4 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                            let qq5 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq4
                            let qq6 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq5) 1 Cash.Proof.eps)
                            have qq7 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq8 := Cash.Proof.left0 _ _ _ _ _ qq7 (@Cash.Proof.azl ℝ qq3 qq5)
                            have qq9 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl)
                            have qq10 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq11 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq12 := Cash.Proof.both _ _ _ _ _ _ _ qq10 qq11 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                            have qq13 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq14 := Cash.Proof.both _ _ _ _ _ _ _ qq7 qq13 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                            have qq15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ qq5 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) qq10)
                              (@Cash.Proof.ajs ℝ _ qq5 _)) (@HR.one_le_rad _ _ qqi2)
                            have qq16 := Cash.L.negD _ _ 6 qq12 (Cash.L.negD _ _ 5 qq14 (Cash.L.packD _ _ qq15))
                            have qq18 := fun (qq2 : Cash.L.D qq6 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq5) (@Cash.L.linkOne ℝ qq3 Cash.L.Rules.realLaw) qq8
                              (@Cash.Proof.azr ℝ qq3 qq6) _ 1 5 _ (@Cash.L.topD ℝ qq3 qq5) qq9 qq16 qq2 rfl
                            have qq19 := @Cash.L.unpackD ℝ qq3 qq6 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq18)
                            have qq20 := @Cash.Proof.hpos ℝ qq3 (⟨100000000, 0, 69314718⟩) rfl
                            have qq21 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                            have qq22 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq23 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                            have qq24 := Cash.L.log2Upper _ _ qq21 (Cash.Proof.left1 _ _ _ _ _ qq22 qq23)
                            have qq25 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                            have qq26 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                            have qq27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq26 rfl
                            have qq28 := Cash.Proof.mulL _ _ _ _ _ _ qq25 qq27 (@Cash.Proof.aj ℝ _ _ _)
                            have qq29 := Cash.L.posScaleD _ _ _ 1 qq20 qq28 (Cash.L.packD _ _ qq24)
                            have qq30 := @Cash.L.unpackD ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq29
                            have qq31 := @Cash.Proof.hpos ℝ qq3 (⟨4135133075367121, 0, 24999999⟩) rfl
                            have qq32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4135133075367121, 0, 24999999⟩) (⟨4135133075367121, 0, 24999999⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                            have qq33 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨4135133075367121, 0, 24999999⟩) (⟨0, 238629436, 0⟩) qq26 rfl
                            have qq34 := Cash.Proof.mulL _ _ _ _ _ _ qq32 qq33 (@Cash.Proof.aj ℝ _ _ _)
                            let qq36 := Cash.Proof.leaf ⟨4, 0, 0⟩ qq4
                            let qq37 := Cash.Proof.pre (Cash.L.Lg qq36) 1 Cash.Proof.eps
                            let qq38 := Cash.Proof.pre (rexp w) 1 Cash.Proof.eps
                            have qq39 := @Cash.Proof.cLeaf ℝ qq3 qq38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq40 := Cash.Proof.left0 _ _ _ _ _ qq39 (@Cash.Proof.azl ℝ qq3 qq36)
                            have qq41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq4) rfl
                            have qq44 := fun (qq42 : Cash.L.D qq5 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq5) (@Cash.L.linkOne ℝ qq3 Cash.L.Rules.realLaw) qq8
                              (@Cash.Proof.azr ℝ qq3 qq6) _ 1 5 _ qq42 qq9 qq16 (@Cash.L.topD ℝ qq3 qq6) rfl
                            have qq45 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨4, 0, 0⟩) rfl) qq41 (Cash.L.refute _ _ qq44)
                            have qq46 := @Cash.L.topD ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq38)
                            have qq47 := @Cash.Proof.cLeaf ℝ qq3 qq38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq48 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                            have qq49 := Cash.Proof.both _ _ _ _ _ _ _ qq47 qq48 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                            have qq50 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq4) rfl
                            have qq51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 4) (@Cash.Proof.normAtom ℝ qq3 (HR.rad K)) qq50
                            have qq52 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                            have qq53 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq38) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq4)
                            have qq54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (rexp w)) (Cash.Proof.normNeg _ _ _ qq51 qq52) qq53
                            have qq55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq54 big
                            have qq57 := fun (qq35 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq37) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps))) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                              (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq36) (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) qq40 (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                              (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ 6 _ qq45 qq46 (Cash.L.negD _ _ 5 qq49 (Cash.L.packD _ _ qq55)) qq35 rfl
                            have qq58 := @Cash.Proof.cLeaf ℝ qq3 qq37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq59 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq60 := Cash.Proof.both _ _ _ _ _ _ _ qq58 qq59 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                            let qq61 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq37
                            have qq62 := @Cash.L.unpackD ℝ qq3 (Cash.Proof.node qq61 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps))) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ qq60 (Cash.L.refute _ _ qq57))
                            let qq64 := Cash.Proof.node (Cash.Proof.node qq6 qq61) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                            have qq65 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                            have qq66 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have qq67 := Cash.L.assemble _ _ _ _ _ _ qq21 qq21 (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) qq65 qq66
                            have qq68 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq6
                            have qq69 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            have qq70 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg qq5) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq71 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq37)
                            have qq72 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq37)
                            have qq73 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq70 qq71) qq69 qq72
                            have qq74 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq67 (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq5) (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq36) qq50 qq68 qq73
                            have qq75 := @Cash.L.weaken ℝ _ qq5 1 3 rfl (Cash.L.refute _ _ qq44)
                            have qq76 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨4, 0, 0⟩) rfl) qq41 qq75
                            have qq77 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                            have qq78 := @Cash.Proof.cLeaf ℝ qq3 qq37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq79 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg qq5) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq80 := Cash.Proof.both _ _ _ _ _ _ _ qq79 qq78 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                            have qq81 := Cash.Proof.both _ _ _ _ _ _ _ qq80 qq77 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                            have qq83 := fun (qq63 : Cash.L.D qq64 3) => Cash.L.orClash _ _ _ _ qq74 qq76 (Cash.L.negD _ _ _ qq81 qq63)
                            have qq84 := @Cash.L.unpackD ℝ qq3 qq64 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq83)
                            have qq85 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) qq26 rfl
                            have qq86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq37) rfl
                            have qq87 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre (Cash.L.Lg qq5) 1 Cash.Proof.eps)
                            have qq88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq87 (@Eq.refl Bool true)
                            have qq89 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq5) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq37)
                            have qq90 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq5) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq37)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre
                              (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                            have qq91 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq88 qq86 qq89) qq85 qq90
                            have qq92 := Cash.Proof.hadd _ _ _ _ _ qq62 (Cash.Proof.heqMul _ _ _ qq84 qq91) (@Cash.Proof.both ℝ _ qq61 _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ qq61 _ _ qq78 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)
                              (@Cash.Proof.aj ℝ _ _ _))
                            have qq93 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre w 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq94 := Cash.Proof.both _ _ _ _ _ _ _ qq10 qq93 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                            have qq95 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre w 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq96 := Cash.Proof.both _ _ _ _ _ _ _ qq7 qq95 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                            have qq97 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ w _ _ _ _ (@Cash.Proof.normAtom ℝ _ w) (@Cash.Proof.normOne ℝ _)
                              (@Cash.Proof.ajs ℝ _ _ _)) qq94) (@Cash.Proof.azl ℝ _ _)
                            have qq101 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq102 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (log (rexp w))) qq101
                            have qq103 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps))
                            have qq104 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 w) qq102 qq103
                            have qq105 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq104 (And.right (Cash.L.Rules.exp w))
                            have qq106 := @Cash.Proof.hpos ℝ qq3 (⟨50000000, 0, 34657358⟩) rfl
                            have qq107 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                            have qq108 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                            have qq109 := Cash.L.log2Lower _ _ qq21 (Cash.Proof.left0 _ _ _ _ _ qq107 qq108)
                            have qq110 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq111 := Cash.Proof.both _ _ _ _ _ _ _ qq107 qq110 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                            have qq112 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                            have qq113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq26 rfl
                            have qq114 := Cash.Proof.mulL _ _ _ _ _ _ qq112 qq113 (@Cash.Proof.aj ℝ _ _ _)
                            have qq115 := Cash.L.posScaleD _ _ _ 2 qq106 qq114 (Cash.L.negD _ _ 1 qq111 (Cash.L.packD _ _ qq109))
                            have qq116 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                            have qq117 := Cash.Proof.both _ _ _ _ _ _ _ qq10 qq116 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                            have qq118 := @Cash.L.unpackD ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq117 qq115)
                            have qq119 := @Cash.Proof.hpos ℝ qq3 (⟨4135133050367121, 0, 24999999⟩) rfl
                            have qq120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4135133050367121, 0, 24999999⟩) (⟨0, 4135133050367121, 24999999⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                            have qq121 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨4135133050367121, 0, 24999999⟩) (⟨238629438, 0, 0⟩) qq26 rfl
                            have qq122 := Cash.Proof.mulL _ _ _ _ _ _ qq120 qq121 (@Cash.Proof.aj ℝ _ _ _)
                            have qq123 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq105)) (Cash.Proof.hmul _ _ _ _ _ qq118 qq119 qq122) (@Cash.Proof.right1 ℝ _ _ _ _ _ _
                              (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                            have qq124 := @Cash.Proof.aLeaf ℝ qq3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨0, 4135133050367121, 24999999⟩) (⟨0, 4135133075367121, 24999999⟩) rfl
                            have qq125 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨238629438, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                            have qq126 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 4135133075367121, 24999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                              ⟨238629438, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                            have qq127 := Cash.Proof.both _ _ _ _ _ _ _ qq124 (Cash.Proof.right0 _ _ _ _ _ qq95 qq125) qq126
                            have qq129 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨238629438, 0, 0⟩) (⟨238629436, 0, 0⟩) rfl
                            have qq130 := Cash.Proof.both _ _ _ _ _ _ _ qq101 qq129 (@Cash.Proof.azl ℝ _ _)
                            have qq131 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq5) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨238629436, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                            have qq132 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 4135133075367121, 24999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq5) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                              ⟨238629436, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                            have qq133 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq130 qq131) qq132
                            have qq137 := fun (qq1 : ¬0 ≤ w + 1) => have qq98 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq97 (Cash.Proof.negLE _ _ _ qq1) :); have qq99 := (Cash.L.negD _ _ 2 qq94 (Cash.L.negD _ _ 1 qq96
                              (Cash.L.packD _ _ qq98)) :); have qq100 := (@Cash.L.unpackD ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩
                              (Cash.Proof.pre w 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq99 :); have qq128 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq100 qq123 qq127 :);
                              have qq134 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq92 qq128 qq133 :); have qq135 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _
                              (Cash.Proof.hmul _ _ _ _ _ qq30 qq31 qq34) qq134 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                              (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :); have qq136 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq19 qq135 qq79 :); (Cash.Proof.hfalse qq136 :)
                            exact Classical.byContradiction qq137)
    have e : k.base.e x ≤ w+1 :=
      (entropy_bound f big).trans (by (set_option backward.isDefEq.respectTransparency false in
                                       let qq2 : ℝ := Nat.cast (wing k u).L
                                       let qq4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                       let qq5 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log qq2) 1 Cash.Proof.eps)
                                       have qq6 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 0⟩) rfl)
                                       let qq8 := Cash.Proof.pre qq2 1 Cash.Proof.eps
                                       have qq10 := @Cash.Proof.cLeaf ℝ qq4 qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have qq11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq10
                                       have qq12 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8)
                                       have qq13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) qq11 qq12
                                       let qq16 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq8
                                       have qq17 := And.left (And.right (@Cash.Rules.inv_rule ℝ qq4 qq2))
                                       let qq19 := qq2⁻¹
                                       have qq20 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq19 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have qq21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq19) qq20
                                       have qq22 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq19 1 Cash.Proof.eps))
                                       have qq23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) qq21 qq22
                                       let qq26 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq19 1 Cash.Proof.eps)
                                       have qq27 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre qq19 1 Cash.Proof.eps)
                                       have qq28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq27 (@Eq.refl Bool true)
                                       have qq29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ w _ _ _ 1 qq27) rfl
                                       have qq30 := @Cash.Proof.aj ℝ qq4 qq26 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 (Cash.Proof.pre qq19 1 Cash.Proof.eps)))
                                       let qq32 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))
                                       have qq35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                       have qq36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq19) qq35 (@Cash.Proof.azr ℝ qq4 qq26)
                                       have qq41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq35 (@Cash.Proof.azr ℝ qq4 qq16)
                                       have qq42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq41 (@Cash.Rules.natNonneg ℝ qq4 ((wing k u).L))
                                       have qq45 := fun (qq40 : qq2 < 0) => have qq43 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ qq2 _ _ _ (@Cash.Proof.normZero ℝ qq4) qq11 qq12) qq40 :);
                                         have qq44 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ qq43) (Cash.L.negD _ _ 5 qq10 (Cash.L.packD _ _ qq42)) :); (Cash.L.botD _ qq44 :)
                                       have qq47 := fun (qq33 : Cash.L.D qq26 2) => have qq39 := (fun (qq34 : 0 ≤ qq19) => have qq37 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq36 qq34 :); have qq38 := (Cash.L.intersect _ 5 _
                                         (Cash.L.packD _ _ qq37) qq33 :); (Cash.L.botD _ qq38 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ qq4 qq2)) qq39 qq45 :)
                                       let qq49 := Cash.Proof.node qq26 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 (Cash.Proof.pre qq19 1 Cash.Proof.eps)))
                                       have qq50 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                       have qq51 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 w) (@Cash.Proof.normOne ℝ qq4) qq50
                                       have qq52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                       have qq53 := Cash.Proof.normSub _ _ _ _ _ qq51 qq52 (@Cash.Proof.azr ℝ qq4 qq32)
                                       have qq54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq53 b
                                       have qq55 := Cash.Proof.normMul _ _ _ _ _ qq51 (@Cash.Proof.normAtom ℝ qq4 qq19) (Cash.Proof.mulL _ _ _ _ _ _ qq28 qq29 qq30)
                                       have qq56 := Eq.trans (@Cash.Rules.div_rule ℝ qq4 (w + 1) qq2) qq55
                                       have qq57 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have qq58 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre w 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have qq59 := Cash.Proof.both _ _ _ _ _ _ _ qq57 qq58 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                       have qq60 := @Cash.Proof.ajs ℝ qq4 qq26 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                       have qq61 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 (Cash.Proof.pre qq19 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))
                                       have qq62 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq26) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1
                                         (Cash.Proof.pre qq19 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)))
                                       have qq63 := Cash.Proof.normSub _ _ _ _ _ qq56 (Cash.Proof.normNeg _ _ _ qq51 qq59) (Cash.Proof.both _ _ _ _ _ _ _ qq60 qq61 qq62)
                                       have qq65 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have qq66 := Cash.Proof.both _ _ _ _ _ _ _ qq65 qq20 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                       have qq67 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre w 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have qq68 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre w 1 (Cash.Proof.pre qq19 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have qq69 := Cash.Proof.both _ _ _ _ _ _ _ qq68 qq67 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                       have qq70 := Cash.Proof.both _ _ _ _ _ _ _ qq66 qq69 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                       have qq71 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))
                                       have qq72 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                       have qq73 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq19 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have qq74 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))
                                       have qq75 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre w 1 (Cash.Proof.pre qq19 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have qq76 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq73 qq72) (Cash.Proof.left0 _ _ _ _ _ qq75 qq74) qq71
                                       let qq77 := Cash.Proof.pre (Cash.L.Lg qq49) 1 Cash.Proof.eps
                                       have qq78 := @Cash.Proof.cLeaf ℝ qq4 qq77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let qq79 := Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps
                                       let qq80 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq79
                                       have qq81 := Cash.Proof.left1 _ _ _ _ _ qq78 (@Cash.Proof.azr ℝ qq4 qq80)
                                       let qq82 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq77
                                       have qq101 := @Cash.Proof.cLeaf ℝ qq4 qq8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have qq102 := Cash.Proof.both _ _ _ _ _ _ _ qq57 qq101 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                       have qq111 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (log qq2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have qq112 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (log qq2)) qq111
                                       have qq113 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (log qq2⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have qq114 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (log qq2⁻¹)) qq113
                                       have qq115 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log qq2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log qq2⁻¹) 1 Cash.Proof.eps))
                                       have qq116 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq112 qq114 qq115) (And.right (And.right (Cash.L.Rules.inv qq2)))
                                       have qq117 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (log qq2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have qq118 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (log qq2⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have qq119 := Cash.Proof.both _ _ _ _ _ _ _ qq117 qq118 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                       let qq120 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log qq2⁻¹) 1 Cash.Proof.eps)
                                       have qq121 := @Cash.L.unpackD ℝ qq4 (Cash.Proof.node qq5 qq120) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 qq119 (Cash.L.packD _ _ qq116))
                                       have qq122 := @Cash.Proof.epsR ℝ qq4 (Cash.Proof.pre (log qq2) 1 Cash.Proof.eps)
                                       have qq123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq122 (@Eq.refl Bool true)
                                       have qq124 := @Cash.Proof.epsR ℝ qq4 (Cash.Proof.pre (log qq2⁻¹) 1 Cash.Proof.eps)
                                       have qq125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq124 (@Eq.refl Bool true)
                                       have qq126 := Cash.Proof.heqMul _ _ _ qq121 (Cash.Proof.mulL _ _ _ _ _ _ qq123 qq125 qq115)
                                       have qq130 := @Cash.Proof.cLeaf ℝ qq4 qq79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have qq131 := Cash.Proof.both _ _ _ _ _ _ _ qq130 qq78 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                       let qq135 := Cash.Proof.node qq80 (Cash.Proof.node qq82 qq120)
                                       have qq136 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) (@Cash.Proof.normAtom ℝ qq4 qq2) (@Cash.Proof.normAtom ℝ qq4 qq19)
                                       have qq137 := Cash.L.linkGiven _ _ _ qq136 (@Cash.Proof.normAtom ℝ qq4 (log qq2⁻¹))
                                       have qq138 := @Cash.Proof.cLeaf ℝ qq4 qq79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have qq139 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq77)
                                       have qq140 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq77)
                                       have qq141 := Cash.Proof.both _ _ _ _ _ _ _ qq138 (Cash.Proof.left1 _ _ _ _ _ qq118 qq139) qq140
                                       have qq142 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq32) qq137 (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq49) (Cash.Proof.mulL _ _ _ _ _ _ qq28 qq29 qq30)
                                         (@Cash.Proof.aj ℝ qq4 qq80 qq120) qq141
                                       have qq150 := fun (qq1 : ¬(w + 1) / qq2 ≤ w + 1) => have qq64 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq63 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq84 := (fun (qq48 : Cash.L.D qq49 6) =>
                                         Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq32) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq49) qq76 qq81 5 _ 2 _ (Cash.L.packD _ _ qq54) qq48
                                         (Cash.L.negD _ _ 1 qq70 (Cash.L.packD _ _ qq64)) (@Cash.L.topD ℝ qq4 (Cash.Proof.node qq80 qq82)) (@Eq.refl Bool true) :); have qq86 := (fun (qq31 : Cash.L.D qq32 6) => Cash.L.Product.conflict _ _ _
                                         (Cash.Proof.mulL _ _ _ _ _ _ qq28 qq29 qq30) _ _ _ qq31 (Cash.L.refute _ _ qq47) (Cash.L.refute _ _ qq84) rfl :); have qq88 := (fun (qq25 : Cash.L.D qq26 6) => Cash.L.Product.conflict _ _ _
                                         (Cash.Proof.mulL _ _ _ _ _ _ qq28 qq29 qq30) _ _ _ (Cash.L.refute _ _ qq86) qq25 (Cash.L.refute _ _ qq84) rfl :); have qq90 := (fun (qq18 : qq19 ≤ 0) =>
                                         have qq24 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq23 qq18 :); have qq89 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq24) (Cash.L.negD _ _ _ qq20 (Cash.L.refute _ _ qq88)) :);
                                         (Cash.L.botD _ qq89 :) :); have qq95 := (fun (qq15 : Cash.L.D qq16 6) => have qq94 := (fun (qq91 : 0 < qq2) => have qq92 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq41 qq91 :);
                                         have qq93 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ qq92) qq15 :); (Cash.L.botD _ qq93 :) :); (Or.elim qq17 qq90 qq94 :) :); have qq96 := (@Cash.L.weaken ℝ _ qq16 1 3 rfl
                                         (Cash.L.refute _ _ qq95) :); have qq98 := (fun (qq9 : qq2 = 0) => have qq14 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq13 qq9 :); have qq97 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ qq14)
                                         (Cash.L.negD _ _ _ qq10 qq96) :); (Cash.L.botD _ qq97 :) :); have qq106 := (fun (qq7 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8)) 1) =>
                                         have qq104 := (fun (qq99 : 1 ≤ qq2) => have qq100 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq2 _ qq16 _ _ (@Cash.Proof.normAtom ℝ qq4 qq2)
                                         (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ qq4) qq57) (@Cash.Proof.ajs ℝ _ qq16 _)) qq99 :); have qq103 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq100)
                                         (Cash.L.negD _ _ _ qq102 qq7) :); (Cash.L.botD _ qq103 :) :); (Or.elim (Cash.L.Rules.natGap ((wing k u).L)) qq98 qq104 :) :); have qq107 := (Cash.L.negD _ _ _ qq102 (Cash.L.refute _ _ qq106) :);
                                         have qq109 := (fun (qq3 : Cash.L.D qq5 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ qq2 _ qq5 (@Cash.Proof.normAtom ℝ _ qq2) (@Cash.Proof.normAtom ℝ _ _))
                                         (@Cash.L.linkOne ℝ qq4 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ qq4 qq5) _ 1 5 _
                                         (@Cash.L.topD ℝ _ _) qq6 qq107 qq3 rfl :); have qq110 := (@Cash.L.unpackD ℝ qq4 qq5 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq109) :); have qq129 := (fun (qq127 : Cash.L.D
                                         (Cash.Proof.node qq80 qq82) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq32) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq49) qq76 qq81 _ _ 2 _
                                         (Cash.L.refute _ _ qq86) (@Cash.L.topD ℝ qq4 qq49) (Cash.L.negD _ _ 1 qq70 (Cash.L.packD _ _ qq64)) qq127 rfl :); have qq132 := (Cash.L.negD _ _ _ qq131 (Cash.L.refute _ _ qq129) :);
                                         have qq133 := (@Cash.L.unpackD ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq79) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq77)) Cash.Proof.Kind.gt qq132 :); have qq143 := (@Cash.L.weaken ℝ _ qq49 1 3 rfl
                                         (Cash.L.refute _ _ qq84) :); have qq145 := (fun (qq134 : Cash.L.D qq135 3) => Cash.L.orClash _ _ _ _ qq142 qq143 (@Cash.L.negD ℝ _ qq135 _ 3 (@Cash.Proof.both ℝ _ qq80 _ _ _ _ _ _ qq130
                                         (@Cash.Proof.both ℝ _ qq82 qq120 _ _ _ _ _ qq78 qq113 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) qq134) :);
                                         have qq146 := (@Cash.L.unpackD ℝ qq4 qq135 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq145) :); have qq147 := (Cash.Proof.hadd _ _ _ _ _ qq133 qq146 (@Cash.Proof.both ℝ _ _ _ qq80 _ _ qq120 qq120 qq138
                                         (@Cash.Proof.right0 ℝ _ qq82 qq120 _ _ qq120 (@Cash.Proof.cLeaf ℝ _ qq77 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ qq120)) (@Cash.Proof.azl ℝ _ qq120)) :);
                                         have qq148 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq126 qq147 (@Cash.Proof.left1 ℝ _ _ _ qq120 _ _ qq118 (@Cash.Proof.azr ℝ _ _)) :);
                                         have qq149 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq110 qq148 qq111 :); (Cash.Proof.hfalse qq149 :)
                                       exact Classical.byContradiction qq150))
    rw [Wing.cost,Wing.cost]
    change _ ≤ (k.base.h x - _ * k.base.e x) + _
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 qqi3 qqi4 _
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
     have qq7 := fun (qq1 : ¬Wing.h k.base x - Wing.q k.base * Wing.e k.base x ≤ Wing.h k.base x - Wing.q (wing k u) * Wing.e k.base x + 16 * k.r * (w + 1)) => have qq3 : (0 : ℝ) ≤ (Wing.q (wing k u) - Wing.q k.base) := ((And.left q) :);
       have qq4 : ((Wing.q (wing k u) - Wing.q k.base) : ℝ) ≤ (16 * k.r) := ((And.right q) :);
       have qq5 : ((Wing.h k.base x - Wing.q (wing k u) * Wing.e k.base x + 16 * k.r * (w + 1)) : ℝ) < (Wing.h k.base x - Wing.q k.base * Wing.e k.base x) := ((not_le.mp qq1) :);
       (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr qq3) (sub_nonneg.mpr e)) + (mul_nonneg (sub_nonneg.mpr qq4) (sub_nonneg.mpr b)) + qq5 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction qq7)
  · suffices s : k.base.fuel K w - (k.wing u).fuel K w ≤ 4*k.r by
      rw [Wing.deficit,Wing.deficit]
      change _ ≤ (_ - k.base.e x) + _
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 qi3 qi4 _
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
       have q5 := fun (q1 : ¬Wing.fuel k.base K w - Wing.e k.base x ≤ Wing.fuel (wing k u) K w - Wing.e k.base x + 4 * k.r) =>
         have q3 : ((Wing.fuel (wing k u) K w - Wing.e k.base x + 4 * k.r) : ℝ) < (Wing.fuel k.base K w - Wing.e k.base x) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination s + q3 : (0 : ℝ) < 0) :)
       exact Classical.byContradiction q5)
    rw [Wing.fuel,Wing.fuel,k.L,k.m]
    have b : k.base.m * ((k.wing u).b.ell - k.base.b.ell) / dimℚ K / k.base.L ≤ 4*k.r := by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 _
       let q2 : ℝ := Nat.cast k.base.m
       let q3 := Band.ell (wing k u).b
       let q4 := Band.ell k.base.b
       have q5 := @NumberField.to_charZero _ _ qi2
       let q6 : ℝ := Nat.cast (finrank ℚ K)
       let q7 : ℝ := Nat.cast k.base.L
       have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
       let q10 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)
       let q12 := Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps
       have q14 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q15 := Cash.Proof.left0 _ _ _ _ _ q14 (@Cash.Proof.azl ℝ q10 q11)
       have q16 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 0⟩) rfl)
       have q17 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q10) q17
       have q19 := @Cash.Proof.ajs ℝ q10 q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
       have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q2) q18 q19
       have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 (And.left (mL k.base))
       have q22 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q23 := Cash.Proof.both _ _ _ _ _ _ _ q14 q22 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       have q24 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q25 := Cash.Proof.both _ _ _ _ _ _ _ q17 q24 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       have q26 := Cash.L.negD _ _ 6 q25 (Cash.L.negD _ _ 5 q23 (Cash.L.packD _ _ q21))
       have q28 := fun (q13 : Cash.L.D q11 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q11) (@Cash.L.linkOne ℝ q10 Cash.L.Rules.realLaw) q15 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q13 q16 q26
         (@Cash.L.topD ℝ _ _) rfl
       have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q7 q2 _ _ _ (@Cash.Proof.normAtom ℝ _ q7) (@Cash.Proof.normNeg ℝ _ q2 q11 _ (@Cash.Proof.normAtom ℝ q10 q2) q22) (@Cash.Proof.ajs ℝ _ _ _)) (And.left
         (And.right (mL k.base)))
       have q30 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre q7 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q31 := Cash.Proof.both _ _ _ _ _ _ _ q24 q30 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       have q33 := fun (q9 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q7) 1 Cash.Proof.eps))) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
         (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q11) (@Cash.L.linkGiven ℝ _ _ q7 _ _ (@Cash.Proof.normAtom ℝ _ q7) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left1 ℝ _ q11 _ _ _ q11 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
         (@Cash.Proof.azr ℝ _ q11)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ 6 _ (Cash.L.refute _ _ q28) (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 q31 (Cash.L.packD _ _ q29)) q9 rfl
       have q34 := @Cash.Proof.cLeaf ℝ q10 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q35 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (log q7) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q36 := Cash.Proof.both _ _ _ _ _ _ _ q34 q35 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
       let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q7) 1 Cash.Proof.eps)
       have q39 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q37 q38) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q36 (Cash.L.refute _ _ q33))
       let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q6) 1 Cash.Proof.eps)
       have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) q18 (@Cash.Proof.ajs ℝ _ _ _)) (@deg_one _ _ qi2)
       have q43 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre q6 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q44 := Cash.Proof.both _ _ _ _ _ _ _ q14 q43 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       have q45 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre q6 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q46 := Cash.Proof.both _ _ _ _ _ _ _ q17 q45 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       have q47 := Cash.L.negD _ _ 6 q46 (Cash.L.negD _ _ 5 q44 (Cash.L.packD _ _ q42))
       have q49 := fun (q40 : Cash.L.D q41 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q6 _ q41 (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkOne ℝ q10 Cash.L.Rules.realLaw)
         (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q14 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ q10 q41) _ 1 5 _ (@Cash.L.topD ℝ _ _) q16 q47 q40 rfl
       have q50 := @Cash.L.unpackD ℝ q10 q41 Cash.Proof.Kind.ge (Cash.L.refute _ _ q49)
       let q52 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q3 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q4 1 Cash.Proof.eps)))
       let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q52) 1 Cash.Proof.eps)
       let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q6⁻¹) 1 Cash.Proof.eps)
       let q55 := q6⁻¹
       let q56 := Cash.Proof.pre q55 1 Cash.Proof.eps
       let q57 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q3 1 q56))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q4 1 q56)))
       let q58 := Cash.Proof.pre (Cash.L.Lg q57) 1 Cash.Proof.eps
       let q59 := Cash.Proof.node q53 (Cash.Proof.node q54 (Cash.Proof.leaf ⟨0, 1, 0⟩ q58))
       have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q2 _ q56 _ 1 (@Cash.Proof.preL ℝ _ q3 _ q56 q56 1 (@Cash.Proof.epsL ℝ _ q56))) rfl
       have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q2 _ q56 _ 1 (@Cash.Proof.preL ℝ _ q4 _ q56 q56 1 (@Cash.Proof.epsL ℝ _ q56))) rfl
       have q62 := Cash.Proof.mulL _ _ _ _ _ _ q60 q61 (@Cash.Proof.aj ℝ _ _ _)
       have q63 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q6 q6 _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normAtom ℝ _ q55)) (@Cash.Proof.normAtom ℝ q10 (log q6⁻¹))
       have q64 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg q52) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q65 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (log q6⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q66 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q58)
       have q67 := Cash.Proof.both _ _ _ _ _ _ _ q64 (Cash.Proof.left0 _ _ _ _ _ q65 q66) q66
       have q68 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q52) q63 (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q57) q62 (@Cash.Proof.aj ℝ q10 q53 q54) q67
       let q70 := q7⁻¹
       have q71 := @Cash.Proof.epsL ℝ q10 (Cash.Proof.pre q70 1 Cash.Proof.eps)
       have q72 := Cash.Proof.preL q3 _ _ _ 1 (Cash.Proof.preL q55 _ _ _ 1 q71)
       have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q72) rfl
       have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q2 _ _ _ 1 (@Cash.Proof.preL ℝ _ q4 q56 _ _ 1 (Cash.Proof.preL q55 _ _ _ 1 q71))) rfl
       let q75 := Cash.Proof.pre q55 1 (Cash.Proof.pre q70 1 Cash.Proof.eps)
       let q76 := Cash.Proof.pre q2 1 (Cash.Proof.pre q3 1 q75)
       let q77 := Cash.Proof.pre q2 1 (Cash.Proof.pre q4 1 q75)
       have q78 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q76) (Cash.Proof.leaf ⟨0, 1, 0⟩ q77)
       have q80 := And.right (And.right (@Cash.Rules.inv_rule ℝ q10 q7))
       have q89 := fun (q87 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 1 Cash.Proof.eps)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q11) (@Cash.L.linkGiven ℝ _ _ q7 _ q38
         (@Cash.Proof.normAtom ℝ _ q7) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left1 ℝ _ q11 _ _ _ q11 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q11)) (@Cash.Proof.left1 ℝ _ _ _ q38 _ _ q35 (@Cash.Proof.azr ℝ _ _)) _ _ 6 _
         (Cash.L.refute _ _ q28) q87 (Cash.L.negD _ _ 5 q31 (Cash.L.packD _ _ q29)) (@Cash.L.topD ℝ _ _) rfl
       have q91 := fun (q85 : q7 ≤ 0) => have q86 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q7 _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.normNeg ℝ _ q7 _ _ (@Cash.Proof.normAtom ℝ _ q7) q30)
         (@Cash.Proof.azl ℝ _ _)) q85 :); have q90 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q86) (Cash.L.negD _ _ _ q30 (Cash.L.refute _ _ q89)) :); (Cash.L.botD _ q90 :)
       have q92 := fun (q79 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q70 1 Cash.Proof.eps)) 6) => have q84 := (fun (q81 : 0 < q70) => have q82 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q70 _ _ _ _
         (@Cash.Proof.normAtom ℝ _ q70) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q81 :); have q83 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q82) q79 :);
         (Cash.L.botD _ q83 :) :); (Or.elim (And.left q80) q84 q91 :)
       let q94 := Cash.Proof.pre k.r 1 Cash.Proof.eps
       have q95 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨4, 0, 0⟩ q94)
       have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q94) rfl
       have q97 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q10) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       have q98 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q94)
       have q99 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 k.r) q97 q98
       have q100 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q99 (And.left (spread k))
       have q101 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q10 (⟨4, 0, 0⟩) rfl) q96 (Cash.L.packD _ _ q100)
       have q102 := @Cash.Proof.epsL ℝ q10 (Cash.Proof.pre q3 1 Cash.Proof.eps)
       have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q102) rfl
       have q104 := @Cash.Proof.epsL ℝ q10 (Cash.Proof.pre q4 1 Cash.Proof.eps)
       have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q104) rfl
       have q106 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q3 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q4 1 Cash.Proof.eps)))
       have q107 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q2) (@Cash.Proof.normSub ℝ _ q3 q4 _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ q4 _ _ (@Cash.Proof.normAtom ℝ _ q4)
         (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.mulR _ _ _ _ _ _ q103 q105 q106)
       have q108 := Cash.Proof.normMul _ _ _ _ _ q107 (@Cash.Proof.normAtom ℝ q10 q55) q62
       have q109 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ q6) q108) (@Cash.Proof.normAtom ℝ q10 q70) (Cash.Proof.mulL _ _ _ _ _ _ q73 q74 q78)
       have q110 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 q94) rfl
       have q111 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q10 4) (@Cash.Proof.normAtom ℝ q10 k.r) q110
       have q112 := @Cash.Proof.cLeaf ℝ q10 q94 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
       have q113 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ q7) q109) (Cash.Proof.normNeg _ _ _ q111 q112) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       have q115 := @Cash.Proof.cLeaf ℝ q10 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q116 := @Cash.Proof.cLeaf ℝ q10 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q117 := @Cash.Proof.cLeaf ℝ q10 q94 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
       have q118 := Cash.Proof.both _ _ _ _ _ _ _ q116 q117 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       have q119 := Cash.Proof.both _ _ _ _ _ _ _ q115 q118 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       have q120 := @Cash.Proof.cLeaf ℝ q10 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q121 := @Cash.Proof.cLeaf ℝ q10 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q122 := Cash.Proof.both _ _ _ _ _ _ _ q121 q112 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       have q123 := Cash.Proof.both _ _ _ _ _ _ _ q120 q122 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       have q125 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q77) (Cash.Proof.leaf ⟨1, 0, 0⟩ q76))
       have q126 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q76)
       have q127 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q77) (Cash.Proof.leaf ⟨1, 0, 0⟩ q76)
       have q128 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q117 q126) q127
       let q129 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q94)) 1 Cash.Proof.eps
       have q130 := @Cash.Proof.cLeaf ℝ q10 q129 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q131 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q77) (Cash.Proof.leaf ⟨1, 0, 0⟩ q76))) 1 Cash.Proof.eps
       have q132 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q131)
       let q134 := Cash.Proof.leaf ⟨0, 1, 0⟩ q129
       let q135 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q131) q134
       have q138 := Cash.Proof.both _ _ _ _ _ _ _ q120 q121 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       have q142 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg q52) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q143 := @Cash.Proof.cLeaf ℝ q10 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q144 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (log q6⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q145 := Cash.Proof.both _ _ _ _ _ _ _ q144 q143 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       have q146 := Cash.Proof.both _ _ _ _ _ _ _ q142 q145 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       let q152 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
       let q153 := Cash.Proof.pre (Cash.L.Lg q152) 1 Cash.Proof.eps
       have q157 := And.right (And.right (@Cash.Rules.inv_rule ℝ q10 q6))
       have q166 := fun (q164 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q6 _ q41 (@Cash.Proof.normAtom ℝ _ q6)
         (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkOne ℝ q10 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q14 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ q10 q41) _ 1 5 _ q164 q16 q47 (@Cash.L.topD ℝ q10 q41) rfl
       have q168 := fun (q162 : q6 ≤ 0) => have q163 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q6 _ _ _ (@Cash.Proof.normZero ℝ q10) (@Cash.Proof.normNeg ℝ _ q6 _ _ (@Cash.Proof.normAtom ℝ _ q6) q43)
         (@Cash.Proof.azl ℝ _ _)) q162 :); have q167 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q163) (Cash.L.negD _ _ _ q43 (Cash.L.refute _ _ q166)) :); (Cash.L.botD _ q167 :)
       have q169 := fun (q156 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q56) 6) => have q161 := (fun (q158 : 0 < q55) => have q159 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q55 _ _ _ _
         (@Cash.Proof.normAtom ℝ q10 q55) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q10) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q158 :); have q160 := (Cash.L.intersect _ 1 _
         (Cash.L.packD _ _ q159) q156 :); (Cash.L.botD _ q160 :) :); (Or.elim (And.left q157) q161 q168 :)
       have q174 := @Cash.L.topD ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q94)
       have q175 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q10 (⟨4, 0, 0⟩) rfl) q96 q174
       have q176 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q177 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q4) q176
       have q178 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
       have q179 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q3) q177 q178
       have q180 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q181 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q182 := Cash.Proof.both _ _ _ _ _ _ _ q180 q181 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       have q183 := Cash.Proof.normSub _ _ _ _ _ q111 (Cash.Proof.normNeg _ _ _ q179 q182) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       have q184 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q183 (ell k h)
       have q185 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q186 := Cash.Proof.both _ _ _ _ _ _ _ q185 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q112 q176 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       have q189 := @Cash.Proof.cLeaf ℝ q10 q153 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q190 := Cash.Proof.both _ _ _ _ _ _ _ q189 q130 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       let q191 := Cash.Proof.leaf ⟨0, 1, 0⟩ q153
       let q194 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q7⁻¹) 1 Cash.Proof.eps)
       let q195 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q58) q194) (Cash.Proof.leaf ⟨0, 1, 0⟩ q131)
       have q196 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q7 q7 _ _ (@Cash.Proof.normAtom ℝ _ q7) (@Cash.Proof.normAtom ℝ _ q7) (@Cash.Proof.normAtom ℝ q10 q70)) (@Cash.Proof.normAtom ℝ q10 (log q7⁻¹))
       have q197 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q58) q194
       have q198 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (log q7⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q199 := Cash.Proof.both _ _ _ _ _ _ _ q143 q198 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       have q200 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q131)
       have q201 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q57) q196 q125 (Cash.Proof.mulL _ _ _ _ _ _ q73 q74 q78) q197 (Cash.Proof.left0 _ _ _ _ _ q199 q200)
       have q202 := @Cash.Proof.cLeaf ℝ q10 q131 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q203 := @Cash.Proof.cLeaf ℝ q10 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q204 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (log q7⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q205 := Cash.Proof.both _ _ _ _ _ _ _ q203 q204 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       have q206 := Cash.Proof.both _ _ _ _ _ _ _ q205 q202 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       have q211 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ q194 _ q54 _ (@Cash.Proof.left1 ℝ _ q54 _ _ _ q54 q143 (@Cash.Proof.azr ℝ _ q54)) (@Cash.Proof.aj ℝ _ q54 q194)) (@Cash.Proof.aj ℝ _ q53 _)
       have q212 := @Cash.Proof.aj ℝ q10 q41 (Cash.Proof.leaf ⟨0, 1, 0⟩ q131)
       have q213 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q41 (Cash.Proof.leaf ⟨0, 1, 0⟩ q131)) q191
       have q214 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node (Cash.Proof.node q41 (Cash.Proof.leaf ⟨0, 1, 0⟩ q131)) q191) (Cash.Proof.leaf ⟨1, 0, 0⟩ q129)
       have q215 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q212 q213) q214
       have q216 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q53 (Cash.Proof.node q54 q194)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node q41 (Cash.Proof.leaf ⟨0, 1, 0⟩ q131)) q191) (Cash.Proof.leaf ⟨1, 0, 0⟩ q129))
       have q218 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (log q6) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q219 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 (log q6)) q218
       have q220 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 (log q6⁻¹)) q144
       have q221 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q6) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q6⁻¹) 1 Cash.Proof.eps))
       have q222 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q219 q220 q221) (And.right (And.right (Cash.L.Rules.inv q6)))
       have q223 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (log q6) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q224 := Cash.Proof.both _ _ _ _ _ _ _ q65 q223 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       have q225 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q54 q41) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q224 (Cash.L.packD _ _ q222))
       have q226 := @Cash.Proof.epsR ℝ q10 (Cash.Proof.pre (log q6⁻¹) 1 Cash.Proof.eps)
       have q227 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q226 (@Eq.refl Bool true)
       have q228 := @Cash.Proof.epsR ℝ q10 (Cash.Proof.pre (log q6) 1 Cash.Proof.eps)
       have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q228 (@Eq.refl Bool true)
       have q230 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q6⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q6) 1 Cash.Proof.eps))
       have q231 := Cash.Proof.heqMul _ _ _ q225 (Cash.Proof.mulL _ _ _ _ _ _ q227 q229 q230)
       let q238 := Cash.Proof.node q53 (Cash.Proof.node q191 q37)
       have q239 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q11) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q152) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q52)
         (Cash.Proof.mulR _ _ _ _ _ _ q103 q105 q106) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.left1 ℝ _ q53 _ _ _ q53 (@Cash.Proof.both ℝ _ q191 q37 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q153 _ _ (@Eq.refl Bool true))
         (@Cash.Proof.cLeaf ℝ _ q12 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ q53))
       have q243 := @Cash.Proof.epsR ℝ q10 (Cash.Proof.pre (Cash.L.Lg q52) 1 Cash.Proof.eps)
       have q244 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q243 (@Eq.refl Bool true)
       have q245 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q153) rfl
       have q246 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q12) rfl
       have q247 := Cash.Proof.mulL _ _ _ _ _ _ q245 q246 (@Cash.Proof.aj ℝ _ _ _)
       have q248 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q52) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q153) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12))
       have q251 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (log q7) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q252 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 (log q7)) q251
       have q253 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 (log q7⁻¹)) q204
       have q254 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q7⁻¹) 1 Cash.Proof.eps))
       have q255 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q252 q253 q254) (And.right (And.right (Cash.L.Rules.inv q7)))
       have q256 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ q194 q38 _ _ _ q198 q35 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) (Cash.L.packD _ _ q255)
       have q257 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q194 q38) Cash.Proof.Kind.eq q256
       have q258 := @Cash.Proof.epsR ℝ q10 (Cash.Proof.pre (log q7) 1 Cash.Proof.eps)
       have q259 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q258 rfl
       have q260 := @Cash.Proof.epsR ℝ q10 (Cash.Proof.pre (log q7⁻¹) 1 Cash.Proof.eps)
       have q261 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q260 (@Eq.refl Bool true)
       have q262 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q7⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q7) 1 Cash.Proof.eps))
       have q263 := Cash.Proof.heqMul _ _ _ q257 (Cash.Proof.mulL _ _ _ _ _ _ q261 q259 q262)
       have q265 := @Cash.Proof.cLeaf ℝ q10 q153 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q266 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q41 _ _ _ _ _ _ q218 q202 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) q265 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       have q267 := @Cash.Proof.cLeaf ℝ q10 q129 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q268 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
       have q269 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q7) 1 Cash.Proof.eps))
       have q270 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q267 q268) q269
       have q271 := @Cash.Proof.azl ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q7) 1 Cash.Proof.eps)))
       have q272 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q53 _ _ _ _ _ _ q142 (@Cash.Proof.both ℝ _ q54 q194 _ _ _ _ _ q144 q204 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) (@Cash.Proof.azl ℝ q10 Cash.Proof.z))
         (Cash.Proof.both _ _ _ _ _ _ _ q266 q270 q271) q271
       have q275 := fun (q1 : ¬q2 * (q3 - q4) / q6 / q7 ≤ 4 * k.r) => have q114 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q113 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q124 := (Cash.L.negD _ _ 2 q123 (Cash.L.negD _ _ 1 q119
         (Cash.L.packD _ _ q114)) :); have q137 := (fun (q93 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q77) (Cash.Proof.leaf ⟨0, 1, 0⟩ q76)) 5) => have q133 := (Cash.L.negD _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q120 q121
         (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) q93 :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ q125 q95 q128 (Cash.Proof.left1 _ _ _ _ _ q130 q132) 6 _ 1 _ q133 q101 q124 (@Cash.L.topD ℝ q10 q135) (@Eq.refl Bool true) :) :); have q140 := (fun
         (q69 : Cash.L.D q57 6) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q73 q74 q78) _ _ 1 q69 (Cash.L.refute _ _ q92) (Cash.L.negD _ _ _ q138 (Cash.L.refute _ _ q137)) rfl :);
         have q141 := (@Cash.L.weaken ℝ _ q57 1 3 rfl (Cash.L.refute _ _ q140) :); have q148 := (fun (q51 : Cash.L.D q59 3) => Cash.L.orClash _ _ _ _ q68 q141 (Cash.L.negD _ _ _ q146 q51) :);
         have q149 := (@Cash.L.unpackD ℝ q10 q59 Cash.Proof.Kind.eq (Cash.L.refute _ _ q148) :); have q150 := (Cash.Proof.hadd _ _ _ _ _ q50 q149 (@Cash.Proof.ajs ℝ q10 q41 q59) :); have q171 := (fun (q155 : Cash.L.D q52 6) =>
         Cash.L.Product.conflict _ _ _ q62 _ _ _ q155 (Cash.L.refute _ _ q169) (Cash.L.refute _ _ q140) rfl :); have q173 := (fun (q154 : Cash.L.D q152 6) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q103 q105 q106) _ _ _
         (Cash.L.refute _ _ q28) q154 (Cash.L.refute _ _ q171) rfl :); have q188 := (fun (q151 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q153) q134) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
         (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q152) q95 (@Cash.Proof.left1 ℝ _ _ _ _ _ q152 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q117 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left1 ℝ _ _ q134 _ _ _ q130
         (@Cash.Proof.azr ℝ _ _)) _ _ 6 _ (Cash.L.refute _ _ q173) q175 (Cash.L.negD _ _ 5 q186 (Cash.L.packD _ _ q184)) q151 rfl :); have q192 := (@Cash.L.unpackD ℝ q10 (Cash.Proof.node q191 (Cash.Proof.leaf
         ⟨1, 0, 0⟩ q129)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q190 (Cash.L.refute _ _ q188)) :); have q208 := (fun (q193 : Cash.L.D q195 3) => Cash.L.orClash _ _ _ _ q201 (@Cash.L.negD ℝ _ _ _ 3 q138 (@Cash.L.weaken ℝ _ _ 2 3
         (@Eq.refl Bool true) (Cash.L.refute _ _ q137))) (Cash.L.negD _ _ _ q206 q193) :); have q209 := (@Cash.L.unpackD ℝ q10 q195 Cash.Proof.Kind.eq (Cash.L.refute _ _ q208) :); have q210 := (Cash.Proof.hadd _ _ _ _ _ q192 q209
         (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ q191 _ _ _ _ (@Cash.Proof.ajs ℝ _ q191 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
         have q217 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q150 q210 (Cash.Proof.both _ _ _ _ _ _ _ q211 q215 q216) :); have q234 := (fun (q232 : Cash.L.D q135 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q125 q95 q128
         (Cash.Proof.left1 _ _ _ _ _ q130 q132) 7 _ 1 _ (@Cash.L.negD ℝ _ _ _ 7 q138 (@Cash.L.topD ℝ _ _)) q101 q124 q232 rfl :); have q235 := (@Cash.L.unpackD ℝ q10 q135 Cash.Proof.Kind.gt (Cash.L.refute _ _ q234) :);
         have q236 := (Cash.Proof.hadd _ _ _ _ _ q231 q235 (@Cash.Proof.left1 ℝ _ _ _ q135 _ _ (@Cash.Proof.right0 ℝ _ _ q134 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q134)) (@Cash.Proof.aj ℝ _ _ _)) :);
         have q240 := (@Cash.L.weaken ℝ _ q52 1 3 rfl (Cash.L.refute _ _ q171) :); have q241 := (fun (q237 : Cash.L.D q238 3) => Cash.L.orClash _ _ _ _ q239 q240 q237 :); have q242 := (@Cash.L.unpackD ℝ q10 q238 Cash.Proof.Kind.eq
         (Cash.L.refute _ _ q241) :); have q249 := (Cash.Proof.heqMul _ _ _ q242 (Cash.Proof.mulL _ _ _ _ _ _ q244 q247 q248) :); have q250 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q236 q249 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
         (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.both ℝ _ _ q134 _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q134 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
         have q264 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q250 q263 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _
         (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q273 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q217 q264 q272 :);
         have q274 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q273 (@Cash.Proof.both ℝ _ q37 q38 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q12 _ _ (@Eq.refl Bool true)) q251 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) :);
         (Cash.Proof.hfalse q274 :)
       exact Classical.byContradiction q275)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     have q2 := @NumberField.to_charZero _ _ qi2
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     have q6 := fun (q1 : ¬(w - rdLog K / 2 - Nat.cast k.base.m * Band.ell k.base.b / Nat.cast (finrank ℚ K)) / Nat.cast k.base.L - (w - rdLog K / 2 - Nat.cast k.base.m * Band.ell (wing k u).b / Nat.cast
       (finrank ℚ K)) / Nat.cast k.base.L ≤ 4 * k.r) => have q4 : ((4 * k.r) : ℝ) < ((w - rdLog K / 2 - Nat.cast k.base.m * Band.ell k.base.b / Nat.cast (finrank ℚ K)) / Nat.cast k.base.L - (w - rdLog K / 2 - Nat.cast k.base.m * Band.ell
                                                          (wing k u).b / Nat.cast (finrank ℚ K)) / Nat.cast k.base.L) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination b + q4 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q6)

end Kite
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
