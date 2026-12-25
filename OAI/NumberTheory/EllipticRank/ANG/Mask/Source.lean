-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.ANG.Mask.Pallet
public import OAI.NumberTheory.EllipticRank.ANG.Mask.Broad
public import OAI.NumberTheory.EllipticRank.Apex.Huge.API
public import OAI.NumberTheory.EllipticRank.Gate.House

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex

namespace Mask

variable {t : Theater} {A : t.Item}

abbrev Source (A : t.Item) (r : Shard) := Pallet A (Huge.source t.toDial) r 0 0

structure CheapSource {r} (P : Source A r) : Prop where
  cost : P.desk.ht ≤ A.h * t.n * (t.base * Nat.card r.label)
  rate : (A.e - t.s^10) * (t.base * Nat.card r.label) ≤ P.desk.e

lemma axes (t : Theater) : (Fintype.card (Axis t.d) : ℝ) ≤ t.s⁻¹ := by
  rw [Housing.axis_card]
  push_cast
  have k : (t.d : ℝ) ≤ t.s⁻¹ / 2 := by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 : ℝ := Nat.cast t.d
                                        let q3 := t.s
                                        let q4 := q3⁻¹
                                        have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        let q7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                        let q8 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                        let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                        let q10 := Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps
                                        let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                        let q12 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                        let q13 := Cash.Proof.leaf ⟨1, 0, 1⟩ q12
                                        let q14 := Cash.Proof.pre (Cash.L.Lg q13) 1 Cash.Proof.eps
                                        let q15 := Cash.Proof.node q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
                                        have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q12) rfl
                                        let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                        have q19 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 q3))
                                        have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q3 q3 _ q18 (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ q4)) q21 (@Cash.Proof.azr ℝ q7 q18)
                                        let q27 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                        have q28 := @Cash.Proof.cLeaf ℝ q7 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) q28
                                        have q30 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q27)
                                        have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q29 q30
                                        have q33 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7)
                                          (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (And.right (Dial.geo t.toDial)))
                                        have q35 := fun (q26 : q3 ≤ 0) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 q26 :); have q34 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q32) (Cash.L.negD _ _ 1 q28
                                          (Cash.L.packD _ _ q33)) :); (Cash.L.botD _ q34 :)
                                        have q36 := fun (q17 : Cash.L.D q18 6) => have q25 := (fun (q20 : 0 < q3⁻¹) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q22 q20 :); have q24 := (Cash.L.intersect _ 1 _
                                          (Cash.L.packD _ _ q23) q17 :); (Cash.L.botD _ q24 :) :); (Or.elim (And.left q19) q25 q35 :)
                                        have q37 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q16 (Cash.L.refute _ _ q36)
                                        have q38 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                        have q39 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q7 2) q38
                                        have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q39 q16
                                        have q41 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                        have q42 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 q4 2) q40) q41
                                        have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q42 (@Cash.Proof.aj ℝ _ q9 _)
                                        have q48 := @Cash.Proof.hpos ℝ q7 (⟨100000000, 0, 69314718⟩) rfl
                                        have q49 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                        have q50 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q51 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                        have q52 := Cash.L.log2Upper _ _ q49 (Cash.Proof.left1 _ _ _ _ _ q50 q51)
                                        have q53 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                        have q54 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                        have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q54 rfl
                                        have q56 := Cash.Proof.mulL _ _ _ _ _ _ q53 q55 (@Cash.Proof.aj ℝ _ _ _)
                                        have q57 := Cash.L.posScaleD _ _ _ 1 q48 q56 (Cash.L.packD _ _ q52)
                                        have q58 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q57
                                        have q59 := @Cash.Proof.hpos ℝ q7 (⟨3420001643704344299485929, 0, 35713999999⟩) rfl
                                        have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3420001643704344299485929, 0, 35713999999⟩) (⟨3420001643704344299485929, 0, 35713999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                        have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨3420001643704344299485929, 0, 35713999999⟩) (⟨0, 2467009672003679550, 17856⟩) q54 rfl
                                        have q62 := Cash.Proof.mulL _ _ _ _ _ _ q60 q61 (@Cash.Proof.aj ℝ _ _ _)
                                        let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 25000 Cash.Proof.eps)
                                        let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 50000 Cash.Proof.eps)
                                        have q65 := Cash.Proof.preB q2 _ _ _ 25000 25000 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                        have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
                                        let q67 := Cash.Proof.pre (Cash.L.Lg q63) 1 Cash.Proof.eps
                                        have q68 := @Cash.Proof.aLeaf ℝ q7 q67 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q69 := @Cash.Proof.cLeaf ℝ q7 q67 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let q70 := Cash.Proof.pre (Cash.L.Lg q64) 1 Cash.Proof.eps
                                        let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ q70
                                        have q72 := Cash.Proof.left1 _ _ _ _ _ q69 (@Cash.Proof.azr ℝ q7 q71)
                                        have q73 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q63) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q64) q66 q68 q72
                                        have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q70) (@Eq.refl Bool true)
                                        have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q7 q67) (@Eq.refl Bool true)
                                        let q76 := Cash.Proof.leaf ⟨2, 0, 0⟩ q70
                                        let q77 := Cash.Proof.leaf ⟨0, 4, 0⟩ q67
                                        have q78 := Cash.Proof.mulL _ _ _ _ _ _ q74 q75 (@Cash.Proof.aj ℝ q7 q76 q77)
                                        have q79 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q73)) q78
                                        let q81 := Cash.Proof.node (Cash.Proof.node q11 (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                          (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q82 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                        have q83 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                        have q84 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                        have q85 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                        have q86 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                        have q87 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q88 := Cash.L.assemble _ _ _ _ _ _ q49 q49 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q86 q87
                                        have q89 := Cash.L.assemble _ _ _ _ _ _ q88 q49 (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q84 q85
                                        have q90 := Cash.L.assemble _ _ _ _ _ _ q89 q89 (@Cash.Proof.hpos ℝ q7 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨8, 0, 0⟩) rfl) q82 q83
                                        have q91 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                        have q92 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                        have q93 := Cash.L.assemble _ _ _ _ _ _ q90 q91 (@Cash.Proof.hpos ℝ q7 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨15625, 0, 0⟩) rfl) q92 (@Cash.Proof.aj ℝ _ _ _)
                                        have q94 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                        have q95 := Cash.Proof.left0 _ _ _ _ _ q94 (@Cash.Proof.azl ℝ q7 q9)
                                        have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                        have q97 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl)
                                        have q98 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7 (⟨1000000, 0, 0⟩) rfl) q96 q97
                                        have q99 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                        have q100 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q7 1000000) q99
                                        have q101 := @Cash.Proof.ajs ℝ q7 q9 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
                                        have q102 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q100 q101
                                        have q103 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q102 (And.left (Dial.geo t.toDial))
                                        have q104 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q105 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q9 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                          ⟨0, 1, 0⟩ q8) Cash.Proof.z Cash.Proof.z Cash.Proof.z q94 q104 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q106 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                        have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ q7 q8) (@Eq.refl Bool true)
                                        have q108 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q8)
                                        have q109 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q106 q107 q108) (Cash.L.negD _ _ 5 q105 (Cash.L.packD _ _ q103))
                                        have q110 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q111 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                        have q112 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                          ⟨1, 0, 999999⟩ q8) Cash.Proof.z Cash.Proof.z Cash.Proof.z q110 q111 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                        have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
                                        have q115 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q9
                                        have q116 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ q8) (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                          ⟨0, 1000000, 0⟩ Cash.Proof.eps) q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q9) q113 q114 q115
                                        have q117 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q7 (⟨1000000, 0, 0⟩) rfl) q116 (Cash.L.negD _ _ _ q112 q109)
                                        have q118 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                        have q119 := Cash.Proof.left1 _ _ _ _ _ q118 (@Cash.Proof.azr ℝ q7 q11)
                                        have q120 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q121 := Cash.Proof.both _ _ _ _ _ _ _ q119 q120 (@Cash.Proof.azr ℝ q7 q11)
                                        have q123 := fun (q80 : Cash.L.D q81 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q9) q93 q95 q121 _ _ _ _ (@Cash.L.topD ℝ q7 q9) q98 q117 q80
                                          (@Eq.refl Bool true)
                                        have q124 := @Cash.L.unpackD ℝ q7 q81 Cash.Proof.Kind.ge (Cash.L.refute _ _ q123)
                                        have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99999, 0, 0⟩) (⟨99999, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q10) (@Eq.refl Bool true)
                                        have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨99999, 0, 0⟩) (⟨0, 599994, 0⟩) q54 rfl
                                        let q127 := Cash.Proof.leaf ⟨99999, 0, 0⟩ q10
                                        have q128 := @Cash.Proof.aj ℝ q7 q127 (Cash.Proof.leaf ⟨0, 599994, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q129 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                        have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99999, 0, 0⟩) (⟨0, 99999, 0⟩) q129 (@Eq.refl Bool true)
                                        have q131 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q127 (Cash.Proof.leaf ⟨0, 599994, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf
                                          ⟨0, 99999, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q132 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q125 q126 q128) q130 q131
                                        have q133 := Cash.Proof.hmul _ _ _ _ _ q124 (@Cash.Proof.hpos ℝ q7 (⟨99999, 0, 0⟩) rfl) q132
                                        have q134 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q79 q133 (@Cash.Proof.both ℝ _ q76 q77 _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q127 _ q76 _ _ (@Cash.Proof.aj ℝ _ q76 q127) (@Cash.Proof.aj ℝ _ _ _))
                                          (@Cash.Proof.aj ℝ _ q77 _) (@Cash.Proof.aj ℝ _ _ _))
                                        let q135 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 390 Cash.Proof.eps)
                                        let q136 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 780 Cash.Proof.eps)
                                        have q137 := Cash.Proof.preB q2 _ _ _ 390 390 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                        have q138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q137 rfl
                                        let q139 := Cash.Proof.pre (Cash.L.Lg q135) 1 Cash.Proof.eps
                                        have q140 := @Cash.Proof.aLeaf ℝ q7 q139 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q141 := @Cash.Proof.cLeaf ℝ q7 q139 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let q142 := Cash.Proof.pre (Cash.L.Lg q136) 1 Cash.Proof.eps
                                        let q143 := Cash.Proof.leaf ⟨1, 0, 0⟩ q142
                                        have q144 := Cash.Proof.left1 _ _ _ _ _ q141 (@Cash.Proof.azr ℝ q7 q143)
                                        have q145 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q135) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q136) q138 q140 q144
                                        have q146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q142) (@Eq.refl Bool true)
                                        have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q7 q139) (@Eq.refl Bool true)
                                        let q148 := Cash.Proof.leaf ⟨128, 0, 0⟩ q142
                                        let q149 := Cash.Proof.leaf ⟨0, 256, 0⟩ q139
                                        have q150 := Cash.Proof.mulL _ _ _ _ _ _ q146 q147 (@Cash.Proof.aj ℝ q7 q148 q149)
                                        have q151 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q145)) q150
                                        have q152 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q134 q151 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ q148 q149 _ _ _ (@Cash.Proof.aj ℝ _ _ q148) (@Cash.Proof.ajs ℝ _ _ q149)
                                          (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                        let q153 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 24 Cash.Proof.eps)
                                        let q154 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 48 Cash.Proof.eps)
                                        have q155 := Cash.Proof.preB q2 _ _ _ 24 24 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                        have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q155 rfl
                                        let q157 := Cash.Proof.pre (Cash.L.Lg q153) 1 Cash.Proof.eps
                                        have q158 := @Cash.Proof.aLeaf ℝ q7 q157 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q159 := @Cash.Proof.cLeaf ℝ q7 q157 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let q160 := Cash.Proof.pre (Cash.L.Lg q154) 1 Cash.Proof.eps
                                        let q161 := Cash.Proof.leaf ⟨1, 0, 0⟩ q160
                                        have q162 := Cash.Proof.left1 _ _ _ _ _ q159 (@Cash.Proof.azr ℝ q7 q161)
                                        have q163 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q153) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q154) q156 q158 q162
                                        have q164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2048, 0, 0⟩) (⟨2048, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q160) (@Eq.refl Bool true)
                                        have q165 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2048, 0, 0⟩) (⟨0, 4096, 0⟩) (@Cash.Proof.epsR ℝ q7 q157) (@Eq.refl Bool true)
                                        let q166 := Cash.Proof.leaf ⟨2048, 0, 0⟩ q160
                                        have q167 := @Cash.Proof.aj ℝ q7 q166 (Cash.Proof.leaf ⟨0, 4096, 0⟩ q157)
                                        have q168 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q163)) (Cash.Proof.mulL _ _ _ _ _ _ q164 q165 q167)
                                        let q169 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 12 Cash.Proof.eps)
                                        have q170 := Cash.Proof.preB q2 _ _ _ 12 12 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                        have q171 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q170 rfl
                                        let q172 := Cash.Proof.pre (Cash.L.Lg q169) 1 Cash.Proof.eps
                                        have q173 := @Cash.Proof.aLeaf ℝ q7 q172 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q174 := @Cash.Proof.cLeaf ℝ q7 q172 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q175 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q157)
                                        have q176 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q169) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q153) q171 q173 (Cash.Proof.left1 _ _ _ _ _ q174 q175)
                                        have q177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q157) rfl
                                        have q178 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4096, 0, 0⟩) (⟨0, 8192, 0⟩) (@Cash.Proof.epsR ℝ q7 q172) (@Eq.refl Bool true)
                                        let q179 := Cash.Proof.leaf ⟨0, 8192, 0⟩ q172
                                        have q180 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨4096, 0, 0⟩ q157) q179
                                        have q181 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q176)) (Cash.Proof.mulL _ _ _ _ _ _ q177 q178 q180)
                                        have q182 := Cash.Proof.hadd _ _ _ _ _ q168 q181 (@Cash.Proof.right0 ℝ _ _ q179 _ q166 _ (@Cash.Proof.left1 ℝ _ q166 _ _ _ q166 (@Cash.Proof.cLeaf ℝ _ q157 _ _ (@Eq.refl Bool true))
                                          (@Cash.Proof.azr ℝ _ q166)) (@Cash.Proof.aj ℝ _ q166 q179))
                                        let q183 := Cash.Proof.node (Cash.Proof.node q76 q127) q148
                                        have q184 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨0, 599994, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q179
                                        let q185 := Cash.Proof.node q179 (Cash.Proof.leaf ⟨0, 599994, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q186 := Cash.Proof.left1 _ _ _ _ _ q184 (@Cash.Proof.aj ℝ q7 q149 q185)
                                        let q187 := Cash.Proof.node q183 q166
                                        let q188 := Cash.Proof.node q149 q185
                                        have q189 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q183 q166) q186 (@Cash.Proof.aj ℝ q7 q187 q188)
                                        let q190 := Cash.Proof.node q77 (Cash.Proof.leaf ⟨0, 99999, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q191 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q187 q188) q190
                                        have q192 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q152 q182 (Cash.Proof.left0 _ _ _ _ _ q189 q191)
                                        have q193 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨3420001643704344299485929, 0, 35713999999⟩ Cash.Proof.eps) q187
                                        have q194 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2467009672003679550, 17856⟩) (⟨0, 599994, 0⟩)
                                          (⟨0, 2467009682717772408, 17856⟩) rfl
                                        have q195 := @Cash.Proof.aj ℝ q7 q179 (Cash.Proof.leaf ⟨0, 2467009682717772408, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        let q196 := Cash.Proof.node q179 (Cash.Proof.leaf ⟨0, 2467009682717772408, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q197 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q194 q195) (@Cash.Proof.aj ℝ q7 q149 q196)
                                        let q198 := Cash.Proof.node (Cash.Proof.leaf ⟨3420001643704344299485929, 0, 35713999999⟩ Cash.Proof.eps) q187
                                        let q199 := Cash.Proof.node q149 q196
                                        have q200 := Cash.Proof.both _ _ _ _ _ _ _ q193 q197 (@Cash.Proof.aj ℝ q7 q198 q199)
                                        have q201 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q198 q199) q190
                                        have q202 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q58 q59 q62) q192 (Cash.Proof.right0 _ _ _ _ _ q200 q201)
                                        let q203 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1562 Cash.Proof.eps)
                                        let q204 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 3124 Cash.Proof.eps)
                                        have q205 := Cash.Proof.preB q2 _ _ _ 1562 1562 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                        have q206 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q205 rfl
                                        let q207 := Cash.Proof.pre (Cash.L.Lg q203) 1 Cash.Proof.eps
                                        have q208 := @Cash.Proof.aLeaf ℝ q7 q207 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q209 := @Cash.Proof.cLeaf ℝ q7 q207 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let q210 := Cash.Proof.pre (Cash.L.Lg q204) 1 Cash.Proof.eps
                                        let q211 := Cash.Proof.leaf ⟨1, 0, 0⟩ q210
                                        have q212 := Cash.Proof.left1 _ _ _ _ _ q209 (@Cash.Proof.azr ℝ q7 q211)
                                        have q213 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q203) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q204) q206 q208 q212
                                        have q214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q210) (@Eq.refl Bool true)
                                        have q215 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q7 q207) (@Eq.refl Bool true)
                                        let q216 := Cash.Proof.leaf ⟨32, 0, 0⟩ q210
                                        let q217 := Cash.Proof.leaf ⟨0, 64, 0⟩ q207
                                        have q218 := Cash.Proof.mulL _ _ _ _ _ _ q214 q215 (@Cash.Proof.aj ℝ q7 q216 q217)
                                        have q219 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q213)) q218
                                        let q221 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 781 Cash.Proof.eps)
                                        let q222 := Cash.Proof.pre (Cash.L.Lg q221) 1 Cash.Proof.eps
                                        let q223 := Cash.Proof.node (Cash.Proof.node q11 q143) (Cash.Proof.leaf ⟨0, 1, 0⟩ q222)
                                        have q224 := Cash.Proof.preB q2 _ _ _ 780 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                        have q225 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q224 rfl
                                        have q226 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q227 := @Cash.Proof.cLeaf ℝ q7 q142 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let q228 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                        have q229 := @Cash.Proof.both ℝ _ q228 (Cash.Proof.leaf ⟨0, 1, 0⟩ q142) q11 q143 Cash.Proof.z Cash.Proof.z Cash.Proof.z q226 q227 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        let q230 := Cash.Proof.leaf ⟨1, 0, 0⟩ q222
                                        have q231 := Cash.Proof.left0 _ _ _ _ _ q229 (@Cash.Proof.azl ℝ q7 q230)
                                        have q232 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q136) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q221) q225
                                          (@Cash.Proof.ajs ℝ q7 q143 q11) q231
                                        let q237 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 195 Cash.Proof.eps)
                                        let q239 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 194 Cash.Proof.eps)
                                        let q241 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 97 Cash.Proof.eps)
                                        let q243 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 96 Cash.Proof.eps)
                                        let q248 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 6 Cash.Proof.eps)
                                        let q250 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 3 Cash.Proof.eps)
                                        let q252 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 2 Cash.Proof.eps)
                                        have q255 := fun (q253 : Cash.L.D q9 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q9) q93 q95 q121 _ _ _ _ q253 q98 q117 (@Cash.L.topD ℝ q7 q81) rfl
                                        have q256 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                        have q257 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q256 rfl
                                        have q259 := fun (q251 : Cash.L.D q252 6) => Cash.L.Product.conflict _ _ _ q257 _ _ _ (Cash.L.refute _ _ q255) (Cash.L.refute _ _ q255) q251 (@Eq.refl Bool true)
                                        have q260 := Cash.Proof.preB q2 _ _ _ 2 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                        have q261 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q260 rfl
                                        have q263 := fun (q249 : Cash.L.D q250 6) => Cash.L.Product.conflict _ _ _ q261 _ _ _ (Cash.L.refute _ _ q259) (Cash.L.refute _ _ q255) q249 (@Eq.refl Bool true)
                                        have q264 := Cash.Proof.preB q2 _ _ _ 3 3 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                        have q265 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q264 rfl
                                        have q267 := fun (q247 : Cash.L.D q248 6) => Cash.L.Product.conflict _ _ _ q265 _ _ _ (Cash.L.refute _ _ q263) (Cash.L.refute _ _ q263) q247 (@Eq.refl Bool true)
                                        have q268 := Cash.Proof.preB q2 _ _ _ 6 6 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                        have q269 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q268 rfl
                                        have q271 := fun (q246 : Cash.L.D q169 6) => Cash.L.Product.conflict _ _ _ q269 _ _ _ (Cash.L.refute _ _ q267) (Cash.L.refute _ _ q267) q246 (@Eq.refl Bool true)
                                        have q273 := fun (q245 : Cash.L.D q153 6) => Cash.L.Product.conflict _ _ _ q171 _ _ _ (Cash.L.refute _ _ q271) (Cash.L.refute _ _ q271) q245 rfl
                                        have q275 := fun (q244 : Cash.L.D q154 6) => Cash.L.Product.conflict _ _ _ q156 _ _ _ (Cash.L.refute _ _ q273) (Cash.L.refute _ _ q273) q244 rfl
                                        have q276 := Cash.Proof.preB q2 _ _ _ 48 48 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                        have q277 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q276 rfl
                                        have q279 := fun (q242 : Cash.L.D q243 6) => Cash.L.Product.conflict _ _ _ q277 _ _ _ (Cash.L.refute _ _ q275) (Cash.L.refute _ _ q275) q242 (@Eq.refl Bool true)
                                        have q280 := Cash.Proof.preB q2 _ _ _ 96 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                        have q281 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q280 rfl
                                        have q283 := fun (q240 : Cash.L.D q241 6) => Cash.L.Product.conflict _ _ _ q281 _ _ _ (Cash.L.refute _ _ q279) (Cash.L.refute _ _ q255) q240 (@Eq.refl Bool true)
                                        have q284 := Cash.Proof.preB q2 _ _ _ 97 97 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                        have q285 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q284 rfl
                                        have q287 := fun (q238 : Cash.L.D q239 6) => Cash.L.Product.conflict _ _ _ q285 _ _ _ (Cash.L.refute _ _ q283) (Cash.L.refute _ _ q283) q238 (@Eq.refl Bool true)
                                        have q288 := Cash.Proof.preB q2 _ _ _ 194 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                        have q289 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q288 rfl
                                        have q291 := fun (q236 : Cash.L.D q237 6) => Cash.L.Product.conflict _ _ _ q289 _ _ _ (Cash.L.refute _ _ q287) (Cash.L.refute _ _ q255) q236 (@Eq.refl Bool true)
                                        have q292 := Cash.Proof.preB q2 _ _ _ 195 195 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                        have q293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q292 rfl
                                        have q295 := fun (q235 : Cash.L.D q135 6) => Cash.L.Product.conflict _ _ _ q293 _ _ _ (Cash.L.refute _ _ q291) (Cash.L.refute _ _ q291) q235 (@Eq.refl Bool true)
                                        have q297 := fun (q234 : Cash.L.D q136 6) => Cash.L.Product.conflict _ _ _ q138 _ _ _ (Cash.L.refute _ _ q295) (Cash.L.refute _ _ q295) q234 rfl
                                        have q299 := fun (q233 : Cash.L.D q221 6) => Cash.L.Product.conflict _ _ _ q225 _ _ _ (Cash.L.refute _ _ q297) (Cash.L.refute _ _ q255) q233 rfl
                                        have q300 := @Cash.L.weaken ℝ _ q221 1 3 rfl (Cash.L.refute _ _ q299)
                                        have q301 := @Cash.Proof.cLeaf ℝ q7 q222 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q302 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q303 := @Cash.Proof.cLeaf ℝ q7 q142 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q304 := @Cash.Proof.both ℝ _ q11 q143 q228 (Cash.Proof.leaf ⟨0, 1, 0⟩ q142) Cash.Proof.z Cash.Proof.z Cash.Proof.z q302 q303 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q305 := Cash.Proof.both _ _ _ _ _ _ _ q304 q301 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q307 := fun (q220 : Cash.L.D q223 3) => Cash.L.orClash _ _ _ _ q232 q300 (Cash.L.negD _ _ _ q305 q220)
                                        have q308 := @Cash.L.unpackD ℝ q7 q223 Cash.Proof.Kind.eq (Cash.L.refute _ _ q307)
                                        have q309 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q222) rfl
                                        have q310 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ q7 q10) rfl
                                        have q311 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ q7 q142) rfl
                                        let q312 := Cash.Proof.leaf ⟨0, 128, 0⟩ q10
                                        let q313 := Cash.Proof.leaf ⟨0, 128, 0⟩ q142
                                        have q314 := Cash.Proof.mulL _ _ _ _ _ _ q310 q311 (@Cash.Proof.aj ℝ q7 q312 q313)
                                        let q315 := Cash.Proof.leaf ⟨128, 0, 0⟩ q222
                                        have q316 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q312 q313) q315
                                        have q317 := Cash.Proof.heqMul _ _ _ q308 (Cash.Proof.mulL _ _ _ _ _ _ q314 q309 q316)
                                        let q319 := Cash.Proof.pre (Cash.L.Lg q237) 1 Cash.Proof.eps
                                        let q320 := Cash.Proof.pre (Cash.L.Lg q239) 1 Cash.Proof.eps
                                        let q321 := Cash.Proof.leaf ⟨1, 0, 0⟩ q320
                                        let q322 := Cash.Proof.node (Cash.Proof.node q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q319)) q321
                                        have q323 := @Cash.Proof.cLeaf ℝ q7 q320 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let q324 := Cash.Proof.leaf ⟨1, 0, 0⟩ q319
                                        have q325 := Cash.Proof.left0 _ _ _ _ _ q226 (@Cash.Proof.azl ℝ q7 q324)
                                        have q326 := Cash.Proof.both _ _ _ _ _ _ _ q325 q323 (@Cash.Proof.azr ℝ q7 q324)
                                        have q327 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q239) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q237) q289
                                          (@Cash.Proof.ajs ℝ q7 q321 q11) q326
                                        have q328 := @Cash.L.weaken ℝ _ q237 1 3 rfl (Cash.L.refute _ _ q291)
                                        have q329 := @Cash.Proof.cLeaf ℝ q7 q320 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q330 := @Cash.Proof.cLeaf ℝ q7 q319 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q331 := Cash.Proof.both _ _ _ _ _ _ _ q302 q330 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q332 := Cash.Proof.both _ _ _ _ _ _ _ q331 q329 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q334 := fun (q318 : Cash.L.D q322 3) => Cash.L.orClash _ _ _ _ q327 q328 (Cash.L.negD _ _ _ q332 q318)
                                        have q335 := @Cash.L.unpackD ℝ q7 q322 Cash.Proof.Kind.eq (Cash.L.refute _ _ q334)
                                        have q336 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q7 q320) rfl
                                        have q337 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q7 q10) rfl
                                        have q338 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q319) rfl
                                        let q339 := Cash.Proof.leaf ⟨0, 512, 0⟩ q10
                                        let q340 := Cash.Proof.leaf ⟨512, 0, 0⟩ q319
                                        have q341 := Cash.Proof.mulL _ _ _ _ _ _ q337 q338 (@Cash.Proof.aj ℝ q7 q339 q340)
                                        let q342 := Cash.Proof.leaf ⟨0, 512, 0⟩ q320
                                        have q343 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q339 q340) q342
                                        have q344 := Cash.Proof.heqMul _ _ _ q335 (Cash.Proof.mulL _ _ _ _ _ _ q341 q336 q343)
                                        have q345 := @Cash.Proof.aLeaf ℝ q7 q10 (⟨0, 128, 0⟩) (⟨0, 512, 0⟩) (⟨0, 640, 0⟩) rfl
                                        let q346 := Cash.Proof.leaf ⟨0, 640, 0⟩ q10
                                        have q347 := Cash.Proof.left0 _ _ _ _ _ q345 (@Cash.Proof.aj ℝ q7 q346 q313)
                                        let q348 := Cash.Proof.node q346 q313
                                        let q349 := Cash.Proof.node q315 q340
                                        have q350 := Cash.Proof.both _ _ _ _ _ _ _ q347 (@Cash.Proof.aj ℝ q7 q315 q340) (@Cash.Proof.aj ℝ q7 q348 q349)
                                        have q351 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q348 q349) q342
                                        have q352 := Cash.Proof.hadd _ _ _ _ _ q317 q344 (Cash.Proof.right0 _ _ _ _ _ q350 q351)
                                        have q353 := @Cash.Proof.aLeaf ℝ q7 q160 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q354 := @Cash.Proof.cLeaf ℝ q7 q160 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let q355 := Cash.Proof.pre (Cash.L.Lg q243) 1 Cash.Proof.eps
                                        let q356 := Cash.Proof.leaf ⟨1, 0, 0⟩ q355
                                        have q357 := Cash.Proof.left0 _ _ _ _ _ q354 (@Cash.Proof.azl ℝ q7 q356)
                                        have q358 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q154) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q243) q277 q353 q357
                                        have q359 := @Cash.Proof.cLeaf ℝ q7 q355 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q360 := Cash.Proof.both _ _ _ _ _ _ _ q354 q359 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q361 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q160) rfl
                                        have q362 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q355) rfl
                                        let q363 := Cash.Proof.leaf ⟨0, 1, 1⟩ q355
                                        have q364 := Cash.Proof.mulL _ _ _ _ _ _ q361 q362 (@Cash.Proof.aj ℝ q7 q161 q363)
                                        have q365 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q364 (Cash.L.negD _ _ 4 q360 (Cash.L.packD _ _ q358))
                                        have q366 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q161 q363) Cash.Proof.Kind.eq q365
                                        have q367 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ q7 q160) rfl
                                        have q368 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2048, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q355) rfl
                                        let q369 := Cash.Proof.leaf ⟨0, 2048, 0⟩ q160
                                        let q370 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q355
                                        have q371 := Cash.Proof.mulL _ _ _ _ _ _ q367 q368 (@Cash.Proof.aj ℝ q7 q369 q370)
                                        have q372 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q352 (Cash.Proof.heqMul _ _ _ q366 q371) (@Cash.Proof.left0 ℝ _ _ q342 _ _ _ (@Cash.Proof.both ℝ _ q348 q349 q369 q370 _ _ _
                                          (@Cash.Proof.aj ℝ _ q348 q369) (@Cash.Proof.aj ℝ _ q349 q370) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q342))
                                        have q373 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q219 q372 (@Cash.Proof.both ℝ _ q216 q217 _ q342 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q216 _ _ (@Cash.Proof.aj ℝ _ q216 _)
                                          (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ q217 q342) (@Cash.Proof.aj ℝ _ _ _))
                                        let q374 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 3125 Cash.Proof.eps)
                                        let q375 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 6250 Cash.Proof.eps)
                                        have q376 := Cash.Proof.preB q2 _ _ _ 3125 3125 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                        have q377 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q376 rfl
                                        let q378 := Cash.Proof.pre (Cash.L.Lg q374) 1 Cash.Proof.eps
                                        have q379 := @Cash.Proof.aLeaf ℝ q7 q378 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q380 := @Cash.Proof.cLeaf ℝ q7 q378 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let q381 := Cash.Proof.pre (Cash.L.Lg q375) 1 Cash.Proof.eps
                                        let q382 := Cash.Proof.leaf ⟨1, 0, 0⟩ q381
                                        have q383 := Cash.Proof.left1 _ _ _ _ _ q380 (@Cash.Proof.azr ℝ q7 q382)
                                        have q384 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q374) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q375) q377 q379 q383
                                        have q385 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q381) (@Eq.refl Bool true)
                                        have q386 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q7 q378) (@Eq.refl Bool true)
                                        let q387 := Cash.Proof.leaf ⟨16, 0, 0⟩ q381
                                        let q388 := Cash.Proof.leaf ⟨0, 32, 0⟩ q378
                                        have q389 := Cash.Proof.mulL _ _ _ _ _ _ q385 q386 (@Cash.Proof.aj ℝ q7 q387 q388)
                                        have q390 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q384)) q389
                                        have q391 := @Cash.Proof.aLeaf ℝ q7 q319 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q392 := @Cash.Proof.cLeaf ℝ q7 q319 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q393 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q139)
                                        have q394 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q237) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q135) q293 q391 (Cash.Proof.left0 _ _ _ _ _ q392 q393)
                                        have q395 := @Cash.Proof.cLeaf ℝ q7 q139 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q396 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q319) (Cash.Proof.leaf ⟨1, 0, 0⟩ q139) (Cash.Proof.leaf ⟨2, 0, 0⟩ q319) (Cash.Proof.leaf
                                          ⟨0, 1, 0⟩ q139) Cash.Proof.z Cash.Proof.z Cash.Proof.z q392 q395 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q397 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q319) rfl
                                        have q398 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q139) rfl
                                        let q399 := Cash.Proof.leaf ⟨0, 1, 1⟩ q139
                                        have q400 := Cash.Proof.mulL _ _ _ _ _ _ q397 q398 (@Cash.Proof.aj ℝ q7 q324 q399)
                                        have q401 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q400 (Cash.L.negD _ _ 4 q396 (Cash.L.packD _ _ q394))
                                        have q402 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q324 q399) Cash.Proof.Kind.eq q401
                                        have q403 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q7 q319) rfl
                                        have q404 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q139) rfl
                                        let q405 := Cash.Proof.leaf ⟨0, 512, 0⟩ q319
                                        let q406 := Cash.Proof.leaf ⟨256, 0, 0⟩ q139
                                        have q407 := Cash.Proof.mulL _ _ _ _ _ _ q403 q404 (@Cash.Proof.aj ℝ q7 q405 q406)
                                        have q408 := @Cash.Proof.aLeaf ℝ q7 q10 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q409 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let q410 := Cash.Proof.pre (Cash.L.Lg q252) 1 Cash.Proof.eps
                                        let q411 := Cash.Proof.leaf ⟨1, 0, 0⟩ q410
                                        have q412 := Cash.Proof.left0 _ _ _ _ _ q409 (@Cash.Proof.azl ℝ q7 q411)
                                        have q413 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q252) q257 q408 q412
                                        have q414 := @Cash.Proof.cLeaf ℝ q7 q410 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q415 := Cash.Proof.both _ _ _ _ _ _ _ q409 q414 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q416 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q10) rfl
                                        have q417 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q410) rfl
                                        let q418 := Cash.Proof.leaf ⟨0, 1, 1⟩ q410
                                        have q419 := Cash.Proof.mulL _ _ _ _ _ _ q416 q417 (@Cash.Proof.aj ℝ q7 q11 q418)
                                        have q420 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q419 (Cash.L.negD _ _ 4 q415 (Cash.L.packD _ _ q413))
                                        have q421 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q11 q418) Cash.Proof.Kind.eq q420
                                        have q422 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 65536, 0⟩) (⟨0, 65536, 0⟩) (@Cash.Proof.epsR ℝ q7 q10) rfl
                                        have q423 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 65536, 0⟩) (⟨32768, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q410) rfl
                                        let q424 := Cash.Proof.leaf ⟨0, 65536, 0⟩ q10
                                        let q425 := Cash.Proof.leaf ⟨32768, 0, 0⟩ q410
                                        have q426 := Cash.Proof.mulL _ _ _ _ _ _ q422 q423 (@Cash.Proof.aj ℝ q7 q424 q425)
                                        have q427 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q402 q407) (Cash.Proof.heqMul _ _ _ q421 q426) (@Cash.Proof.right1 ℝ _ q424 q425 _ _ _ (@Cash.Proof.left1 ℝ _ q405 q406 q425 _ _
                                          (@Cash.Proof.aj ℝ _ q406 q425) (@Cash.Proof.aj ℝ _ q405 _)) (@Cash.Proof.aj ℝ _ q424 _))
                                        let q428 := Cash.Proof.node q406 q425
                                        let q429 := Cash.Proof.node q387 q428
                                        have q430 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q387 q428) (@Cash.Proof.aj ℝ q7 q405 q429)
                                        let q431 := Cash.Proof.node q405 q429
                                        have q432 := Cash.Proof.right1 _ _ _ _ _ q430 (@Cash.Proof.aj ℝ q7 q424 q431)
                                        have q433 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q424 q431) q388
                                        have q434 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q390 q427 (Cash.Proof.left0 _ _ _ _ _ q432 q433)
                                        let q435 := Cash.Proof.pre (Cash.L.Lg q248) 1 Cash.Proof.eps
                                        have q436 := @Cash.Proof.aLeaf ℝ q7 q435 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q437 := @Cash.Proof.cLeaf ℝ q7 q435 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q438 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q172)
                                        have q439 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q248) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q169) q269 q436 (Cash.Proof.left1 _ _ _ _ _ q437 q438)
                                        have q440 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8192, 0, 0⟩) (⟨8192, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q172) rfl
                                        have q441 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8192, 0, 0⟩) (⟨0, 16384, 0⟩) (@Cash.Proof.epsR ℝ q7 q435) (@Eq.refl Bool true)
                                        let q442 := Cash.Proof.leaf ⟨8192, 0, 0⟩ q172
                                        let q443 := Cash.Proof.leaf ⟨0, 16384, 0⟩ q435
                                        have q444 := Cash.Proof.mulL _ _ _ _ _ _ q440 q441 (@Cash.Proof.aj ℝ q7 q442 q443)
                                        have q445 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q439)) q444
                                        let q447 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                        let q448 := Cash.Proof.pre (Real.log q4) 1 Cash.Proof.eps
                                        let q449 := Cash.Proof.leaf ⟨0, 1, 0⟩ q448
                                        let q450 := Cash.Proof.node (Cash.Proof.node q447 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q449
                                        have q451 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) (@Cash.Proof.normAtom ℝ _ _)
                                        have q452 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                        have q453 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q49 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q452 q50
                                        let q454 := Cash.Proof.leaf ⟨1, 0, 0⟩ q448
                                        have q455 := @Cash.Proof.ajs ℝ q7 q454 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q456 := @Cash.Proof.cLeaf ℝ q7 q448 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q457 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q458 := @Cash.Proof.left1 ℝ _ q447 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                          (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q447 q457 (@Cash.Proof.azr ℝ q7 q447)
                                        have q459 := Cash.Proof.both _ _ _ _ _ _ _ q458 q456 (@Cash.Proof.azr ℝ q7 q447)
                                        have q460 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q451 q453 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q13) q16 q455 q459
                                        have q461 := @Cash.L.weaken ℝ _ q18 1 3 rfl (Cash.L.refute _ _ q36)
                                        have q462 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q16 q461
                                        have q463 := fun (q446 : Cash.L.D q450 3) => Cash.L.orClash _ _ _ _ q460 q462 q446
                                        have q464 := @Cash.L.unpackD ℝ q7 q450 Cash.Proof.Kind.eq (Cash.L.refute _ _ q463)
                                        have q465 := Cash.Proof.hadd _ _ _ _ _ q445 q464 (@Cash.Proof.both ℝ _ q442 q443 _ q449 _ _ _ (@Cash.Proof.right0 ℝ _ q447 _ q442 _ _ (@Cash.Proof.aj ℝ _ q442 q447) (@Cash.Proof.aj ℝ _ _ _))
                                          (@Cash.Proof.ajs ℝ _ q443 q449) (@Cash.Proof.aj ℝ _ _ _))
                                        have q466 := @Cash.Proof.hpos ℝ q7 (⟨50000000, 0, 34657358⟩) rfl
                                        have q467 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                        have q468 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q469 := Cash.L.log2Lower _ _ q49 (Cash.Proof.left0 _ _ _ _ _ q467 q468)
                                        have q470 := Cash.Proof.both _ _ _ _ _ _ _ q467 q457 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q471 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                        have q472 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q54 rfl
                                        have q473 := Cash.Proof.mulL _ _ _ _ _ _ q471 q472 (@Cash.Proof.aj ℝ _ _ _)
                                        have q474 := Cash.L.posScaleD _ _ _ 2 q466 q473 (Cash.L.negD _ _ 1 q470 (Cash.L.packD _ _ q469))
                                        have q475 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                        have q476 := Cash.Proof.both _ _ _ _ _ _ _ q110 q475 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q477 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q476 q474)
                                        have q478 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3420001643704344299485929, 0, 35713999999⟩) (⟨0, 3420001643704344299485929, 35713999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                        have q479 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨3420001643704344299485929, 0, 35713999999⟩) (⟨2467009707595105775, 0, 17856⟩) q54 rfl
                                        have q480 := Cash.Proof.mulL _ _ _ _ _ _ q478 q479 (@Cash.Proof.aj ℝ _ _ _)
                                        have q481 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨2467009707595105775, 0, 17856⟩)
                                          (⟨2467009707595123632, 0, 17856⟩) rfl
                                        let q482 := Cash.Proof.node q442 q447
                                        have q483 := @Cash.Proof.aj ℝ q7 q482 (Cash.Proof.leaf ⟨2467009707595123632, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        let q484 := Cash.Proof.node q482 (Cash.Proof.leaf ⟨2467009707595123632, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q485 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 3420001643704344299485929, 35713999999⟩ Cash.Proof.eps) q484
                                        have q486 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q481 q483) q485
                                        have q487 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3420001643704344299485929, 35713999999⟩ Cash.Proof.eps) q484) (Cash.Proof.node q449 q443)
                                        have q488 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q465 (Cash.Proof.hmul _ _ _ _ _ q477 q59 q480) (Cash.Proof.left0 _ _ _ _ _ q486 q487)
                                        have q489 := @Cash.Proof.ajs ℝ q7 q424 (Cash.Proof.leaf ⟨0, 3420001643704344299485929, 35713999999⟩ Cash.Proof.eps)
                                        let q490 := Cash.Proof.node q429 q484
                                        have q491 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q429 q484) (@Cash.Proof.aj ℝ q7 q405 q490)
                                        let q492 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 3420001643704344299485929, 35713999999⟩ Cash.Proof.eps) q424
                                        let q493 := Cash.Proof.node q405 q490
                                        have q494 := Cash.Proof.both _ _ _ _ _ _ _ q489 q491 (@Cash.Proof.aj ℝ q7 q492 q493)
                                        let q495 := Cash.Proof.node q388 q449
                                        have q496 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q388 q449) (@Cash.Proof.aj ℝ q7 q495 q443)
                                        have q497 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q492 q493) (Cash.Proof.node q495 q443)
                                        have q498 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q434 q488 (Cash.Proof.both _ _ _ _ _ _ _ q494 q496 q497)
                                        have q499 := @Cash.Proof.aLeaf ℝ q7 q10 (⟨0, 640, 0⟩) (⟨0, 65536, 0⟩) (⟨0, 66176, 0⟩) rfl
                                        let q500 := Cash.Proof.leaf ⟨0, 66176, 0⟩ q10
                                        have q501 := Cash.Proof.left0 _ _ _ _ _ q499 (@Cash.Proof.aj ℝ q7 q500 q313)
                                        let q502 := Cash.Proof.node q500 q313
                                        have q503 := Cash.Proof.left0 _ _ _ _ _ q501 (@Cash.Proof.aj ℝ q7 q502 q369)
                                        let q504 := Cash.Proof.node q502 q369
                                        have q505 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 3420001643704344299485929, 35713999999⟩ Cash.Proof.eps) q504
                                        have q506 := @Cash.Proof.cLeaf ℝ q7 q319 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
                                        have q507 := @Cash.Proof.left1 ℝ _ q315 q340 q405 Cash.Proof.z q315 q506 (@Cash.Proof.azr ℝ q7 q315)
                                        let q508 := Cash.Proof.node q315 q370
                                        have q509 := @Cash.Proof.left0 ℝ _ q349 q370 q405 q315 q508 q507 (@Cash.Proof.aj ℝ q7 q315 q370)
                                        have q510 := Cash.Proof.left1 _ _ _ _ _ q509 (@Cash.Proof.aj ℝ q7 q216 q508)
                                        let q511 := Cash.Proof.node q216 q508
                                        have q512 := Cash.Proof.right0 _ _ _ _ _ q510 (@Cash.Proof.aj ℝ q7 q511 q490)
                                        have q513 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q503 q505) q512 (@Cash.Proof.aj ℝ _ _ _)
                                        let q514 := Cash.Proof.node q342 q449
                                        have q515 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q342 q449) (@Cash.Proof.aj ℝ q7 q388 q514)
                                        let q516 := Cash.Proof.node q388 q514
                                        let q517 := Cash.Proof.node q443 q217
                                        have q518 := Cash.Proof.both _ _ _ _ _ _ _ q515 (@Cash.Proof.ajs ℝ q7 q217 q443) (@Cash.Proof.aj ℝ q7 q516 q517)
                                        have q519 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3420001643704344299485929, 35713999999⟩ Cash.Proof.eps) q504) (Cash.Proof.node q511 q490))
                                          (Cash.Proof.node q516 q517)
                                        have q520 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q373 q498 (Cash.Proof.both _ _ _ _ _ _ _ q513 q518 q519)
                                        have q521 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨3420001643704344299485929, 0, 35713999999⟩) (⟨0, 3420001643704344299485929, 35713999999⟩) rfl
                                        have q522 := @Cash.Proof.cLeaf ℝ q7 q160 (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
                                        have q523 := @Cash.Proof.cLeaf ℝ q7 q142 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
                                        have q524 := @Cash.Proof.aLeaf ℝ q7 q10 (⟨99999, 0, 0⟩) (⟨0, 66176, 0⟩) (⟨33823, 0, 0⟩) rfl
                                        let q525 := Cash.Proof.leaf ⟨33823, 0, 0⟩ q10
                                        have q526 := Cash.Proof.left1 _ _ _ _ _ q524 (@Cash.Proof.aj ℝ q7 q76 q525)
                                        let q527 := Cash.Proof.node q76 q525
                                        have q528 := Cash.Proof.both _ _ _ _ _ _ _ q526 q523 (@Cash.Proof.azr ℝ q7 q527)
                                        have q529 := Cash.Proof.both _ _ _ _ _ _ _ q528 q522 (@Cash.Proof.azr ℝ q7 q527)
                                        have q530 := Cash.Proof.both _ _ _ _ _ _ _ q521 q529 (@Cash.Proof.azl ℝ q7 q527)
                                        have q531 := @Cash.Proof.cLeaf ℝ q7 q139 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                                        have q532 := @Cash.Proof.right0 ℝ _ q406 q425 q149 Cash.Proof.z q425 q531 (@Cash.Proof.azl ℝ q7 q425)
                                        let q533 := Cash.Proof.node q387 q425
                                        have q534 := @Cash.Proof.right1 ℝ _ q387 q428 q149 q425 q533 q532 (@Cash.Proof.aj ℝ q7 q387 q425)
                                        have q535 := @Cash.Proof.cLeaf ℝ q7 q172 (⟨0, 8192, 0⟩) (⟨8192, 0, 0⟩) rfl
                                        have q536 := @Cash.Proof.right0 ℝ _ q442 q447 q179 Cash.Proof.z q447 q535 (@Cash.Proof.azl ℝ q7 q447)
                                        have q537 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2467009682717772408, 17856⟩) (⟨2467009707595123632, 0, 17856⟩)
                                          (⟨24877351224, 0, 17856⟩) rfl
                                        have q538 := @Cash.Proof.aj ℝ q7 q447 (Cash.Proof.leaf ⟨24877351224, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        let q539 := Cash.Proof.node q447 (Cash.Proof.leaf ⟨24877351224, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q540 := Cash.Proof.both _ _ _ _ _ _ _ q534 (Cash.Proof.both _ _ _ _ _ _ _ q536 q537 q538) (@Cash.Proof.aj ℝ q7 q533 q539)
                                        let q541 := Cash.Proof.node q533 q539
                                        have q542 := Cash.Proof.right1 _ _ _ _ _ q540 (@Cash.Proof.aj ℝ q7 q511 q541)
                                        have q543 := Cash.Proof.both _ _ _ _ _ _ _ q530 q542 (@Cash.Proof.aj ℝ _ q527 _)
                                        let q544 := Cash.Proof.node q514 q77
                                        have q545 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q77 q514) (@Cash.Proof.aj ℝ q7 q388 q544)
                                        have q546 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨0, 99999, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q217
                                        let q547 := Cash.Proof.node q217 (Cash.Proof.leaf ⟨0, 99999, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q548 := Cash.Proof.right1 _ _ _ _ _ q546 (@Cash.Proof.aj ℝ q7 q443 q547)
                                        let q549 := Cash.Proof.node q388 q544
                                        let q550 := Cash.Proof.node q443 q547
                                        have q551 := Cash.Proof.both _ _ _ _ _ _ _ q545 q548 (@Cash.Proof.aj ℝ q7 q549 q550)
                                        have q552 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q527 (Cash.Proof.node q511 q541)) (Cash.Proof.node q549 q550)
                                        have q553 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q202 q520 (Cash.Proof.both _ _ _ _ _ _ _ q543 q551 q552)
                                        let q555 := Cash.Proof.pre (Cash.L.Lg q241) 1 Cash.Proof.eps
                                        let q556 := Cash.Proof.node (Cash.Proof.node q11 q356) (Cash.Proof.leaf ⟨0, 1, 0⟩ q555)
                                        have q557 := @Cash.Proof.cLeaf ℝ q7 q355 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q558 := Cash.Proof.both _ _ _ _ _ _ _ q226 q557 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        let q559 := Cash.Proof.leaf ⟨1, 0, 0⟩ q555
                                        have q560 := Cash.Proof.left0 _ _ _ _ _ q558 (@Cash.Proof.azl ℝ q7 q559)
                                        have q561 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q243) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q241) q281
                                          (@Cash.Proof.ajs ℝ q7 q356 q11) q560
                                        have q562 := @Cash.L.weaken ℝ _ q241 1 3 rfl (Cash.L.refute _ _ q283)
                                        have q564 := fun (q554 : Cash.L.D q556 3) => Cash.L.orClash _ _ _ _ q561 q562 (@Cash.L.negD ℝ _ q556 _ 3 (@Cash.Proof.both ℝ _ _ _ _ q559 _ _ _ (@Cash.Proof.both ℝ _ q11 q356 q228 _ _ _ _ q302 q359
                                          (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q555 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) q554)
                                        have q565 := @Cash.L.unpackD ℝ q7 q556 Cash.Proof.Kind.eq (Cash.L.refute _ _ q564)
                                        have q566 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q555) rfl
                                        have q567 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q7 q10) rfl
                                        have q568 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q7 q355) rfl
                                        let q569 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q10
                                        let q570 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q355
                                        have q571 := Cash.Proof.mulL _ _ _ _ _ _ q567 q568 (@Cash.Proof.aj ℝ q7 q569 q570)
                                        let q572 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q555
                                        have q573 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q569 q570) q572
                                        have q574 := Cash.Proof.heqMul _ _ _ q565 (Cash.Proof.mulL _ _ _ _ _ _ q571 q566 q573)
                                        let q576 := Cash.Proof.node (Cash.Proof.node q11 q211) (Cash.Proof.leaf ⟨0, 1, 0⟩ q378)
                                        have q577 := Cash.Proof.preB q2 _ _ _ 3124 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                        have q578 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q577 rfl
                                        have q579 := @Cash.Proof.cLeaf ℝ q7 q210 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q580 := @Cash.Proof.both ℝ _ q228 (Cash.Proof.leaf ⟨0, 1, 0⟩ q210) q11 q211 Cash.Proof.z Cash.Proof.z Cash.Proof.z q226 q579 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q581 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q378)
                                        have q582 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q204) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q374) q578
                                          (@Cash.Proof.ajs ℝ q7 q211 q11) (Cash.Proof.left0 _ _ _ _ _ q580 q581)
                                        have q586 := Cash.Proof.preB q2 _ _ _ 781 781 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                        have q587 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q586 rfl
                                        have q589 := fun (q585 : Cash.L.D q203 6) => Cash.L.Product.conflict _ _ _ q587 _ _ _ (Cash.L.refute _ _ q299) (Cash.L.refute _ _ q299) q585 (@Eq.refl Bool true)
                                        have q591 := fun (q584 : Cash.L.D q204 6) => Cash.L.Product.conflict _ _ _ q206 _ _ _ (Cash.L.refute _ _ q589) (Cash.L.refute _ _ q589) q584 rfl
                                        have q593 := fun (q583 : Cash.L.D q374 6) => Cash.L.Product.conflict _ _ _ q578 _ _ _ (Cash.L.refute _ _ q591) (Cash.L.refute _ _ q255) q583 rfl
                                        have q594 := @Cash.L.weaken ℝ _ q374 1 3 rfl (Cash.L.refute _ _ q593)
                                        have q595 := @Cash.Proof.cLeaf ℝ q7 q378 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q596 := @Cash.Proof.cLeaf ℝ q7 q210 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q597 := @Cash.Proof.both ℝ _ q11 q211 q228 (Cash.Proof.leaf ⟨0, 1, 0⟩ q210) Cash.Proof.z Cash.Proof.z Cash.Proof.z q302 q596 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q598 := Cash.Proof.both _ _ _ _ _ _ _ q597 q595 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q600 := fun (q575 : Cash.L.D q576 3) => Cash.L.orClash _ _ _ _ q582 q594 (Cash.L.negD _ _ _ q598 q575)
                                        have q601 := @Cash.L.unpackD ℝ q7 q576 Cash.Proof.Kind.eq (Cash.L.refute _ _ q600)
                                        have q602 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q378) rfl
                                        have q603 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q7 q10) rfl
                                        have q604 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q7 q210) rfl
                                        let q605 := Cash.Proof.leaf ⟨0, 32, 0⟩ q10
                                        let q606 := Cash.Proof.leaf ⟨0, 32, 0⟩ q210
                                        have q607 := Cash.Proof.mulL _ _ _ _ _ _ q603 q604 (@Cash.Proof.aj ℝ q7 q605 q606)
                                        let q608 := Cash.Proof.leaf ⟨32, 0, 0⟩ q378
                                        have q609 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q605 q606) q608
                                        have q610 := Cash.Proof.heqMul _ _ _ q601 (Cash.Proof.mulL _ _ _ _ _ _ q607 q602 q609)
                                        have q611 := @Cash.Proof.aLeaf ℝ q7 q10 (⟨0, 1024, 0⟩) (⟨0, 32, 0⟩) (⟨0, 1056, 0⟩) rfl
                                        let q612 := Cash.Proof.leaf ⟨0, 1056, 0⟩ q10
                                        let q613 := Cash.Proof.node q606 q570
                                        have q614 := Cash.Proof.both _ _ _ _ _ _ _ q611 (@Cash.Proof.ajs ℝ q7 q570 q606) (@Cash.Proof.aj ℝ q7 q612 q613)
                                        let q615 := Cash.Proof.node q612 q613
                                        have q616 := @Cash.Proof.aj ℝ q7 q615 (Cash.Proof.node q572 q608)
                                        have q617 := Cash.Proof.both _ _ _ _ _ _ _ q614 (@Cash.Proof.aj ℝ q7 q572 q608) q616
                                        have q618 := @Cash.Proof.aLeaf ℝ q7 q555 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q619 := @Cash.Proof.cLeaf ℝ q7 q555 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q620 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q555) q321 (Cash.Proof.leaf ⟨2, 0, 0⟩ q555) Cash.Proof.z q321 q619 (@Cash.Proof.azl ℝ q7 q321)
                                        have q621 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q241) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q239) q285 q618 q620
                                        have q622 := Cash.Proof.both _ _ _ _ _ _ _ q619 q329 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q623 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q555) rfl
                                        have q624 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q320) rfl
                                        have q625 := Cash.Proof.mulL _ _ _ _ _ _ q623 q624 (@Cash.Proof.aj ℝ _ q559 _)
                                        have q626 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q625 (Cash.L.negD _ _ 4 q622 (Cash.L.packD _ _ q621))
                                        have q627 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q559 (Cash.Proof.leaf ⟨0, 1, 1⟩ q320)) Cash.Proof.Kind.eq q626
                                        have q628 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q7 q555) rfl
                                        have q629 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1024, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q320) rfl
                                        have q630 := Cash.Proof.mulL _ _ _ _ _ _ q628 q629 (@Cash.Proof.aj ℝ _ _ _)
                                        let q632 := Cash.Proof.pre q2 100000 Cash.Proof.eps
                                        let q633 := Cash.Proof.leaf ⟨1, 0, 0⟩ q632
                                        let q634 := Cash.Proof.pre (Cash.L.Lg q633) 1 Cash.Proof.eps
                                        let q635 := Cash.Proof.leaf ⟨0, 1, 0⟩ q634
                                        let q636 := Cash.Proof.node q454 q635
                                        let q641 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 12500 Cash.Proof.eps)
                                        have q644 := fun (q642 : Cash.L.D q375 6) => Cash.L.Product.conflict _ _ _ q377 _ _ _ (Cash.L.refute _ _ q593) (Cash.L.refute _ _ q593) q642 rfl
                                        have q645 := Cash.Proof.preB q2 _ _ _ 6250 6250 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                        have q646 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q645 rfl
                                        have q648 := fun (q640 : Cash.L.D q641 6) => Cash.L.Product.conflict _ _ _ q646 _ _ _ (Cash.L.refute _ _ q644) (Cash.L.refute _ _ q644) q640 (@Eq.refl Bool true)
                                        have q649 := Cash.Proof.preB q2 _ _ _ 12500 12500 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                        have q650 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q649 rfl
                                        have q652 := fun (q639 : Cash.L.D q63 6) => Cash.L.Product.conflict _ _ _ q650 _ _ _ (Cash.L.refute _ _ q648) (Cash.L.refute _ _ q648) q639 (@Eq.refl Bool true)
                                        have q654 := fun (q638 : Cash.L.D q64 6) => Cash.L.Product.conflict _ _ _ q66 _ _ _ (Cash.L.refute _ _ q652) (Cash.L.refute _ _ q652) q638 rfl
                                        have q655 := Cash.Proof.preB q2 _ _ _ 50000 50000 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                        have q656 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q655 rfl
                                        have q658 := fun (q637 : Cash.L.D q633 6) => Cash.L.Product.conflict _ _ _ q656 _ _ _ (Cash.L.refute _ _ q654) (Cash.L.refute _ _ q654) q637 (@Eq.refl Bool true)
                                        have q659 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q7 q2)
                                        have q660 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q659 q257) (@Cash.Proof.normAtom ℝ q7 q2) q261
                                        have q661 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q660 q265) q269
                                        have q662 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q661 q171) q156
                                        have q663 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q662 q277) (@Cash.Proof.normAtom ℝ q7 q2) q281
                                        have q664 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q663 q285) (@Cash.Proof.normAtom ℝ q7 q2) q289
                                        have q665 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q664 q293) q138
                                        have q666 := Cash.Proof.powSucc _ _ _ _ _ q665 (@Cash.Proof.normAtom ℝ q7 q2) q225
                                        have q667 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q666 q587) q206
                                        have q668 := Cash.Proof.powSucc _ _ _ _ _ q667 (@Cash.Proof.normAtom ℝ q7 q2) q578
                                        have q669 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q668 q377) q646
                                        have q670 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q669 q650) q66
                                        have q671 := @Cash.Proof.cLeaf ℝ q7 q632 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q672 := @Cash.Proof.normNeg ℝ _ (q2 ^ 100000 :) q633 (Cash.Proof.leaf ⟨0, 1, 0⟩ q632) (Cash.Proof.powDouble _ _ _ _ q670 q656) q671
                                        have q673 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q672 (@Cash.Proof.ajs ℝ _ q18 _)
                                        have q674 := And.left (And.right (And.right (Dial.geo t.toDial)))
                                        have q675 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q673 q674
                                        have q676 := @Cash.Proof.cLeaf ℝ q7 q632 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q677 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q678 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q632) q18 q633 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) Cash.Proof.z Cash.Proof.z Cash.Proof.z q676 q677 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q679 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q680 := Cash.Proof.left1 _ _ _ _ _ q679 (@Cash.Proof.azr ℝ q7 q633)
                                        let q681 := Cash.Proof.leaf ⟨1, 0, 0⟩ q634
                                        have q682 := Cash.Proof.left0 _ _ _ _ _ q456 (@Cash.Proof.azl ℝ q7 q681)
                                        have q683 := @Cash.Proof.cLeaf ℝ q7 q448 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q684 := @Cash.Proof.cLeaf ℝ q7 q634 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q685 := Cash.Proof.both _ _ _ _ _ _ _ q683 q684 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q688 := fun (q631 : Cash.L.D q636 2) => have q686 := (@Cash.L.negD ℝ _ q636 (Cash.Proof.node q449 q681) 2 q685 q631 :);
                                          (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q633) q451 q680 q682 _ _ 6 1 (Cash.L.refute _ _ q658) (@Cash.L.topD ℝ q7 q18) (Cash.L.negD _ _ 5 q678
                                             (Cash.L.packD _ _ q675)) q686 (@Eq.refl Bool true) :)
                                        have q689 := @Cash.L.unpackD ℝ q7 q636 Cash.Proof.Kind.ge (Cash.L.refute _ _ q688)
                                        have q690 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q627 q630) q689 (@Cash.Proof.right0 ℝ _ q454 q635 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q454 _ _ (@Cash.Proof.aj ℝ _ _ q454)
                                          (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q635))
                                        let q691 := Cash.Proof.pre (Cash.L.Lg q641) 1 Cash.Proof.eps
                                        have q692 := @Cash.Proof.aLeaf ℝ q7 q691 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q693 := @Cash.Proof.cLeaf ℝ q7 q691 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q694 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q67)
                                        have q695 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q641) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q63) q650 q692 (Cash.Proof.left1 _ _ _ _ _ q693 q694)
                                        have q696 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q67) rfl
                                        have q697 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q7 q691) (@Eq.refl Bool true)
                                        let q698 := Cash.Proof.leaf ⟨4, 0, 0⟩ q67
                                        let q699 := Cash.Proof.leaf ⟨0, 8, 0⟩ q691
                                        have q700 := Cash.Proof.mulL _ _ _ _ _ _ q696 q697 (@Cash.Proof.aj ℝ q7 q698 q699)
                                        have q701 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q695)) q700
                                        have q702 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q690 q701 (@Cash.Proof.both ℝ _ _ q635 q698 q699 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q698 _ _ (@Cash.Proof.aj ℝ _ _ q698) (@Cash.Proof.aj ℝ _ _ _))
                                          (@Cash.Proof.aj ℝ _ q635 q699) (@Cash.Proof.aj ℝ _ _ _))
                                        have q703 := @Cash.Proof.cLeaf ℝ q7 q555 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
                                        have q704 := @Cash.Proof.left0 ℝ _ q572 q608 (Cash.Proof.leaf ⟨0, 1024, 0⟩ q555) Cash.Proof.z q608 q703 (@Cash.Proof.azl ℝ q7 q608)
                                        let q705 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨512, 0, 0⟩ q320) q454) q698
                                        have q706 := Cash.Proof.right0 _ _ _ _ _ q704 (@Cash.Proof.aj ℝ q7 q608 q705)
                                        let q707 := Cash.Proof.node q608 q705
                                        let q708 := Cash.Proof.node q635 q699
                                        have q709 := Cash.Proof.right0 _ _ _ _ _ q706 (@Cash.Proof.aj ℝ q7 q707 q708)
                                        have q710 := @Cash.Proof.aj ℝ q7 q615 (Cash.Proof.node q707 q708)
                                        have q711 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hadd _ _ _ _ _ q574 q610 q617) q702 (Cash.Proof.left1 _ _ _ _ _ q709 q710)
                                        have q712 := @Cash.Proof.aLeaf ℝ q7 q70 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q713 := @Cash.Proof.cLeaf ℝ q7 q70 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let q714 := Cash.Proof.leaf ⟨0, 2, 0⟩ q70
                                        have q715 := @Cash.Proof.left0 ℝ _ q714 q681 q76 Cash.Proof.z q681 q713 (@Cash.Proof.azl ℝ q7 q681)
                                        have q716 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q64) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q633) q656 q712 q715
                                        have q717 := @Cash.Proof.cLeaf ℝ q7 q634 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q718 := Cash.Proof.both _ _ _ _ _ _ _ q713 q717 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q719 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q70) rfl
                                        have q720 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q634) rfl
                                        let q721 := Cash.Proof.leaf ⟨0, 1, 1⟩ q634
                                        have q722 := Cash.Proof.mulL _ _ _ _ _ _ q719 q720 (@Cash.Proof.aj ℝ q7 q71 q721)
                                        have q723 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q722 (Cash.L.negD _ _ 4 q718 (Cash.L.packD _ _ q716))
                                        have q724 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q71 q721) Cash.Proof.Kind.eq q723
                                        have q725 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q70) rfl
                                        have q726 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q634) rfl
                                        have q727 := @Cash.Proof.mulL ℝ _ q71 q721 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q714 q681 (Cash.Proof.node q714 q681) q725 q726 (@Cash.Proof.aj ℝ q7 q714 q681)
                                        let q729 := Cash.Proof.pre (Cash.L.Lg q250) 1 Cash.Proof.eps
                                        let q730 := Cash.Proof.node (Cash.Proof.node q11 q411) (Cash.Proof.leaf ⟨0, 1, 0⟩ q729)
                                        have q731 := @Cash.Proof.cLeaf ℝ q7 q410 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q732 := Cash.Proof.both _ _ _ _ _ _ _ q226 q731 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        let q733 := Cash.Proof.leaf ⟨1, 0, 0⟩ q729
                                        have q734 := Cash.Proof.left0 _ _ _ _ _ q732 (@Cash.Proof.azl ℝ q7 q733)
                                        have q735 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q252) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q250) q261
                                          (@Cash.Proof.ajs ℝ q7 q411 q11) q734
                                        have q736 := @Cash.L.weaken ℝ _ q250 1 3 rfl (Cash.L.refute _ _ q263)
                                        have q738 := fun (q728 : Cash.L.D q730 3) => Cash.L.orClash _ _ _ _ q735 q736 (@Cash.L.negD ℝ _ q730 _ 3 (@Cash.Proof.both ℝ _ _ _ _ q733 _ _ _ (@Cash.Proof.both ℝ _ q11 q411 q228 _ _ _ _ q302 q414
                                          (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q729 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) q728)
                                        have q739 := @Cash.L.unpackD ℝ q7 q730 Cash.Proof.Kind.eq (Cash.L.refute _ _ q738)
                                        have q740 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32768, 0⟩) (⟨32768, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q729) rfl
                                        have q741 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32768, 0⟩) (⟨0, 32768, 0⟩) (@Cash.Proof.epsR ℝ q7 q10) rfl
                                        have q742 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32768, 0⟩) (⟨0, 32768, 0⟩) (@Cash.Proof.epsR ℝ q7 q410) rfl
                                        let q743 := Cash.Proof.leaf ⟨0, 32768, 0⟩ q10
                                        let q744 := Cash.Proof.leaf ⟨0, 32768, 0⟩ q410
                                        have q745 := Cash.Proof.mulL _ _ _ _ _ _ q741 q742 (@Cash.Proof.aj ℝ q7 q743 q744)
                                        have q746 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q743 q744) (Cash.Proof.leaf ⟨32768, 0, 0⟩ q729)
                                        have q747 := Cash.Proof.heqMul _ _ _ q739 (Cash.Proof.mulL _ _ _ _ _ _ q745 q740 q746)
                                        have q748 := @Cash.Proof.aLeaf ℝ q7 q381 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q749 := @Cash.Proof.cLeaf ℝ q7 q381 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q750 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q691)
                                        have q751 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q375) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q641) q646 q748 (Cash.Proof.left0 _ _ _ _ _ q749 q750)
                                        have q752 := @Cash.Proof.cLeaf ℝ q7 q691 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q753 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q381) (Cash.Proof.leaf ⟨1, 0, 0⟩ q691) (Cash.Proof.leaf ⟨2, 0, 0⟩ q381) (Cash.Proof.leaf
                                          ⟨0, 1, 0⟩ q691) Cash.Proof.z Cash.Proof.z Cash.Proof.z q749 q752 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q754 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q381) rfl
                                        have q755 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q691) rfl
                                        let q756 := Cash.Proof.leaf ⟨0, 1, 1⟩ q691
                                        have q757 := Cash.Proof.mulL _ _ _ _ _ _ q754 q755 (@Cash.Proof.aj ℝ q7 q382 q756)
                                        have q758 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q757 (Cash.L.negD _ _ 4 q753 (Cash.L.packD _ _ q751))
                                        have q759 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q382 q756) Cash.Proof.Kind.eq q758
                                        have q760 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q7 q381) rfl
                                        have q761 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q691) rfl
                                        let q762 := Cash.Proof.leaf ⟨0, 16, 0⟩ q381
                                        let q763 := Cash.Proof.leaf ⟨8, 0, 0⟩ q691
                                        have q764 := Cash.Proof.mulL _ _ _ _ _ _ q760 q761 (@Cash.Proof.aj ℝ q7 q762 q763)
                                        have q765 := @Cash.Proof.aLeaf ℝ q7 q729 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q766 := @Cash.Proof.cLeaf ℝ q7 q729 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q767 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q435)
                                        have q768 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q250) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q248) q265 q765 (Cash.Proof.left0 _ _ _ _ _ q766 q767)
                                        have q769 := @Cash.Proof.cLeaf ℝ q7 q435 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q770 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q729) (Cash.Proof.leaf ⟨1, 0, 0⟩ q435) (Cash.Proof.leaf ⟨2, 0, 0⟩ q729) (Cash.Proof.leaf
                                          ⟨0, 1, 0⟩ q435) Cash.Proof.z Cash.Proof.z Cash.Proof.z q766 q769 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q771 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q729) rfl
                                        have q772 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q435) rfl
                                        let q773 := Cash.Proof.leaf ⟨0, 1, 1⟩ q435
                                        have q774 := Cash.Proof.mulL _ _ _ _ _ _ q771 q772 (@Cash.Proof.aj ℝ q7 q733 q773)
                                        have q775 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q774 (Cash.L.negD _ _ 4 q770 (Cash.L.packD _ _ q768))
                                        have q776 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q733 q773) Cash.Proof.Kind.eq q775
                                        have q777 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32768, 0⟩) (⟨0, 32768, 0⟩) (@Cash.Proof.epsR ℝ q7 q729) rfl
                                        have q778 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32768, 0⟩) (⟨16384, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q435) rfl
                                        let q779 := Cash.Proof.leaf ⟨16384, 0, 0⟩ q435
                                        have q780 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 32768, 0⟩ q729) q779
                                        have q781 := Cash.Proof.heqMul _ _ _ q776 (Cash.Proof.mulL _ _ _ _ _ _ q777 q778 q780)
                                        have q782 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q759 q764) q781 (@Cash.Proof.left1 ℝ _ q762 q763 _ _ _ (@Cash.Proof.right1 ℝ _ _ q779 q763 _ _ (@Cash.Proof.aj ℝ _ q763 q779)
                                          (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q762 _))
                                        have q783 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q747 q782 (@Cash.Proof.both ℝ _ _ _ q762 _ _ _ _ (@Cash.Proof.left1 ℝ _ q743 q744 q762 _ _ (@Cash.Proof.ajs ℝ _ q744 q762)
                                          (@Cash.Proof.aj ℝ _ q743 _)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q729 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                        have q784 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q724 q727) q783 (@Cash.Proof.both ℝ _ q714 q681 _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q743 _ q714 _ _
                                          (@Cash.Proof.aj ℝ _ q714 q743) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q681 _) (@Cash.Proof.aj ℝ _ _ _))
                                        have q785 := @Cash.Proof.aLeaf ℝ q7 q222 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q786 := @Cash.Proof.cLeaf ℝ q7 q222 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q787 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q207)
                                        have q788 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q221) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q203) q587 q785 (Cash.Proof.left0 _ _ _ _ _ q786 q787)
                                        have q789 := @Cash.Proof.cLeaf ℝ q7 q207 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q790 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q222) (Cash.Proof.leaf ⟨1, 0, 0⟩ q207) (Cash.Proof.leaf ⟨2, 0, 0⟩ q222) (Cash.Proof.leaf
                                          ⟨0, 1, 0⟩ q207) Cash.Proof.z Cash.Proof.z Cash.Proof.z q786 q789 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q791 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q222) rfl
                                        have q792 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q207) rfl
                                        let q793 := Cash.Proof.leaf ⟨0, 1, 1⟩ q207
                                        have q794 := Cash.Proof.mulL _ _ _ _ _ _ q791 q792 (@Cash.Proof.aj ℝ q7 q230 q793)
                                        have q795 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q794 (Cash.L.negD _ _ 4 q790 (Cash.L.packD _ _ q788))
                                        have q796 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q230 q793) Cash.Proof.Kind.eq q795
                                        have q797 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ q7 q222) rfl
                                        have q798 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 128, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q207) rfl
                                        let q799 := Cash.Proof.leaf ⟨0, 128, 0⟩ q222
                                        let q800 := Cash.Proof.leaf ⟨64, 0, 0⟩ q207
                                        have q801 := Cash.Proof.mulL _ _ _ _ _ _ q797 q798 (@Cash.Proof.aj ℝ q7 q799 q800)
                                        have q802 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                        have q803 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q802 rfl
                                        have q804 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                        have q805 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q804 (@Eq.refl Bool true)
                                        have q806 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                        have q807 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨17857, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q808 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q49 q91 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨15625, 0, 0⟩) rfl) q803 q805 (Cash.Proof.left0 _ _ _ _ _ q806 q807)
                                          (@Eq.refl Bool true)
                                        have q809 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨17857, 0, 0⟩) (⟨0, 17857, 0⟩) rfl
                                        have q810 := Cash.Proof.both _ _ _ _ _ _ _ q806 q809 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q811 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) q54 rfl
                                        have q812 := Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) q129 rfl
                                        have q813 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 17857, 248775⟩
                                          (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q814 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 248775⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q811 q812 q813) (Cash.L.negD _ _ 1 q810 (Cash.L.packD _ _ q808))
                                        have q815 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 17857, 248775⟩) (⟨17857, 0, 248775⟩) rfl
                                        have q816 := Cash.Proof.both _ _ _ _ _ _ _ q457 q815 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q817 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                          ⟨17857, 0, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q816 q814)
                                        have q818 := @Cash.Proof.hpos ℝ q7 (⟨24877351224, 0, 17856⟩) rfl
                                        have q819 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨24877351224, 0, 17856⟩) (⟨0, 24877351224, 17856⟩) q54 rfl
                                        have q820 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨24877351224, 0, 17856⟩) (⟨99999, 0, 0⟩) q129 rfl
                                        have q821 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 24877351224, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨99999, 0, 0⟩
                                          (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q822 := Cash.Proof.hmul _ _ _ _ _ q817 q818 (Cash.Proof.mulL _ _ _ _ _ _ q819 q820 q821)
                                        have q823 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q796 q801) q822 (@Cash.Proof.both ℝ _ q799 q800 _ _ _ _ _ (@Cash.Proof.aj ℝ _ q799 _) (@Cash.Proof.aj ℝ _ q800 _)
                                          (@Cash.Proof.aj ℝ _ _ _))
                                        let q824 := Cash.Proof.node q762 q744
                                        have q825 := @Cash.Proof.aj ℝ q7 q824 (Cash.Proof.leaf ⟨0, 24877351224, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        let q826 := Cash.Proof.node q824 (Cash.Proof.leaf ⟨0, 24877351224, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q827 := Cash.Proof.right1 _ _ _ _ _ q825 (@Cash.Proof.aj ℝ q7 q799 q826)
                                        let q828 := Cash.Proof.node q714 q743
                                        let q829 := Cash.Proof.node q799 q826
                                        have q830 := Cash.Proof.left1 _ _ _ _ _ q827 (@Cash.Proof.aj ℝ q7 q828 q829)
                                        let q831 := Cash.Proof.node q681 (Cash.Proof.node q763 q779)
                                        let q832 := Cash.Proof.node q800 (Cash.Proof.leaf ⟨99999, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q833 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q828 q829) (Cash.Proof.node q831 q832)
                                        have q834 := Cash.Proof.both _ _ _ _ _ _ _ q830 (@Cash.Proof.aj ℝ q7 q831 q832) q833
                                        have q835 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q784 q823 q834
                                        have q836 := @Cash.Proof.aLeaf ℝ q7 q10 (⟨0, 1056, 0⟩) (⟨0, 32768, 0⟩) (⟨0, 33824, 0⟩) rfl
                                        let q837 := Cash.Proof.leaf ⟨0, 33824, 0⟩ q10
                                        have q838 := Cash.Proof.right1 _ _ _ _ _ q836 (@Cash.Proof.aj ℝ q7 q714 q837)
                                        let q839 := Cash.Proof.node q799 q570
                                        have q840 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q570 q799) (@Cash.Proof.aj ℝ q7 q606 q839)
                                        let q841 := Cash.Proof.node q606 q839
                                        have q842 := Cash.Proof.right0 _ _ _ _ _ q840 (@Cash.Proof.aj ℝ q7 q841 q826)
                                        have q843 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q714 q837) (Cash.Proof.node q841 q826)
                                        have q844 := @Cash.Proof.cLeaf ℝ q7 q691 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                        have q845 := @Cash.Proof.right0 ℝ _ q763 q779 q699 Cash.Proof.z q779 q844 (@Cash.Proof.azl ℝ q7 q779)
                                        have q846 := @Cash.Proof.both ℝ _ q635 q699 q681 (Cash.Proof.node q763 q779) Cash.Proof.z q779 q779 q684 q845 (@Cash.Proof.azl ℝ q7 q779)
                                        have q847 := Cash.Proof.right0 _ _ _ _ _ q846 (@Cash.Proof.aj ℝ q7 q779 q832)
                                        have q848 := @Cash.Proof.aj ℝ q7 q707 (Cash.Proof.node q779 q832)
                                        have q849 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q838 q842 q843) (Cash.Proof.left1 _ _ _ _ _ q847 q848) (@Cash.Proof.aj ℝ _ _ _)
                                        have q850 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q711 q835 q849
                                        have q851 := @Cash.Proof.cLeaf ℝ q7 q70 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                        have q852 := @Cash.Proof.aLeaf ℝ q7 q10 (⟨33823, 0, 0⟩) (⟨0, 33824, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q853 := @Cash.Proof.both ℝ _ q76 q525 q714 q837 Cash.Proof.z q228 q228 q851 q852 (@Cash.Proof.azl ℝ q7 q228)
                                        have q854 := @Cash.Proof.cLeaf ℝ q7 q210 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                        have q855 := @Cash.Proof.cLeaf ℝ q7 q222 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
                                        have q856 := @Cash.Proof.cLeaf ℝ q7 q355 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
                                        have q857 := Cash.Proof.both _ _ _ _ _ _ _ q855 q856 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q858 := @Cash.Proof.both ℝ _ q216 q508 q606 q839 Cash.Proof.z Cash.Proof.z Cash.Proof.z q854 q857 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q859 := @Cash.Proof.cLeaf ℝ q7 q381 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                        have q860 := @Cash.Proof.cLeaf ℝ q7 q410 (⟨32768, 0, 0⟩) (⟨0, 32768, 0⟩) rfl
                                        have q861 := @Cash.Proof.both ℝ _ q387 q425 q762 q744 Cash.Proof.z Cash.Proof.z Cash.Proof.z q859 q860 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q862 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨24877351224, 0, 17856⟩) (⟨0, 24877351224, 17856⟩) rfl
                                        have q863 := Cash.Proof.left1 _ _ _ _ _ q862 (@Cash.Proof.azr ℝ q7 q447)
                                        have q864 := Cash.Proof.both _ _ _ _ _ _ _ q861 q863 (@Cash.Proof.azl ℝ q7 q447)
                                        have q865 := Cash.Proof.both _ _ _ _ _ _ _ q858 q864 (@Cash.Proof.azl ℝ q7 q447)
                                        have q866 := @Cash.Proof.both ℝ _ q527 (Cash.Proof.node q511 q541) (Cash.Proof.node q714 q837) (Cash.Proof.node q841 q826) q228 q447 (Cash.Proof.node q228 q447) q853 q865
                                          (@Cash.Proof.aj ℝ q7 q228 q447)
                                        have q867 := @Cash.Proof.cLeaf ℝ q7 q378 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                        have q868 := @Cash.Proof.cLeaf ℝ q7 q67 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                        have q869 := @Cash.Proof.cLeaf ℝ q7 q320 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
                                        have q870 := Cash.Proof.both _ _ _ _ _ _ _ q869 q456 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q871 := Cash.Proof.both _ _ _ _ _ _ _ q870 q868 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q872 := Cash.Proof.both _ _ _ _ _ _ _ q867 q871 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q873 := @Cash.Proof.cLeaf ℝ q7 q435 (⟨0, 16384, 0⟩) (⟨16384, 0, 0⟩) rfl
                                        have q874 := @Cash.Proof.cLeaf ℝ q7 q207 (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
                                        have q875 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 99999, 0⟩) (⟨99999, 0, 0⟩) rfl
                                        have q876 := Cash.Proof.both _ _ _ _ _ _ _ q874 q875 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q877 := Cash.Proof.both _ _ _ _ _ _ _ q873 q876 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q878 := @Cash.Proof.both ℝ _ q549 q550 q707 (Cash.Proof.node q779 q832) Cash.Proof.z Cash.Proof.z Cash.Proof.z q872 q877 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                        have q879 := Cash.Proof.both _ _ _ _ _ _ _ q866 q878 (@Cash.Proof.azr ℝ _ _)
                                        have q880 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q553 q850 q879
                                        have q882 := fun (q1 : ¬q2 ≤ q4 / 2) => have q44 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q43 (@Cash.Proof.negLE ℝ _ q2 _ q1) :); have q46 := (fun (q6 : Cash.L.D q15 6) =>
                                          Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q13) (@Cash.Proof.left1 ℝ _ q9 _ q13 _ q9
                                          (@Cash.Proof.cLeaf ℝ _ q12 _ _ rfl) (@Cash.Proof.azr ℝ _ q9)) (@Cash.Proof.left1 ℝ _ q11 _ _ _ q11 (@Cash.Proof.cLeaf ℝ _ q14 _ _ rfl) (@Cash.Proof.azr ℝ _ q11)) _ _ 1 _ (@Cash.L.topD ℝ q7 q9) q37
                                          (Cash.L.packD _ _ q44) q6 rfl :); have q47 := (@Cash.L.unpackD ℝ q7 q15 Cash.Proof.Kind.gt (Cash.L.refute _ _ q46) :); have q881 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q47 q880
                                          (@Cash.Proof.both ℝ _ q11 _ q228 q447 _ _ _ q302 (@Cash.Proof.cLeaf ℝ _ q14 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q881 :)
                                        exact Classical.byContradiction q882)
  linarith only [k,t.d_large]

set_option maxHeartbeats 4000000 in
lemma source [WAPI] (h : t.House) (A : t.Item) :
    ∃ (r : Shard) (P : Source A r), CheapSource P := by
  obtain ⟨I, Ω, fi, ne, d, x, cost, rate, inj, fit⟩ := A.supply
  have inj' := recover_inj (t := t) (by unfold room; positivity) (fun i => (fit i).1) inj
  obtain ⟨y,j,c,f,hue,haze⟩ := broaden (k := Huge.source t.toDial) (Huge.U_pos _)
    rfl h.estate d t.frame
  have on' (i) := (fit i).2.carry (j.comp (fun u => x u i))
  have less : d.e - y.e ≤ t.s^10 * (t.base * Nat.card I) := f.trans (by
    have log : Real.log (Nat.card Ω) ≤
        Nat.card I * (Nat.card t.Lane * (t.k * Real.log 2)) := by
      rcases Nat.eq_zero_or_pos (Nat.card Ω) with e|e
      · simp only [e,Nat.cast_zero,Real.log_zero]
        positivity
      apply le_trans (Real.log_le_log (by exact_mod_cast e)
        (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ inj')))
      rw [Nat.card_fun,Nat.card_fun,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,t.log_ring]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := t.toDial
     let q4 : ℝ := Nat.cast (Fintype.card (Huge.I q3))
     let q5 := 2 * q4 * (Huge.U q3)⁻¹
     let q6 := Real.log (Nat.cast (Nat.card Ω))
     let q7 := q3.s
     let q8 : ℝ := Nat.cast (Nat.card I)
     let q10 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q11 := Cash.Proof.pre q4 1 Cash.Proof.eps
     let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
     let q13 := Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps
     let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
     let q15 := q7⁻¹
     let q16 := Cash.Proof.pre (Real.log q15) 1 Cash.Proof.eps
     let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
     let q20 := q15 ^ 20
     let q21 := q20⁻¹
     let q22 := Cash.Proof.pre q21 1 Cash.Proof.eps
     let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
     have q24 := And.right (And.right (@Cash.Rules.inv_rule ℝ q10 q20))
     have q26 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q10 q15)
     have q27 := Cash.Proof.preB q15 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
     have q29 := Cash.Proof.preB q15 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
     have q31 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q26 q28) q30
     have q32 := Cash.Proof.preB q15 _ _ _ 4 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
     have q34 := Cash.Proof.powSucc _ _ _ _ _ q31 (@Cash.Proof.normAtom ℝ q10 q15) q33
     have q35 := Cash.Proof.preB q15 _ _ _ 5 5 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
     have q37 := Cash.Proof.preB q15 _ _ _ 10 10 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
     have q39 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q34 q36) q38
     have q40 := Cash.Proof.invOther _ _ _ _ q39 q39 (@Cash.Proof.normAtom ℝ q10 q21)
     have q41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q10) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q42 := Cash.Proof.normSub _ _ _ _ _ q40 q41 (@Cash.Proof.azr ℝ q10 q23)
     let q47 := Cash.Proof.pre q15 20 Cash.Proof.eps
     have q48 := @Cash.Proof.cLeaf ℝ q10 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q49 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q47)
     have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q10) (Cash.Proof.normNeg _ _ _ q39 q48) q49
     let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q15 10 Cash.Proof.eps)
     let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q15 5 Cash.Proof.eps)
     let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q15 4 Cash.Proof.eps)
     let q60 := Cash.Proof.pre q15 2 Cash.Proof.eps
     let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
     let q63 := Cash.Proof.pre q15 1 Cash.Proof.eps
     let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
     have q65 := And.right (And.right (@Cash.Rules.inv_rule ℝ q10 q7))
     have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q7 q7 _ q64 (@Cash.Proof.normAtom ℝ _ q7) (@Cash.Proof.normAtom ℝ _ q7) (@Cash.Proof.normAtom ℝ q10 q15)) q41 (@Cash.Proof.azr ℝ q10 q64)
     let q72 := Cash.Proof.pre q7 1 Cash.Proof.eps
     have q73 := @Cash.Proof.cLeaf ℝ q10 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q74 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q7) q73
     have q75 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q72)
     have q76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q10) q74 q75
     have q78 := And.right (And.right (And.right (And.right (Dial.pay q3))))
     have q79 := And.right (And.right (And.right (And.right q78)))
     have q80 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q7 _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q7) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q10) (@Cash.Proof.azl ℝ q10 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) q79
     have q82 := fun (q71 : q7 ≤ 0) => have q77 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q76 q71 :); have q81 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q77) (Cash.L.negD _ _ 1 q73 (Cash.L.packD _ _ q80)) :); (Cash.L.botD _ q81 :)
     have q83 := fun (q62 : Cash.L.D q64 6) => have q70 := (fun (q66 : 0 < q7⁻¹) => have q68 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q67 q66 :); have q69 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q68) q62 :);
       (Cash.L.botD _ q69 :) :); (Or.elim (And.left q65) q70 q82 :)
     have q85 := fun (q59 : Cash.L.D q61 6) => Cash.L.Product.conflict _ _ _ q28 _ _ _ (Cash.L.refute _ _ q83) (Cash.L.refute _ _ q83) q59 rfl
     have q87 := fun (q57 : Cash.L.D q58 6) => Cash.L.Product.conflict _ _ _ q30 _ _ _ (Cash.L.refute _ _ q85) (Cash.L.refute _ _ q85) q57 rfl
     have q89 := fun (q55 : Cash.L.D q56 6) => Cash.L.Product.conflict _ _ _ q33 _ _ _ (Cash.L.refute _ _ q87) (Cash.L.refute _ _ q83) q55 rfl
     have q91 := fun (q53 : Cash.L.D q54 6) => Cash.L.Product.conflict _ _ _ q36 _ _ _ (Cash.L.refute _ _ q89) (Cash.L.refute _ _ q89) q53 rfl
     have q93 := fun (q52 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q47) 6) => Cash.L.Product.conflict _ _ _ q38 _ _ _ (Cash.L.refute _ _ q91) (Cash.L.refute _ _ q91) q52 rfl
     have q95 := fun (q46 : q20 ≤ 0) => have q51 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q50 q46 :); have q94 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q51) (Cash.L.negD _ _ _ q48 (Cash.L.refute _ _ q93)) :);
       (Cash.L.botD _ q94 :)
     have q96 := fun (q19 : Cash.L.D q23 6) => have q45 := (fun (q25 : 0 < q20⁻¹) => have q43 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q42 q25 :); have q44 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q43) q19 :);
       (Cash.L.botD _ q44 :) :); (Or.elim (And.left q24) q45 q95 :)
     let q98 := Cash.Proof.pre q4 1 q22
     let q99 := Cash.Proof.leaf ⟨1, 0, 0⟩ q98
     let q100 := Cash.Proof.pre q6 1 Cash.Proof.eps
     have q101 := Cash.Proof.preL q21 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q100)
     have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q101) (@Eq.refl Bool true)
     let q104 := Cash.Proof.pre q4 1 (Cash.Proof.pre q21 1 q100)
     let q106 := Cash.Proof.pre q8 1 Cash.Proof.eps
     let q107 := Cash.Proof.pre (Theater.base t) 1 q106
     let q108 := Cash.Proof.pre q7 10 q107
     let q109 := Cash.Proof.leaf ⟨1, 0, 0⟩ q108
     let q111 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 10 Cash.Proof.eps)
     let q113 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 5 Cash.Proof.eps)
     let q115 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 4 Cash.Proof.eps)
     let q117 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 2 Cash.Proof.eps)
     have q118 := Cash.Proof.preB q7 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q118 rfl
     have q121 := fun (q116 : Cash.L.D q117 6) => Cash.L.Product.conflict _ _ _ q119 1 1 _ (Cash.L.packD _ _ q80) (Cash.L.packD _ _ q80) q116 (@Eq.refl Bool true)
     have q122 := Cash.Proof.preB q7 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q122 rfl
     have q125 := fun (q114 : Cash.L.D q115 6) => Cash.L.Product.conflict _ _ _ q123 _ _ _ (Cash.L.refute _ _ q121) (Cash.L.refute _ _ q121) q114 (@Eq.refl Bool true)
     have q126 := Cash.Proof.preB q7 _ _ _ 4 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q126 rfl
     have q129 := fun (q112 : Cash.L.D q113 6) => Cash.L.Product.conflict _ _ _ q127 _ 1 _ (Cash.L.refute _ _ q125) (Cash.L.packD _ _ q80) q112 (@Eq.refl Bool true)
     have q130 := Cash.Proof.preB q7 _ _ _ 5 5 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q130 rfl
     have q133 := fun (q110 : Cash.L.D q111 6) => Cash.L.Product.conflict _ _ _ q131 _ _ _ (Cash.L.refute _ _ q129) (Cash.L.refute _ _ q129) q110 (@Eq.refl Bool true)
     let q135 := Cash.Proof.leaf ⟨1, 0, 0⟩ q107
     have q136 := Cash.Proof.preL (Theater.base t) _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q106)
     have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q136 rfl
     let q139 := Cash.Proof.pre (Theater.base t) 1 Cash.Proof.eps
     let q140 := Cash.Proof.leaf ⟨1, 0, 0⟩ q139
     have q141 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q142 := Cash.Proof.left0 _ _ _ _ _ q141 (@Cash.Proof.azl ℝ q10 q140)
     have q143 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 0⟩) rfl)
     have q144 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q145 := @Cash.Proof.cLeaf ℝ q10 q139 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q146 := Cash.Proof.both _ _ _ _ _ _ _ q144 q145 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q147 := @Cash.Proof.cLeaf ℝ q10 q139 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q148 := Cash.Proof.both _ _ _ _ _ _ _ q141 q147 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q149 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q140 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q144) (@Cash.Proof.ajs ℝ _ q140 _)) (base_ge t)
     have q150 := Cash.L.negD _ _ 6 q146 (Cash.L.negD _ _ 5 q148 (Cash.L.packD _ _ q149))
     have q152 := fun (q138 : Cash.L.D q140 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q140) (@Cash.L.linkOne ℝ q10 Cash.L.Rules.realLaw) q142 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q138 q143 q150
       (@Cash.L.topD ℝ _ _) rfl
     have q153 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q8) q41 (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q10 (Nat.card I))
     have q155 := fun (q134 : Cash.L.D q135 2) => Cash.L.Product.conflict _ _ _ q137 _ 5 _ (Cash.L.refute _ _ q152) (Cash.L.packD _ _ q153) q134 rfl
     have q156 := Cash.Proof.preL q7 _ _ _ 10 (@Cash.Proof.epsL ℝ q10 q107)
     have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q156 rfl
     have q159 := fun (q105 : Cash.L.D q109 2) => Cash.L.Product.conflict _ _ _ q157 _ _ _ (Cash.L.refute _ _ q133) (Cash.L.refute _ _ q155) q105 (@Eq.refl Bool true)
     have q160 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q22)
     have q161 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q160 rfl
     have q162 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 q11) rfl
     have q163 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q10 2) (@Cash.Proof.normAtom ℝ q10 q4) q162
     have q164 := Cash.Proof.normMul _ _ _ _ _ q163 (@Cash.Proof.normAtom ℝ q10 q21) q161
     have q165 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q101) rfl
     have q166 := Cash.Proof.normMul q5 _ _ _ _ q164 (@Cash.Proof.normAtom ℝ q10 q6) q165
     have q167 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.powDouble ℝ _ q7 1 _ q117 (@Cash.Proof.normPowOne ℝ _ q7 _ (@Cash.Proof.normAtom ℝ q10 q7)) q119) q123
     have q168 := Cash.Proof.powSucc _ _ _ _ _ q167 (@Cash.Proof.normAtom ℝ q10 q7) q127
     have q169 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q168 q131) (@Cash.Proof.normMul ℝ _ _ q8 q140 _ q135 (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ q8) q137) q157
     have q170 := @Cash.Proof.cLeaf ℝ q10 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q171 := @Cash.Proof.normNeg ℝ _ (q7 ^ 10 * (Theater.base t * q8) :) q109 (Cash.Proof.leaf ⟨0, 1, 0⟩ q108) q169 q170
     have q172 := Cash.Proof.normSub _ _ _ _ _ q166 q171 (@Cash.Proof.ajs ℝ _ _ _)
     have q174 := @Cash.Proof.cLeaf ℝ q10 q108 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q175 := @Cash.Proof.cLeaf ℝ q10 q104 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     let q176 := Cash.Proof.leaf ⟨2, 0, 0⟩ q104
     have q177 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q108) q176 q109 (Cash.Proof.leaf ⟨0, 2, 0⟩ q104) Cash.Proof.z Cash.Proof.z Cash.Proof.z q174 q175 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q178 := @Cash.Proof.cLeaf ℝ q10 q104 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q179 := Cash.Proof.both _ _ _ _ _ _ _ q170 q178 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q181 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q108) q176 q109 Cash.Proof.z q176 q174 (@Cash.Proof.azl ℝ q10 q176)
     let q182 := Cash.Proof.pre (Cash.L.Lg q109) 1 Cash.Proof.eps
     have q183 := @Cash.Proof.cLeaf ℝ q10 q182 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q184 := Cash.Proof.pre (Cash.L.Lg q176) 1 Cash.Proof.eps
     let q185 := Cash.Proof.leaf ⟨1, 0, 0⟩ q184
     have q186 := Cash.Proof.left1 _ _ _ _ _ q183 (@Cash.Proof.azr ℝ q10 q185)
     have q187 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q104) rfl
     let q189 := Cash.Proof.leaf ⟨0, 1, 0⟩ q182
     let q190 := Cash.Proof.node q185 q189
     have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q160 rfl
     have q197 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q4) q41 (@Cash.Proof.azr ℝ q10 q12)
     have q198 := @Cash.Rules.natNonneg ℝ q10 (Fintype.card (Huge.I q3))
     have q199 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q197 q198
     have q201 := fun (q195 : Cash.L.D q99 2) => Cash.L.Product.conflict _ _ _ q196 5 _ _ (Cash.L.packD _ _ q199) (Cash.L.refute _ _ q96) q195 rfl
     have q205 := @Cash.Proof.cLeaf ℝ q10 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q206 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q4) q205
     have q207 := @Cash.Proof.ajs ℝ q10 q64 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
     have q208 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q15) q206 q207
     have q209 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q208 (axes t)
     have q210 := @Cash.Proof.cLeaf ℝ q10 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q211 := @Cash.Proof.cLeaf ℝ q10 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q212 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) q64 q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q63) Cash.Proof.z Cash.Proof.z Cash.Proof.z q210 q211 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q215 := @Cash.Proof.cLeaf ℝ q10 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q216 := @Cash.Proof.cLeaf ℝ q10 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q217 := Cash.Proof.both _ _ _ _ _ _ _ q215 q216 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     let q218 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
     have q220 := @Cash.Proof.hpos ℝ q10 (⟨100000000, 0, 69314718⟩) rfl
     have q221 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     have q222 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q223 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
     have q224 := Cash.L.log2Upper _ _ q221 (Cash.Proof.left1 _ _ _ _ _ q222 q223)
     have q225 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q226 := @Cash.Proof.epsR ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q227 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q226 rfl
     have q228 := Cash.Proof.mulL _ _ _ _ _ _ q225 q227 (@Cash.Proof.aj ℝ _ _ _)
     have q229 := Cash.L.posScaleD _ _ _ 1 q220 q228 (Cash.L.packD _ _ q224)
     have q230 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q229
     have q231 := @Cash.Proof.hpos ℝ q10 (⟨164161802878553231741728102744320303, 0, 892849999999⟩) rfl
     have q232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨164161802878553231741728102744320303, 0, 892849999999⟩) (⟨164161802878553231741728102744320303, 0, 892849999999⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q233 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨164161802878553231741728102744320303, 0, 892849999999⟩) (⟨0, 4736708313815806762247080674, 17856⟩) q226 rfl
     have q234 := Cash.Proof.mulL _ _ _ _ _ _ q232 q233 (@Cash.Proof.aj ℝ _ _ _)
     let q235 : ℝ := Nat.cast q3.N
     let q236 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q235 39 Cash.Proof.eps)
     let q237 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q235 78 Cash.Proof.eps)
     have q238 := Cash.Proof.preB q235 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q239 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q238 rfl
     let q240 := Cash.Proof.pre (Cash.L.Lg q236) 1 Cash.Proof.eps
     have q241 := @Cash.Proof.aLeaf ℝ q10 q240 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q242 := @Cash.Proof.cLeaf ℝ q10 q240 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q243 := Cash.Proof.pre (Cash.L.Lg q237) 1 Cash.Proof.eps
     let q244 := Cash.Proof.leaf ⟨1, 0, 0⟩ q243
     have q245 := Cash.Proof.left1 _ _ _ _ _ q242 (@Cash.Proof.azr ℝ q10 q244)
     have q246 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q236) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q237) q239 q241 q245
     have q247 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7680000, 0, 0⟩) (⟨7680000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q243) (@Eq.refl Bool true)
     have q248 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨7680000, 0, 0⟩) (⟨0, 15360000, 0⟩) (@Cash.Proof.epsR ℝ q10 q240) (@Eq.refl Bool true)
     let q249 := Cash.Proof.leaf ⟨7680000, 0, 0⟩ q243
     let q250 := Cash.Proof.leaf ⟨0, 15360000, 0⟩ q240
     have q251 := Cash.Proof.mulL _ _ _ _ _ _ q247 q248 (@Cash.Proof.aj ℝ q10 q249 q250)
     have q252 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q246)) q251
     have q253 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q230 q231 q234) q252 (@Cash.Proof.right0 ℝ _ q249 q250 _ _ _ (@Cash.Proof.left0 ℝ _ _ _ q249 _ _ (@Cash.Proof.aj ℝ _ _ q249) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ q250))
     let q254 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q235 9 Cash.Proof.eps)
     let q255 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q235 18 Cash.Proof.eps)
     have q256 := Cash.Proof.preB q235 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q257 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q256 rfl
     let q258 := Cash.Proof.pre (Cash.L.Lg q254) 1 Cash.Proof.eps
     have q259 := @Cash.Proof.aLeaf ℝ q10 q258 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q260 := @Cash.Proof.cLeaf ℝ q10 q258 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q261 := Cash.Proof.pre (Cash.L.Lg q255) 1 Cash.Proof.eps
     let q262 := Cash.Proof.leaf ⟨1, 0, 0⟩ q261
     have q263 := Cash.Proof.left1 _ _ _ _ _ q260 (@Cash.Proof.azr ℝ q10 q262)
     have q264 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q254) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q255) q257 q259 q263
     have q265 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30720000, 0, 0⟩) (⟨30720000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q261) (@Eq.refl Bool true)
     have q266 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨30720000, 0, 0⟩) (⟨0, 61440000, 0⟩) (@Cash.Proof.epsR ℝ q10 q258) (@Eq.refl Bool true)
     let q267 := Cash.Proof.leaf ⟨30720000, 0, 0⟩ q261
     let q268 := Cash.Proof.leaf ⟨0, 61440000, 0⟩ q258
     have q269 := Cash.Proof.mulL _ _ _ _ _ _ q265 q266 (@Cash.Proof.aj ℝ q10 q267 q268)
     have q270 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q264)) q269
     let q271 := Cash.Proof.node (Cash.Proof.leaf ⟨164161802878553231741728102744320303, 0, 892849999999⟩ Cash.Proof.eps) q249
     let q272 := Cash.Proof.node q271 q267
     have q273 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q271 q267) (@Cash.Proof.aj ℝ q10 q272 q268)
     let q274 := Cash.Proof.node q272 q268
     have q275 := @Cash.Proof.aj ℝ q10 q274 (Cash.Proof.leaf ⟨0, 4736708313815806762247080674, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q276 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q274 (Cash.Proof.leaf ⟨0, 4736708313815806762247080674, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q250
     have q277 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q273 q275) q276
     have q278 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q253 q270 q277
     let q280 := q3.I
     let q281 : ℝ := Nat.cast q280.G
     let q282 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q281 19 Cash.Proof.eps)
     let q283 := Cash.Proof.pre (Cash.L.Lg q282) 1 Cash.Proof.eps
     let q284 := Cash.Proof.leaf ⟨1, 0, 0⟩ q283
     let q285 := Cash.Proof.pre q281 1 Cash.Proof.eps
     let q286 := Cash.Proof.leaf ⟨1, 0, 0⟩ q285
     let q287 := Cash.Proof.pre (Cash.L.Lg q286) 1 Cash.Proof.eps
     let q288 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q281 18 Cash.Proof.eps)
     let q289 := Cash.Proof.pre (Cash.L.Lg q288) 1 Cash.Proof.eps
     let q290 := Cash.Proof.node (Cash.Proof.node q284 (Cash.Proof.leaf ⟨0, 1, 0⟩ q287)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q289)
     have q291 := Cash.Proof.preB q281 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q292 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q291 rfl
     let q293 := Cash.Proof.leaf ⟨1, 0, 0⟩ q289
     let q294 := Cash.Proof.leaf ⟨1, 0, 0⟩ q287
     have q295 := @Cash.Proof.cLeaf ℝ q10 q289 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q296 := @Cash.Proof.cLeaf ℝ q10 q287 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q297 := Cash.Proof.left1 _ _ _ _ _ q296 (@Cash.Proof.azr ℝ q10 q284)
     have q298 := Cash.Proof.both _ _ _ _ _ _ _ q297 q295 (@Cash.Proof.azr ℝ q10 q284)
     have q299 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q288) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q286) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q282) q292
       (@Cash.Proof.ajs ℝ q10 q293 q294) q298
     let q303 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q281 9 Cash.Proof.eps)
     let q305 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q281 8 Cash.Proof.eps)
     let q307 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q281 4 Cash.Proof.eps)
     let q309 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q281 2 Cash.Proof.eps)
     let q312 := q280.L
     let q313 := Cash.Proof.pre q312 32 Cash.Proof.eps
     let q314 := Cash.Proof.leaf ⟨1, 0, 0⟩ q313
     let q316 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q312 16 Cash.Proof.eps)
     let q318 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q312 8 Cash.Proof.eps)
     let q320 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q312 4 Cash.Proof.eps)
     let q322 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q312 2 Cash.Proof.eps)
     let q324 := Cash.Proof.pre q312 1 Cash.Proof.eps
     let q325 := Cash.Proof.leaf ⟨1, 0, 0⟩ q324
     have q326 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q327 := @Cash.Proof.aLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
     have q328 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q329 := @Cash.Proof.aLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
     have q330 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q331 := @Cash.Proof.aLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q332 := Cash.L.assemble _ _ _ _ _ _ q221 q221 (@Cash.Proof.hpos ℝ q10 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q10 (⟨2, 0, 0⟩) rfl) q330 q331
     have q333 := Cash.L.assemble _ _ _ _ _ _ q332 q221 (@Cash.Proof.hpos ℝ q10 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q10 (⟨2, 0, 0⟩) rfl) q328 q329
     have q334 := Cash.L.assemble _ _ _ _ _ _ q333 q333 (@Cash.Proof.hpos ℝ q10 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q10 (⟨8, 0, 0⟩) rfl) q326 q327
     have q335 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
     have q336 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q337 := Cash.L.assemble _ _ _ _ _ _ q334 q335 (@Cash.Proof.hpos ℝ q10 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q10 (⟨15625, 0, 0⟩) rfl) q336 (@Cash.Proof.aj ℝ _ _ _)
     have q338 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have q339 := Cash.Proof.left0 _ _ _ _ _ q338 (@Cash.Proof.azl ℝ q10 q325)
     have q340 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q341 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q10 (⟨1000000, 0, 0⟩) rfl) q340 q143
     have q342 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
     have q343 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q10 1000000) q342
     have q344 := @Cash.Proof.ajs ℝ q10 q325 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
     have q345 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q312) q343 q344
     have q346 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q345 (And.left (Dial.pay q3))
     have q347 := @Cash.Proof.cLeaf ℝ q10 q324 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q348 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q325 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q324) Cash.Proof.z Cash.Proof.z Cash.Proof.z q338 q347
       (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q349 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q350 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ q10 q324) (@Eq.refl Bool true)
     have q351 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q324)
     have q352 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q349 q350 q351) (Cash.L.negD _ _ 5 q348 (Cash.L.packD _ _ q346))
     have q353 := @Cash.Proof.cLeaf ℝ q10 q324 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
     have q354 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q324) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
       ⟨1, 0, 999999⟩ q324) Cash.Proof.z Cash.Proof.z Cash.Proof.z q144 q353 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q355 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q356 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q324) rfl
     have q357 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q325
     have q358 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ q324) (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q325 (Cash.Proof.node
       (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q325) q355 q356 q357
     have q359 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q10 (⟨1000000, 0, 0⟩) rfl) q358 (Cash.L.negD _ _ _ q354 q352)
     have q360 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) q226 rfl
     let q361 := Cash.Proof.pre (Cash.L.Lg q325) 1 Cash.Proof.eps
     have q362 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q361) (@Eq.refl Bool true)
     let q363 := Cash.Proof.leaf ⟨1, 0, 0⟩ q361
     have q364 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q363
     have q365 := @Cash.Proof.epsR ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q366 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨6, 0, 0⟩) (⟨0, 1, 0⟩) q365 (@Eq.refl Bool true)
     have q367 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q363) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q368 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q360 q362 q364) q366 q367
     have q369 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q370 := @Cash.Proof.cLeaf ℝ q10 q361 (⟨0, 1, 5⟩) (⟨1, 0, 5⟩) rfl
     have q371 := Cash.Proof.both _ _ _ _ _ _ _ q369 q370 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q372 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
     have q373 := Cash.Proof.both _ _ _ _ _ _ _ q371 q372 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     let q374 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 5⟩ q361)) (Cash.Proof.leaf ⟨1, 0, 5⟩
       (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q375 := Cash.L.posScaleD _ _ _ 7 (@Cash.Proof.hpos ℝ q10 (⟨6, 0, 0⟩) rfl) q368 (Cash.L.negD _ _ _ q373 (@Cash.L.topD ℝ q10 q374))
     have q376 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
     have q377 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q363 (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q363 q376 (@Cash.Proof.azl ℝ q10 q363)
     have q378 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q379 := Cash.Proof.both _ _ _ _ _ _ _ q377 q378 (@Cash.Proof.azr ℝ q10 q363)
     have q381 := fun (q323 : Cash.L.D q325 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q325) q337 q339 q379 _ _ _ _ q323 q341 q359 q375 (@Eq.refl Bool true)
     have q382 := Cash.Proof.preB q312 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q383 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q382 rfl
     have q385 := fun (q321 : Cash.L.D q322 6) => Cash.L.Product.conflict _ _ _ q383 _ _ _ (Cash.L.refute _ _ q381) (Cash.L.refute _ _ q381) q321 (@Eq.refl Bool true)
     have q386 := Cash.Proof.preB q312 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q387 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q386 rfl
     have q389 := fun (q319 : Cash.L.D q320 6) => Cash.L.Product.conflict _ _ _ q387 _ _ _ (Cash.L.refute _ _ q385) (Cash.L.refute _ _ q385) q319 (@Eq.refl Bool true)
     have q390 := Cash.Proof.preB q312 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q391 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q390 rfl
     have q393 := fun (q317 : Cash.L.D q318 6) => Cash.L.Product.conflict _ _ _ q391 _ _ _ (Cash.L.refute _ _ q389) (Cash.L.refute _ _ q389) q317 (@Eq.refl Bool true)
     have q394 := Cash.Proof.preB q312 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q395 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q394 rfl
     have q397 := fun (q315 : Cash.L.D q316 6) => Cash.L.Product.conflict _ _ _ q395 _ _ _ (Cash.L.refute _ _ q393) (Cash.L.refute _ _ q393) q315 (@Eq.refl Bool true)
     have q398 := Cash.Proof.preB q312 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q399 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q398 rfl
     have q401 := fun (q311 : Cash.L.D q314 6) => Cash.L.Product.conflict _ _ _ q399 _ _ _ (Cash.L.refute _ _ q397) (Cash.L.refute _ _ q397) q311 (@Eq.refl Bool true)
     have q402 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q10 q312)
     have q403 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q402 q383) q387
     have q404 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q403 q391) q395
     have q405 := @Cash.Proof.cLeaf ℝ q10 q313 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q406 := @Cash.Proof.normNeg ℝ _ (q312 ^ 32 :) q314 (Cash.Proof.leaf ⟨0, 1, 0⟩ q313) (Cash.Proof.powDouble _ _ _ _ q404 q399) q405
     have q407 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q281) q406 (@Cash.Proof.ajs ℝ _ q286 _)
     have q408 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q407 (And.left (And.right (Dial.pay q3)))
     have q409 := @Cash.Proof.cLeaf ℝ q10 q313 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q410 := @Cash.Proof.cLeaf ℝ q10 q285 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q411 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q313) q286 q314 (Cash.Proof.leaf ⟨0, 1, 0⟩ q285) Cash.Proof.z Cash.Proof.z Cash.Proof.z q409 q410 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q412 := @Cash.Proof.cLeaf ℝ q10 q285 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q413 := @Cash.Proof.both ℝ _ q314 (Cash.Proof.leaf ⟨0, 1, 0⟩ q285) (Cash.Proof.leaf ⟨0, 1, 0⟩ q313) q286 Cash.Proof.z Cash.Proof.z Cash.Proof.z q405 q412 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q414 := Cash.L.negD _ _ 6 q413 (Cash.L.negD _ _ 5 q411 (Cash.L.packD _ _ q408))
     have q415 := Cash.Proof.left0 _ _ _ _ _ q409 (@Cash.Proof.azl ℝ q10 q286)
     let q416 := Cash.Proof.pre (Cash.L.Lg q314) 1 Cash.Proof.eps
     have q417 := @Cash.Proof.cLeaf ℝ q10 q416 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q418 := Cash.Proof.left1 _ _ _ _ _ q417 (@Cash.Proof.azr ℝ q10 q294)
     let q419 := Cash.Proof.node q294 (Cash.Proof.leaf ⟨0, 1, 0⟩ q416)
     have q421 := fun (q310 : Cash.L.D q286 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q286) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q314) q415 q418 _ _ 5 _ q310
       (Cash.L.refute _ _ q401) q414 (@Cash.L.topD ℝ q10 q419) (@Eq.refl Bool true)
     have q422 := Cash.Proof.preB q281 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q423 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q422 rfl
     have q425 := fun (q308 : Cash.L.D q309 6) => Cash.L.Product.conflict _ _ _ q423 _ _ _ (Cash.L.refute _ _ q421) (Cash.L.refute _ _ q421) q308 (@Eq.refl Bool true)
     have q426 := Cash.Proof.preB q281 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q427 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q426 rfl
     have q429 := fun (q306 : Cash.L.D q307 6) => Cash.L.Product.conflict _ _ _ q427 _ _ _ (Cash.L.refute _ _ q425) (Cash.L.refute _ _ q425) q306 (@Eq.refl Bool true)
     have q430 := Cash.Proof.preB q281 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q431 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q430 rfl
     have q433 := fun (q304 : Cash.L.D q305 6) => Cash.L.Product.conflict _ _ _ q431 _ _ _ (Cash.L.refute _ _ q429) (Cash.L.refute _ _ q429) q304 (@Eq.refl Bool true)
     have q434 := Cash.Proof.preB q281 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q435 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q434 rfl
     have q437 := fun (q302 : Cash.L.D q303 6) => Cash.L.Product.conflict _ _ _ q435 _ _ _ (Cash.L.refute _ _ q433) (Cash.L.refute _ _ q421) q302 (@Eq.refl Bool true)
     have q438 := Cash.Proof.preB q281 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q439 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q438 rfl
     have q441 := fun (q301 : Cash.L.D q288 6) => Cash.L.Product.conflict _ _ _ q439 _ _ _ (Cash.L.refute _ _ q437) (Cash.L.refute _ _ q437) q301 (@Eq.refl Bool true)
     have q443 := fun (q300 : Cash.L.D q282 6) => Cash.L.Product.conflict _ _ _ q292 _ _ _ (Cash.L.refute _ _ q441) (Cash.L.refute _ _ q421) q300 rfl
     have q444 := @Cash.L.weaken ℝ _ q282 1 3 rfl (Cash.L.refute _ _ q443)
     have q445 := fun (q279 : Cash.L.D q290 3) => Cash.L.orClash _ _ _ _ q299 q444 q279
     have q446 := @Cash.L.unpackD ℝ q10 q290 Cash.Proof.Kind.eq (Cash.L.refute _ _ q445)
     have q447 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨307200000000, 0, 0⟩) (⟨0, 307200000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q289) (@Eq.refl Bool true)
     have q448 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨307200000000, 0, 0⟩) (⟨307200000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q283) (@Eq.refl Bool true)
     have q449 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨307200000000, 0, 0⟩) (⟨0, 307200000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q287) rfl
     let q450 := Cash.Proof.leaf ⟨307200000000, 0, 0⟩ q283
     let q451 := Cash.Proof.leaf ⟨0, 307200000000, 0⟩ q287
     have q452 := Cash.Proof.mulL _ _ _ _ _ _ q448 q449 (@Cash.Proof.aj ℝ q10 q450 q451)
     let q453 := Cash.Proof.leaf ⟨0, 307200000000, 0⟩ q289
     have q454 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q450 q451) q453
     have q455 := Cash.Proof.heqMul _ _ _ q446 (Cash.Proof.mulL _ _ _ _ _ _ q452 q447 q454)
     let q456 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q281 5000 Cash.Proof.eps)
     let q457 := Cash.Proof.pre q281 10000 Cash.Proof.eps
     let q458 := Cash.Proof.leaf ⟨1, 0, 0⟩ q457
     have q459 := Cash.Proof.preB q281 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q460 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q459 rfl
     let q461 := Cash.Proof.pre (Cash.L.Lg q456) 1 Cash.Proof.eps
     have q462 := @Cash.Proof.aLeaf ℝ q10 q461 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q463 := @Cash.Proof.cLeaf ℝ q10 q461 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q464 := Cash.Proof.pre (Cash.L.Lg q458) 1 Cash.Proof.eps
     let q465 := Cash.Proof.leaf ⟨1, 0, 0⟩ q464
     have q466 := Cash.Proof.left1 _ _ _ _ _ q463 (@Cash.Proof.azr ℝ q10 q465)
     have q467 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q456) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q458) q460 q462 q466
     have q468 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨600000000, 0, 0⟩) (⟨600000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q464) rfl
     have q469 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨600000000, 0, 0⟩) (⟨0, 1200000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q461) (@Eq.refl Bool true)
     let q470 := Cash.Proof.leaf ⟨600000000, 0, 0⟩ q464
     let q471 := Cash.Proof.leaf ⟨0, 1200000000, 0⟩ q461
     have q472 := Cash.Proof.mulL _ _ _ _ _ _ q468 q469 (@Cash.Proof.aj ℝ q10 q470 q471)
     have q473 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q467)) q472
     have q474 := Cash.Proof.hadd _ _ _ _ _ q455 q473 (@Cash.Proof.both ℝ _ _ q453 q470 q471 _ _ _ (@Cash.Proof.left0 ℝ _ q450 q451 q470 _ _ (@Cash.Proof.aj ℝ _ q450 q470) (@Cash.Proof.aj ℝ _ _ q451)) (@Cash.Proof.aj ℝ _ q453 q471)
       (@Cash.Proof.aj ℝ _ _ _))
     let q475 := Cash.Proof.node q450 q470
     let q476 := Cash.Proof.node q272 q475
     let q477 := Cash.Proof.node q451 q268
     have q478 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q272 q475) (@Cash.Proof.ajs ℝ q10 q268 q451) (@Cash.Proof.aj ℝ q10 q476 q477)
     let q479 := Cash.Proof.node q476 q477
     have q480 := @Cash.Proof.aj ℝ q10 q479 (Cash.Proof.leaf ⟨0, 4736708313815806762247080674, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q481 := Cash.Proof.node q453 q471
     let q482 := Cash.Proof.node q481 q250
     have q483 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q479 (Cash.Proof.leaf ⟨0, 4736708313815806762247080674, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q482
     have q484 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q478 q480) (@Cash.Proof.ajs ℝ q10 q250 q481) q483
     have q485 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q278 q474 q484
     let q486 := Cash.Proof.pre (Cash.L.Lg q320) 1 Cash.Proof.eps
     have q487 := @Cash.Proof.aLeaf ℝ q10 q486 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q488 := @Cash.Proof.cLeaf ℝ q10 q486 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q489 := Cash.Proof.pre (Cash.L.Lg q318) 1 Cash.Proof.eps
     let q490 := Cash.Proof.leaf ⟨1, 0, 0⟩ q489
     have q491 := Cash.Proof.left1 _ _ _ _ _ q488 (@Cash.Proof.azr ℝ q10 q490)
     have q492 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q320) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q318) q391 q487 q491
     have q493 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨24000000000000, 0, 0⟩) (⟨24000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q489) (@Eq.refl Bool true)
     have q494 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨24000000000000, 0, 0⟩) (⟨0, 48000000000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q486) (@Eq.refl Bool true)
     let q495 := Cash.Proof.leaf ⟨24000000000000, 0, 0⟩ q489
     let q496 := Cash.Proof.leaf ⟨0, 48000000000000, 0⟩ q486
     have q497 := Cash.Proof.mulL _ _ _ _ _ _ q493 q494 (@Cash.Proof.aj ℝ q10 q495 q496)
     have q498 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q492)) q497
     let q499 := Cash.Proof.node q496 q451
     have q500 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q451 q496) (@Cash.Proof.aj ℝ q10 q499 q268)
     let q501 := Cash.Proof.node q476 q495
     let q502 := Cash.Proof.node q499 q268
     have q503 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q476 q495) q500 (@Cash.Proof.aj ℝ q10 q501 q502)
     let q504 := Cash.Proof.node q501 q502
     have q505 := @Cash.Proof.aj ℝ q10 q504 (Cash.Proof.leaf ⟨0, 4736708313815806762247080674, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q506 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q504 (Cash.Proof.leaf ⟨0, 4736708313815806762247080674, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q482
     have q507 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q503 q505) q506
     have q508 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q485 q498 q507
     let q510 := Cash.Proof.pre q235 1 Cash.Proof.eps
     let q511 := Cash.Proof.leaf ⟨1, 0, 0⟩ q510
     let q512 := Cash.Proof.pre (Cash.L.Lg q511) 1 Cash.Proof.eps
     let q516 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q281 2500 Cash.Proof.eps)
     let q518 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q281 1250 Cash.Proof.eps)
     let q520 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q281 625 Cash.Proof.eps)
     let q522 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q281 624 Cash.Proof.eps)
     let q524 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q281 312 Cash.Proof.eps)
     let q526 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q281 156 Cash.Proof.eps)
     let q528 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q281 78 Cash.Proof.eps)
     let q530 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q281 39 Cash.Proof.eps)
     let q532 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q281 38 Cash.Proof.eps)
     have q533 := Cash.Proof.preB q281 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q534 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q533 rfl
     have q536 := fun (q531 : Cash.L.D q532 6) => Cash.L.Product.conflict _ _ _ q534 _ _ _ (Cash.L.refute _ _ q443) (Cash.L.refute _ _ q443) q531 (@Eq.refl Bool true)
     have q537 := Cash.Proof.preB q281 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q538 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q537 rfl
     have q540 := fun (q529 : Cash.L.D q530 6) => Cash.L.Product.conflict _ _ _ q538 _ _ _ (Cash.L.refute _ _ q536) (Cash.L.refute _ _ q421) q529 (@Eq.refl Bool true)
     have q541 := Cash.Proof.preB q281 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q542 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q541 rfl
     have q544 := fun (q527 : Cash.L.D q528 6) => Cash.L.Product.conflict _ _ _ q542 _ _ _ (Cash.L.refute _ _ q540) (Cash.L.refute _ _ q540) q527 (@Eq.refl Bool true)
     have q545 := Cash.Proof.preB q281 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q546 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q545 rfl
     have q548 := fun (q525 : Cash.L.D q526 6) => Cash.L.Product.conflict _ _ _ q546 _ _ _ (Cash.L.refute _ _ q544) (Cash.L.refute _ _ q544) q525 (@Eq.refl Bool true)
     have q549 := Cash.Proof.preB q281 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q550 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q549 rfl
     have q552 := fun (q523 : Cash.L.D q524 6) => Cash.L.Product.conflict _ _ _ q550 _ _ _ (Cash.L.refute _ _ q548) (Cash.L.refute _ _ q548) q523 (@Eq.refl Bool true)
     have q553 := Cash.Proof.preB q281 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q554 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q553 rfl
     have q556 := fun (q521 : Cash.L.D q522 6) => Cash.L.Product.conflict _ _ _ q554 _ _ _ (Cash.L.refute _ _ q552) (Cash.L.refute _ _ q552) q521 (@Eq.refl Bool true)
     have q557 := Cash.Proof.preB q281 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q558 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q557 rfl
     have q560 := fun (q519 : Cash.L.D q520 6) => Cash.L.Product.conflict _ _ _ q558 _ _ _ (Cash.L.refute _ _ q556) (Cash.L.refute _ _ q421) q519 (@Eq.refl Bool true)
     have q561 := Cash.Proof.preB q281 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q562 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q561 rfl
     have q564 := fun (q517 : Cash.L.D q518 6) => Cash.L.Product.conflict _ _ _ q562 _ _ _ (Cash.L.refute _ _ q560) (Cash.L.refute _ _ q560) q517 (@Eq.refl Bool true)
     have q565 := Cash.Proof.preB q281 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q566 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q565 rfl
     have q568 := fun (q515 : Cash.L.D q516 6) => Cash.L.Product.conflict _ _ _ q566 _ _ _ (Cash.L.refute _ _ q564) (Cash.L.refute _ _ q564) q515 (@Eq.refl Bool true)
     have q569 := Cash.Proof.preB q281 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q570 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q569 rfl
     have q572 := fun (q514 : Cash.L.D q456 6) => Cash.L.Product.conflict _ _ _ q570 _ _ _ (Cash.L.refute _ _ q568) (Cash.L.refute _ _ q568) q514 (@Eq.refl Bool true)
     have q574 := fun (q513 : Cash.L.D q458 6) => Cash.L.Product.conflict _ _ _ q460 _ _ _ (Cash.L.refute _ _ q572) (Cash.L.refute _ _ q572) q513 rfl
     have q575 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q10 q281)
     have q576 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q575 q423) q427
     have q577 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q576 q431) (@Cash.Proof.normAtom ℝ q10 q281) q435
     have q578 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q577 q439) (@Cash.Proof.normAtom ℝ q10 q281) q292
     have q579 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q578 q534) (@Cash.Proof.normAtom ℝ q10 q281) q538
     have q580 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q579 q542) q546
     have q581 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q580 q550) q554
     have q582 := Cash.Proof.powSucc _ _ _ _ _ q581 (@Cash.Proof.normAtom ℝ q10 q281) q558
     have q583 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q582 q562) q566
     have q584 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q583 q570) q460
     have q585 := @Cash.Proof.cLeaf ℝ q10 q457 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q586 := @Cash.Proof.normNeg ℝ _ (q281 ^ 10000 :) q458 (Cash.Proof.leaf ⟨0, 1, 0⟩ q457) q584 q585
     have q587 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q235) q586 (@Cash.Proof.ajs ℝ _ q511 _)
     have q588 := And.left (And.right (And.right (And.right (Dial.pay q3))))
     have q589 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q587 q588
     have q590 := @Cash.Proof.cLeaf ℝ q10 q457 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q591 := @Cash.Proof.cLeaf ℝ q10 q510 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q592 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q457) q511 q458 (Cash.Proof.leaf ⟨0, 1, 0⟩ q510) Cash.Proof.z Cash.Proof.z Cash.Proof.z q590 q591 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q593 := @Cash.Proof.cLeaf ℝ q10 q510 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q594 := @Cash.Proof.both ℝ _ q458 (Cash.Proof.leaf ⟨0, 1, 0⟩ q510) (Cash.Proof.leaf ⟨0, 1, 0⟩ q457) q511 Cash.Proof.z Cash.Proof.z Cash.Proof.z q585 q593 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q595 := Cash.L.negD _ _ 6 q594 (Cash.L.negD _ _ 5 q592 (Cash.L.packD _ _ q589))
     have q596 := Cash.Proof.left0 _ _ _ _ _ q590 (@Cash.Proof.azl ℝ q10 q511)
     have q597 := @Cash.Proof.cLeaf ℝ q10 q464 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q598 := Cash.Proof.leaf ⟨1, 0, 0⟩ q512
     have q599 := Cash.Proof.left0 _ _ _ _ _ q597 (@Cash.Proof.azl ℝ q10 q598)
     have q600 := @Cash.Proof.cLeaf ℝ q10 q464 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q601 := @Cash.Proof.cLeaf ℝ q10 q512 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q602 := Cash.Proof.both _ _ _ _ _ _ _ q600 q601 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q604 := fun (q509 : Cash.L.D (Cash.Proof.node q465 (Cash.Proof.leaf ⟨0, 1, 0⟩ q512)) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q511)
       (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q458) q596 q599 _ _ 5 2 (@Cash.L.topD ℝ q10 q511) (Cash.L.refute _ _ q574) q595 (Cash.L.negD _ _ _ q602 q509) (@Eq.refl Bool true)
     have q605 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q464) q598) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q602 (Cash.L.refute _ _ q604))
     have q606 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨600000000, 0, 0⟩) (⟨0, 600000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q464) rfl
     have q607 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨600000000, 0, 0⟩) (⟨600000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q512) rfl
     have q608 := Cash.Proof.mulL _ _ _ _ _ _ q606 q607 (@Cash.Proof.aj ℝ _ _ _)
     have q609 := Cash.Proof.hmul _ _ _ _ _ q605 (@Cash.Proof.hpos ℝ q10 (⟨600000000, 0, 0⟩) rfl) q608
     let q610 := Cash.Proof.pre (Cash.L.Lg q61) 1 Cash.Proof.eps
     have q611 := @Cash.Proof.aLeaf ℝ q10 q610 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q612 := @Cash.Proof.cLeaf ℝ q10 q610 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q613 := Cash.Proof.pre (Cash.L.Lg q58) 1 Cash.Proof.eps
     let q614 := Cash.Proof.leaf ⟨1, 0, 0⟩ q613
     have q615 := Cash.Proof.left1 _ _ _ _ _ q612 (@Cash.Proof.azr ℝ q10 q614)
     have q616 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q61) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q58) q30 q611 q615
     have q617 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q613) (@Eq.refl Bool true)
     have q618 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q10 q610) rfl
     let q619 := Cash.Proof.leaf ⟨4, 0, 0⟩ q613
     let q620 := Cash.Proof.leaf ⟨0, 8, 0⟩ q610
     have q621 := Cash.Proof.mulL _ _ _ _ _ _ q617 q618 (@Cash.Proof.aj ℝ q10 q619 q620)
     have q622 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q616)) q621
     have q623 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q609 q622 (@Cash.Proof.right0 ℝ _ q619 q620 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q619 _ _ (@Cash.Proof.aj ℝ _ _ q619) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q620))
     let q624 := Cash.Proof.pre (Cash.L.Lg q322) 1 Cash.Proof.eps
     have q625 := @Cash.Proof.aLeaf ℝ q10 q624 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q626 := @Cash.Proof.cLeaf ℝ q10 q624 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q627 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q486)
     have q628 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q322) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q320) q387 q625 (Cash.Proof.left1 _ _ _ _ _ q626 q627)
     have q629 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨48000000000000, 0, 0⟩) (⟨48000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q486) rfl
     have q630 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨48000000000000, 0, 0⟩) (⟨0, 96000000000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q624) (@Eq.refl Bool true)
     let q631 := Cash.Proof.leaf ⟨48000000000000, 0, 0⟩ q486
     let q632 := Cash.Proof.leaf ⟨0, 96000000000000, 0⟩ q624
     have q633 := Cash.Proof.mulL _ _ _ _ _ _ q629 q630 (@Cash.Proof.aj ℝ q10 q631 q632)
     have q634 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q628)) q633
     have q637 := fun (q635 : Cash.L.D q419 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q286) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q314) q415 q418 _ _ 5 _ (@Cash.L.topD ℝ q10 q286)
       (Cash.L.refute _ _ q401) q414 q635 rfl
     have q638 := @Cash.L.unpackD ℝ q10 q419 Cash.Proof.Kind.ge (Cash.L.refute _ _ q637)
     have q639 := @Cash.Proof.hpos ℝ q10 (⟨6000000000000, 0, 0⟩) rfl
     have q640 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6000000000000, 0, 0⟩) (⟨6000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q287) rfl
     have q641 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6000000000000, 0, 0⟩) (⟨0, 6000000000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q416) (@Eq.refl Bool true)
     let q642 := Cash.Proof.leaf ⟨6000000000000, 0, 0⟩ q287
     let q643 := Cash.Proof.leaf ⟨0, 6000000000000, 0⟩ q416
     have q644 := Cash.Proof.mulL _ _ _ _ _ _ q640 q641 (@Cash.Proof.aj ℝ q10 q642 q643)
     have q645 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q634 (Cash.Proof.hmul _ _ _ _ _ q638 q639 q644) (@Cash.Proof.right0 ℝ _ q642 q643 _ _ _ (@Cash.Proof.left0 ℝ _ q631 q632 q642 _ _ (@Cash.Proof.aj ℝ _ q631 q642)
       (@Cash.Proof.aj ℝ _ _ q632)) (@Cash.Proof.aj ℝ _ _ q643))
     let q646 := Cash.Proof.pre (Cash.L.Lg q530) 1 Cash.Proof.eps
     have q647 := @Cash.Proof.aLeaf ℝ q10 q646 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q648 := @Cash.Proof.cLeaf ℝ q10 q646 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q649 := Cash.Proof.pre (Cash.L.Lg q528) 1 Cash.Proof.eps
     let q650 := Cash.Proof.leaf ⟨1, 0, 0⟩ q649
     have q651 := Cash.Proof.left1 _ _ _ _ _ q648 (@Cash.Proof.azr ℝ q10 q650)
     have q652 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q530) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q528) q542 q647 q651
     have q653 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨76800000000, 0, 0⟩) (⟨76800000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q649) (@Eq.refl Bool true)
     have q654 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨76800000000, 0, 0⟩) (⟨0, 153600000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q646) (@Eq.refl Bool true)
     let q655 := Cash.Proof.leaf ⟨76800000000, 0, 0⟩ q649
     let q656 := Cash.Proof.leaf ⟨0, 153600000000, 0⟩ q646
     have q657 := Cash.Proof.mulL _ _ _ _ _ _ q653 q654 (@Cash.Proof.aj ℝ q10 q655 q656)
     have q658 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q652)) q657
     let q659 := Cash.Proof.node q631 q642
     let q660 := Cash.Proof.node q659 q655
     have q661 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q659 q655) (@Cash.Proof.aj ℝ q10 q660 q632)
     let q662 := Cash.Proof.node q660 q632
     have q663 := Cash.Proof.left0 _ _ _ _ _ q661 (@Cash.Proof.aj ℝ q10 q662 q643)
     have q664 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q662 q643) q656
     have q665 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q645 q658 (Cash.Proof.right0 _ _ _ _ _ q663 q664)
     let q666 := Cash.Proof.pre (Cash.L.Lg q113) 1 Cash.Proof.eps
     have q667 := @Cash.Proof.aLeaf ℝ q10 q666 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q668 := @Cash.Proof.cLeaf ℝ q10 q666 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q669 := Cash.Proof.pre (Cash.L.Lg q111) 1 Cash.Proof.eps
     let q670 := Cash.Proof.leaf ⟨1, 0, 0⟩ q669
     have q671 := Cash.Proof.left1 _ _ _ _ _ q668 (@Cash.Proof.azr ℝ q10 q670)
     have q672 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q113) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q111) q131 q667 q671
     let q673 := Cash.Proof.node q660 q670
     have q674 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q660 q670) (@Cash.Proof.aj ℝ q10 q673 q632)
     let q675 := Cash.Proof.node q673 q632
     have q676 := Cash.Proof.left0 _ _ _ _ _ q674 (@Cash.Proof.aj ℝ q10 q675 q643)
     let q677 := Cash.Proof.leaf ⟨0, 2, 0⟩ q666
     have q678 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q675 q643) (Cash.Proof.node q656 q677)
     have q679 := Cash.Proof.both _ _ _ _ _ _ _ q676 (@Cash.Proof.aj ℝ q10 q656 q677) q678
     have q680 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q665 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q672)) q679
     have q681 := @Cash.Proof.aLeaf ℝ q10 q361 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q682 := @Cash.Proof.cLeaf ℝ q10 q361 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q683 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q624)
     have q684 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q325) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q322) q383 q681 (Cash.Proof.left1 _ _ _ _ _ q682 q683)
     have q685 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨96000000000000, 0, 0⟩) (⟨96000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q624) rfl
     have q686 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨96000000000000, 0, 0⟩) (⟨0, 192000000000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q361) rfl
     let q687 := Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ q361
     have q688 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨96000000000000, 0, 0⟩ q624) q687
     have q689 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q684)) (Cash.Proof.mulL _ _ _ _ _ _ q685 q686 q688)
     let q690 := Inv.Scale.H q280
     let q691 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q690 9 Cash.Proof.eps)
     let q692 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q690 18 Cash.Proof.eps)
     have q693 := Cash.Proof.preB q690 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q694 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q693 rfl
     let q695 := Cash.Proof.pre (Cash.L.Lg q691) 1 Cash.Proof.eps
     have q696 := @Cash.Proof.aLeaf ℝ q10 q695 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q697 := @Cash.Proof.cLeaf ℝ q10 q695 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q698 := Cash.Proof.pre (Cash.L.Lg q692) 1 Cash.Proof.eps
     let q699 := Cash.Proof.leaf ⟨1, 0, 0⟩ q698
     have q700 := Cash.Proof.left1 _ _ _ _ _ q697 (@Cash.Proof.azr ℝ q10 q699)
     have q701 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q691) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q692) q694 q696 q700
     have q702 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3072, 0, 0⟩) (⟨3072, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q698) (@Eq.refl Bool true)
     have q703 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨3072, 0, 0⟩) (⟨0, 6144, 0⟩) (@Cash.Proof.epsR ℝ q10 q695) (@Eq.refl Bool true)
     let q704 := Cash.Proof.leaf ⟨3072, 0, 0⟩ q698
     let q705 := Cash.Proof.leaf ⟨0, 6144, 0⟩ q695
     have q706 := Cash.Proof.mulL _ _ _ _ _ _ q702 q703 (@Cash.Proof.aj ℝ q10 q704 q705)
     have q707 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q701)) q706
     let q708 := Cash.Proof.pre (Cash.L.Lg q524) 1 Cash.Proof.eps
     have q709 := @Cash.Proof.aLeaf ℝ q10 q708 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q710 := @Cash.Proof.cLeaf ℝ q10 q708 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q711 := Cash.Proof.pre (Cash.L.Lg q522) 1 Cash.Proof.eps
     let q712 := Cash.Proof.leaf ⟨1, 0, 0⟩ q711
     have q713 := Cash.Proof.left1 _ _ _ _ _ q710 (@Cash.Proof.azr ℝ q10 q712)
     have q714 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q524) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q522) q554 q709 q713
     have q715 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9600000000, 0, 0⟩) (⟨9600000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q711) (@Eq.refl Bool true)
     have q716 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨9600000000, 0, 0⟩) (⟨0, 19200000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q708) (@Eq.refl Bool true)
     let q717 := Cash.Proof.leaf ⟨9600000000, 0, 0⟩ q711
     let q718 := Cash.Proof.leaf ⟨0, 19200000000, 0⟩ q708
     have q719 := Cash.Proof.mulL _ _ _ _ _ _ q715 q716 (@Cash.Proof.aj ℝ q10 q717 q718)
     have q720 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q714)) q719
     have q721 := Cash.Proof.hadd _ _ _ _ _ q707 q720 (@Cash.Proof.both ℝ _ q704 q705 q717 q718 _ _ _ (@Cash.Proof.aj ℝ _ q704 q717) (@Cash.Proof.ajs ℝ _ q705 q718) (@Cash.Proof.aj ℝ _ _ _))
     have q722 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q689 q721 (@Cash.Proof.both ℝ _ _ q687 _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.right1 ℝ _ q718 q705 q687 _ _ (@Cash.Proof.ajs ℝ _ q687 q705) (@Cash.Proof.aj ℝ _ q718 _))
       (@Cash.Proof.aj ℝ _ _ _))
     have q723 := @Cash.Proof.cLeaf ℝ q10 q624 (⟨0, 96000000000000, 0⟩) (⟨96000000000000, 0, 0⟩) rfl
     let q724 := Cash.Proof.node q704 q717
     have q725 := Cash.Proof.right0 _ _ _ _ _ q723 (@Cash.Proof.azl ℝ q10 q724)
     have q726 := Cash.Proof.left1 _ _ _ _ _ q725 (@Cash.Proof.aj ℝ q10 q673 q724)
     let q727 := Cash.Proof.node q673 q724
     have q728 := Cash.Proof.left0 _ _ _ _ _ q726 (@Cash.Proof.aj ℝ q10 q727 q643)
     let q729 := Cash.Proof.node q705 q687
     let q730 := Cash.Proof.node q718 q656
     let q731 := Cash.Proof.node q677 q729
     have q732 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q656 q718) (@Cash.Proof.aj ℝ q10 q677 q729) (@Cash.Proof.aj ℝ q10 q730 q731)
     let q733 := Cash.Proof.node q730 q731
     have q734 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q727 q643) q733
     have q735 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q680 q722 (Cash.Proof.both _ _ _ _ _ _ _ q728 q732 q734)
     let q736 := Cash.Proof.node (Cash.Proof.leaf ⟨600000000, 0, 0⟩ q512) q619
     let q737 := Cash.Proof.node q736 q727
     have q738 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q736 q727) (@Cash.Proof.aj ℝ q10 q737 q643)
     let q739 := Cash.Proof.leaf ⟨0, 600000000, 0⟩ q464
     let q740 := Cash.Proof.node q737 q643
     have q741 := Cash.Proof.left1 _ _ _ _ _ q738 (@Cash.Proof.aj ℝ q10 q739 q740)
     let q742 := Cash.Proof.node q739 q740
     have q743 := Cash.Proof.right0 _ _ _ _ _ q741 (@Cash.Proof.aj ℝ q10 q742 q733)
     have q744 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q742 q733) q620
     have q745 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q623 q735 (Cash.Proof.left0 _ _ _ _ _ q743 q744)
     let q747 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q235 8 Cash.Proof.eps)
     let q748 := Cash.Proof.pre (Cash.L.Lg q747) 1 Cash.Proof.eps
     let q749 := Cash.Proof.leaf ⟨1, 0, 0⟩ q748
     let q750 := Cash.Proof.node (Cash.Proof.node q598 (Cash.Proof.leaf ⟨0, 1, 0⟩ q258)) q749
     have q751 := Cash.Proof.preB q235 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q752 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q751 rfl
     have q753 := @Cash.Proof.cLeaf ℝ q10 q748 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q754 := Cash.Proof.leaf ⟨1, 0, 0⟩ q258
     have q755 := Cash.Proof.left0 _ _ _ _ _ q601 (@Cash.Proof.azl ℝ q10 q754)
     have q756 := Cash.Proof.both _ _ _ _ _ _ _ q755 q753 (@Cash.Proof.azr ℝ q10 q754)
     have q757 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q747) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q511) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q254) q752
       (@Cash.Proof.ajs ℝ q10 q749 q598) q756
     let q761 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q235 4 Cash.Proof.eps)
     let q763 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q235 2 Cash.Proof.eps)
     have q766 := fun (q764 : Cash.L.D q511 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q511) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q458) q596 q599 _ _ 5 7 q764
       (Cash.L.refute _ _ q574) q595 (@Cash.L.negD ℝ _ _ _ 7 q602 (@Cash.L.topD ℝ _ _)) rfl
     have q767 := Cash.Proof.preB q235 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q768 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q767 rfl
     have q770 := fun (q762 : Cash.L.D q763 6) => Cash.L.Product.conflict _ _ _ q768 _ _ _ (Cash.L.refute _ _ q766) (Cash.L.refute _ _ q766) q762 (@Eq.refl Bool true)
     have q771 := Cash.Proof.preB q235 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q772 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q771 rfl
     have q774 := fun (q760 : Cash.L.D q761 6) => Cash.L.Product.conflict _ _ _ q772 _ _ _ (Cash.L.refute _ _ q770) (Cash.L.refute _ _ q770) q760 (@Eq.refl Bool true)
     have q775 := Cash.Proof.preB q235 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q776 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q775 rfl
     have q778 := fun (q759 : Cash.L.D q747 6) => Cash.L.Product.conflict _ _ _ q776 _ _ _ (Cash.L.refute _ _ q774) (Cash.L.refute _ _ q774) q759 (@Eq.refl Bool true)
     have q780 := fun (q758 : Cash.L.D q254 6) => Cash.L.Product.conflict _ _ _ q752 _ _ _ (Cash.L.refute _ _ q778) (Cash.L.refute _ _ q766) q758 rfl
     have q781 := @Cash.L.weaken ℝ _ q254 1 3 rfl (Cash.L.refute _ _ q780)
     have q782 := @Cash.Proof.cLeaf ℝ q10 q748 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q783 := @Cash.Proof.cLeaf ℝ q10 q512 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q784 := @Cash.Proof.cLeaf ℝ q10 q258 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q785 := @Cash.Proof.both ℝ _ q598 (Cash.Proof.leaf ⟨0, 1, 0⟩ q258) (Cash.Proof.leaf ⟨0, 1, 0⟩ q512) q754 Cash.Proof.z Cash.Proof.z Cash.Proof.z q783 q784 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q786 := Cash.Proof.both _ _ _ _ _ _ _ q785 q782 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q788 := fun (q746 : Cash.L.D q750 3) => Cash.L.orClash _ _ _ _ q757 q781 (Cash.L.negD _ _ _ q786 q746)
     have q789 := @Cash.L.unpackD ℝ q10 q750 Cash.Proof.Kind.eq (Cash.L.refute _ _ q788)
     have q790 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 61440000, 0⟩) (⟨0, 61440000, 0⟩) (@Cash.Proof.epsR ℝ q10 q748) rfl
     have q791 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 61440000, 0⟩) (⟨0, 61440000, 0⟩) (@Cash.Proof.epsR ℝ q10 q512) rfl
     have q792 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 61440000, 0⟩) (⟨61440000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q258) rfl
     let q793 := Cash.Proof.leaf ⟨0, 61440000, 0⟩ q512
     let q794 := Cash.Proof.leaf ⟨61440000, 0, 0⟩ q258
     have q795 := Cash.Proof.mulL _ _ _ _ _ _ q791 q792 (@Cash.Proof.aj ℝ q10 q793 q794)
     let q796 := Cash.Proof.leaf ⟨0, 61440000, 0⟩ q748
     have q797 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q793 q794) q796
     have q798 := Cash.Proof.heqMul _ _ _ q789 (Cash.Proof.mulL _ _ _ _ _ _ q795 q790 q797)
     let q800 := Cash.Proof.pre (Cash.L.Lg q140) 1 Cash.Proof.eps
     let q801 := Cash.Proof.leaf ⟨1, 0, 0⟩ q800
     have q803 := fun (q799 : Cash.L.D q801 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q140) (@Cash.L.linkOne ℝ q10 Cash.L.Rules.realLaw) q142 (@Cash.Proof.azr ℝ q10 q801) _ 1 5 _
       (@Cash.L.topD ℝ q10 q140) q143 q150 q799 rfl
     have q804 := @Cash.L.unpackD ℝ q10 q801 Cash.Proof.Kind.ge (Cash.L.refute _ _ q803)
     have q805 := Cash.Proof.hadd _ _ _ _ _ q798 q804 (@Cash.Proof.left0 ℝ _ _ q796 q801 _ _ (@Cash.Proof.aj ℝ _ _ q801) (@Cash.Proof.aj ℝ _ _ q796))
     let q806 := Cash.Proof.pre (Cash.L.Lg q316) 1 Cash.Proof.eps
     have q807 := @Cash.Proof.aLeaf ℝ q10 q806 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q808 := @Cash.Proof.cLeaf ℝ q10 q806 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q809 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q416)
     have q810 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q316) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q314) q399 q807 (Cash.Proof.left1 _ _ _ _ _ q808 q809)
     have q811 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6000000000000, 0, 0⟩) (⟨6000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q416) rfl
     have q812 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨6000000000000, 0, 0⟩) (⟨0, 12000000000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q806) (@Eq.refl Bool true)
     let q813 := Cash.Proof.leaf ⟨6000000000000, 0, 0⟩ q416
     let q814 := Cash.Proof.leaf ⟨0, 12000000000000, 0⟩ q806
     have q815 := Cash.Proof.mulL _ _ _ _ _ _ q811 q812 (@Cash.Proof.aj ℝ q10 q813 q814)
     have q816 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q810)) q815
     have q817 := Cash.L.linkGiven _ _ _ q39 (@Cash.Proof.normAtom ℝ _ _)
     let q818 := Cash.Proof.pre (Cash.L.Lg q54) 1 Cash.Proof.eps
     have q819 := @Cash.Proof.aLeaf ℝ q10 q818 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q820 := @Cash.Proof.cLeaf ℝ q10 q818 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q821 := Real.log q20
     let q822 := Cash.Proof.pre q821 1 Cash.Proof.eps
     let q823 := Cash.Proof.leaf ⟨1, 0, 0⟩ q822
     have q824 := Cash.Proof.left1 _ _ _ _ _ q820 (@Cash.Proof.azr ℝ q10 q823)
     have q825 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q54) q817 q38 q819 q824
     have q826 := Cash.Proof.hadd _ _ _ _ _ q816 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q825)) (@Cash.Proof.both ℝ _ q813 q814 q823 _ _ _ _ (@Cash.Proof.aj ℝ _ q813 q823) (@Cash.Proof.ajs ℝ _ q814 _) (@Cash.Proof.aj ℝ _ _ _))
     let q828 := Nat.card (Stage.Lane t.toStage)
     let q829 : ℝ := Cash.Proof.pre (Nat.cast q828) 1 Cash.Proof.eps
     let q830 := Cash.Proof.leaf ⟨1, 0, 0⟩ q829
     let q831 := Cash.Proof.pre (Cash.L.Lg q830) 1 Cash.Proof.eps
     let q832 := Cash.Proof.leaf ⟨1, 0, 0⟩ q831
     have q834 := Cash.Proof.preR (Real.log 2) _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q829)
     let q835 : ℝ := Nat.cast q3.k
     have q836 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q835 _ _ _ 1 q834) (@Eq.refl Bool true)
     let q838 := Cash.Proof.pre q835 1 (Cash.Proof.pre (Real.log 2) 1 q829)
     let q839 := Cash.Proof.leaf ⟨1, 0, 0⟩ q838
     let q841 := Cash.Proof.leaf ⟨1, 0, 0⟩ q106
     let q843 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 1 q838)
     let q845 := Cash.Proof.leaf ⟨1, 0, 0⟩ q100
     have q848 := @Cash.Proof.epsL ℝ q10 (Cash.Proof.pre (Real.log 2) 1 Cash.Proof.eps)
     have q849 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q835 _ _ _ 1 q848) rfl
     have q850 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q835) (@Cash.Proof.normAtom ℝ q10 (Real.log 2)) q849
     have q851 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 (Nat.cast q828)) q850 q836
     have q852 := Cash.Proof.preL q8 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q838)
     have q853 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q852 rfl
     have q854 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q8) q851 q853
     have q855 := @Cash.Proof.cLeaf ℝ q10 q100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q856 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q6) q855
     have q857 := @Cash.Proof.aj ℝ q10 q843 (Cash.Proof.leaf ⟨0, 1, 0⟩ q100)
     have q858 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q854 q856 q857) log
     have q859 := @Cash.Proof.cLeaf ℝ q10 q100 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q860 := Cash.Proof.left1 _ _ _ _ _ q859 (@Cash.Proof.azr ℝ q10 q843)
     let q861 := Cash.Proof.pre (Cash.L.Lg q845) 1 Cash.Proof.eps
     have q862 := @Cash.Proof.cLeaf ℝ q10 q861 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q863 := Cash.Proof.pre (Cash.L.Lg q843) 1 Cash.Proof.eps
     let q864 := Cash.Proof.leaf ⟨1, 0, 0⟩ q863
     have q865 := Cash.Proof.left0 _ _ _ _ _ q862 (@Cash.Proof.azl ℝ q10 q864)
     have q866 := @Cash.Proof.cLeaf ℝ q10 q861 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q867 := @Cash.Proof.cLeaf ℝ q10 q863 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q868 := Cash.Proof.both _ _ _ _ _ _ _ q866 q867 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     let q869 := Cash.Proof.leaf ⟨1, 0, 0⟩ q861
     let q870 := Cash.Proof.leaf ⟨0, 1, 0⟩ q863
     let q871 := Cash.Proof.node q869 q870
     have q881 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 (Nat.cast q828)) q41 (@Cash.Proof.azr ℝ q10 q830)
     have q882 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q881 (@Cash.Rules.natNonneg ℝ q10 q828)
     have q884 := @Cash.Proof.cLeaf ℝ q10 q829 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q885 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 (Nat.cast q828)) q884
     have q886 := @Cash.Proof.ajs ℝ q10 q61 (Cash.Proof.leaf ⟨0, 1, 0⟩ q829)
     have q887 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q26 q28) q885 q886
     have q888 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q887 (lanes t)
     have q889 := @Cash.Proof.cLeaf ℝ q10 q829 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q890 := @Cash.Proof.cLeaf ℝ q10 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q891 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q829) q61 q830 (Cash.Proof.leaf ⟨0, 1, 0⟩ q60) Cash.Proof.z Cash.Proof.z Cash.Proof.z q889 q890 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q892 := @Cash.Proof.cLeaf ℝ q10 q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q893 := @Cash.Proof.left1 ℝ _ q830 (Cash.Proof.leaf ⟨0, 1, 0⟩ q60) q61 Cash.Proof.z q830 q892 (@Cash.Proof.azr ℝ q10 q830)
     have q894 := @Cash.Proof.cLeaf ℝ q10 q610 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q895 := Cash.Proof.left1 _ _ _ _ _ q894 (@Cash.Proof.azr ℝ q10 q832)
     have q898 := @Cash.Proof.cLeaf ℝ q10 q831 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q899 := Cash.Proof.both _ _ _ _ _ _ _ q898 q894 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     let q900 := Cash.Proof.leaf ⟨0, 1, 0⟩ q831
     let q901 := Cash.Proof.leaf ⟨1, 0, 0⟩ q610
     let q903 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q235 625 Cash.Proof.eps)
     let q904 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q235 1250 Cash.Proof.eps)
     have q905 := Cash.Proof.preB q235 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q906 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q905 rfl
     let q907 := Cash.Proof.pre (Cash.L.Lg q903) 1 Cash.Proof.eps
     have q908 := @Cash.Proof.aLeaf ℝ q10 q907 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q909 := @Cash.Proof.cLeaf ℝ q10 q907 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q910 := Cash.Proof.pre (Cash.L.Lg q904) 1 Cash.Proof.eps
     let q911 := Cash.Proof.leaf ⟨1, 0, 0⟩ q910
     have q912 := Cash.Proof.left1 _ _ _ _ _ q909 (@Cash.Proof.azr ℝ q10 q911)
     have q913 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q903) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q904) q906 q908 q912
     have q914 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨480000, 0, 0⟩) (⟨480000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q910) (@Eq.refl Bool true)
     have q915 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨480000, 0, 0⟩) (⟨0, 960000, 0⟩) (@Cash.Proof.epsR ℝ q10 q907) (@Eq.refl Bool true)
     let q916 := Cash.Proof.leaf ⟨480000, 0, 0⟩ q910
     let q917 := Cash.Proof.leaf ⟨0, 960000, 0⟩ q907
     have q918 := Cash.Proof.mulL _ _ _ _ _ _ q914 q915 (@Cash.Proof.aj ℝ q10 q916 q917)
     have q919 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q913)) q918
     let q921 := Cash.Proof.node q813 q823
     let q922 := Cash.Proof.node q921 q916
     have q923 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q921 q916) (@Cash.Proof.aj ℝ q10 q922 q900)
     let q924 := Cash.Proof.leaf ⟨0, 2, 0⟩ q818
     let q925 := Cash.Proof.node q814 q901
     have q926 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q814 q901) (@Cash.Proof.aj ℝ q10 q924 q925)
     let q927 := Cash.Proof.node q924 q925
     have q928 := Cash.Proof.right0 _ _ _ _ _ q926 (@Cash.Proof.aj ℝ q10 q927 q917)
     have q929 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q922 q900) (Cash.Proof.node q927 q917)
     let q931 := Cash.Proof.node q794 q922
     have q932 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q794 q922) (@Cash.Proof.aj ℝ q10 q793 q931)
     let q933 := Cash.Proof.node q793 q931
     let q934 := Cash.Proof.node q801 q900
     have q935 := Cash.Proof.both _ _ _ _ _ _ _ q932 (@Cash.Proof.aj ℝ q10 q801 q900) (@Cash.Proof.aj ℝ q10 q933 q934)
     let q936 := Cash.Proof.node q917 q796
     have q937 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q796 q917) (@Cash.Proof.aj ℝ q10 q927 q936)
     have q938 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q933 q934) (Cash.Proof.node q927 q936)
     have q940 := @Cash.Proof.cLeaf ℝ q10 q416 (⟨0, 6000000000000, 0⟩) (⟨6000000000000, 0, 0⟩) rfl
     have q941 := @Cash.Proof.right0 ℝ _ q813 q823 q643 Cash.Proof.z q823 q940 (@Cash.Proof.azl ℝ q10 q823)
     let q942 := Cash.Proof.node q823 q916
     have q943 := @Cash.Proof.right0 ℝ _ q921 q916 q643 q823 q942 q941 (@Cash.Proof.aj ℝ q10 q823 q916)
     have q944 := Cash.Proof.right1 _ _ _ _ _ q943 (@Cash.Proof.aj ℝ q10 q794 q942)
     have q945 := @Cash.Proof.aLeaf ℝ q10 q512 (⟨600000000, 0, 0⟩) (⟨0, 61440000, 0⟩) (⟨538560000, 0, 0⟩) rfl
     let q946 := Cash.Proof.leaf ⟨538560000, 0, 0⟩ q512
     have q947 := Cash.Proof.left0 _ _ _ _ _ q945 (@Cash.Proof.aj ℝ q10 q946 q619)
     let q948 := Cash.Proof.node q946 q619
     have q949 := Cash.Proof.left0 _ _ _ _ _ q947 (@Cash.Proof.aj ℝ q10 q948 q727)
     let q950 := Cash.Proof.node q948 q727
     let q951 := Cash.Proof.node q794 q942
     have q952 := Cash.Proof.both _ _ _ _ _ _ _ q949 q944 (@Cash.Proof.aj ℝ q10 q950 q951)
     let q953 := Cash.Proof.node q950 q951
     have q954 := Cash.Proof.left1 _ _ _ _ _ q952 (@Cash.Proof.aj ℝ q10 q739 q953)
     let q955 := Cash.Proof.node q718 q801
     let q956 := Cash.Proof.node q900 q656
     have q957 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q718 q801) (@Cash.Proof.ajs ℝ q10 q656 q900) (@Cash.Proof.aj ℝ q10 q955 q956)
     let q958 := Cash.Proof.node q955 q956
     have q959 := Cash.Proof.left0 _ _ _ _ _ q957 (@Cash.Proof.aj ℝ q10 q958 q731)
     have q960 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q739 q953) (Cash.Proof.node q958 q731)
     have q961 := @Cash.Proof.aLeaf ℝ q10 q610 (⟨0, 8, 0⟩) (⟨1, 0, 0⟩) (⟨0, 7, 0⟩) rfl
     let q962 := Cash.Proof.leaf ⟨0, 7, 0⟩ q610
     have q963 := Cash.Proof.right1 _ _ _ _ _ q961 (@Cash.Proof.aj ℝ q10 q814 q962)
     let q964 := Cash.Proof.node q814 q962
     have q965 := Cash.Proof.right1 _ _ _ _ _ q963 (@Cash.Proof.aj ℝ q10 q924 q964)
     have q966 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q924 q964) q936
     have q967 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q954 q959 q960) (Cash.Proof.right0 _ _ _ _ _ q965 q966) (@Cash.Proof.aj ℝ _ _ _)
     have q969 := @Cash.Proof.cLeaf ℝ q10 q464 (⟨600000000, 0, 0⟩) (⟨0, 600000000, 0⟩) rfl
     have q970 := @Cash.Proof.left1 ℝ _ q450 q470 q739 Cash.Proof.z q450 q969 (@Cash.Proof.azr ℝ q10 q450)
     have q971 := @Cash.Proof.left1 ℝ _ q272 q475 q739 q450 (Cash.Proof.node q272 q450) q970 (@Cash.Proof.aj ℝ q10 q272 q450)
     have q972 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q272 q450) q495
     have q973 := @Cash.Proof.cLeaf ℝ q10 q486 (⟨0, 48000000000000, 0⟩) (⟨48000000000000, 0, 0⟩) rfl
     have q974 := @Cash.Proof.aLeaf ℝ q10 q287 (⟨0, 307200000000, 0⟩) (⟨6000000000000, 0, 0⟩) (⟨5692800000000, 0, 0⟩) rfl
     let q975 := Cash.Proof.leaf ⟨5692800000000, 0, 0⟩ q287
     have q976 := Cash.Proof.both _ _ _ _ _ _ _ q973 q974 (@Cash.Proof.azl ℝ q10 q975)
     have q977 := Cash.Proof.right0 _ _ _ _ _ q976 (@Cash.Proof.aj ℝ q10 q975 q655)
     let q978 := Cash.Proof.node q975 q655
     have q979 := Cash.Proof.right0 _ _ _ _ _ q977 (@Cash.Proof.aj ℝ q10 q978 q670)
     let q980 := Cash.Proof.node q978 q670
     have q981 := Cash.Proof.right0 _ _ _ _ _ q979 (@Cash.Proof.aj ℝ q10 q980 q724)
     let q982 := Cash.Proof.node q980 q724
     have q983 := Cash.Proof.right1 _ _ _ _ _ q981 (@Cash.Proof.aj ℝ q10 q948 q982)
     have q984 := @Cash.Proof.cLeaf ℝ q10 q258 (⟨0, 61440000, 0⟩) (⟨61440000, 0, 0⟩) rfl
     have q985 := @Cash.Proof.right0 ℝ _ q794 q942 q268 Cash.Proof.z q942 q984 (@Cash.Proof.azl ℝ q10 q942)
     have q986 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q948 q982) q942
     have q987 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q971 q972) (Cash.Proof.both _ _ _ _ _ _ _ q983 q985 q986) (@Cash.Proof.aj ℝ _ _ _)
     have q988 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨0, 4736708313815806762247080674, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q801
     let q989 := Cash.Proof.node q801 (Cash.Proof.leaf ⟨0, 4736708313815806762247080674, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q990 := Cash.Proof.right1 _ _ _ _ _ q988 (@Cash.Proof.aj ℝ q10 q718 q989)
     let q991 := Cash.Proof.node q718 q989
     have q992 := Cash.Proof.right0 _ _ _ _ _ q990 (@Cash.Proof.aj ℝ q10 q991 q956)
     have q993 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q991 q956) q731
     have q994 := Cash.Proof.both _ _ _ _ _ _ _ q987 (Cash.Proof.right0 _ _ _ _ _ q992 q993) (@Cash.Proof.aj ℝ _ _ _)
     let q995 := Cash.Proof.node q471 q814
     have q996 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q471 q814) (@Cash.Proof.aj ℝ q10 q995 q962)
     let q997 := Cash.Proof.node q453 q924
     let q998 := Cash.Proof.node q995 q962
     have q999 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q453 q924) q996 (@Cash.Proof.aj ℝ q10 q997 q998)
     let q1000 := Cash.Proof.node q796 q250
     have q1001 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q250 q796) (@Cash.Proof.aj ℝ q10 q917 q1000)
     have q1002 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q997 q998) (Cash.Proof.node q917 q1000)
     have q1003 := Cash.Proof.both _ _ _ _ _ _ _ q994 (Cash.Proof.both _ _ _ _ _ _ _ q999 q1001 q1002) (@Cash.Proof.aj ℝ _ _ _)
     let q1005 := Cash.Proof.pre (Cash.L.Lg q526) 1 Cash.Proof.eps
     have q1006 := @Cash.Proof.aLeaf ℝ q10 q1005 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1007 := @Cash.Proof.cLeaf ℝ q10 q1005 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1008 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q708)
     have q1009 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q526) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q524) q550 q1006 (Cash.Proof.left1 _ _ _ _ _ q1007 q1008)
     have q1010 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨19200000000, 0, 0⟩) (⟨19200000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q708) rfl
     have q1011 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨19200000000, 0, 0⟩) (⟨0, 38400000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q1005) (@Eq.refl Bool true)
     let q1012 := Cash.Proof.leaf ⟨19200000000, 0, 0⟩ q708
     let q1013 := Cash.Proof.leaf ⟨0, 38400000000, 0⟩ q1005
     have q1014 := Cash.Proof.mulL _ _ _ _ _ _ q1010 q1011 (@Cash.Proof.aj ℝ q10 q1012 q1013)
     have q1015 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1009)) q1014
     let q1027 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q690 2500 Cash.Proof.eps)
     have q1028 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1027
     let q1029 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q690 5000 Cash.Proof.eps)
     have q1030 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1029
     have q1031 := Cash.Proof.preB q690 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q1032 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1031 rfl
     let q1033 := Cash.Proof.pre (Cash.L.Lg q1027) 1 Cash.Proof.eps
     have q1034 := @Cash.Proof.aLeaf ℝ q10 q1033 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1035 := @Cash.Proof.cLeaf ℝ q10 q1033 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1036 := Cash.Proof.pre (Cash.L.Lg q1029) 1 Cash.Proof.eps
     let q1037 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1036
     have q1038 := Cash.Proof.left1 _ _ _ _ _ q1035 (@Cash.Proof.azr ℝ q10 q1037)
     have q1039 := Cash.L.sqLinked _ _ _ _ _ _ q1028 q1030 q1032 q1034 q1038
     have q1040 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1036) (@Eq.refl Bool true)
     have q1041 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨12, 0, 0⟩) (⟨0, 24, 0⟩) (@Cash.Proof.epsR ℝ q10 q1033) (@Eq.refl Bool true)
     let q1042 := Cash.Proof.leaf ⟨0, 24, 0⟩ q1033
     have q1043 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨12, 0, 0⟩ q1036) q1042
     have q1044 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1039)) (Cash.Proof.mulL _ _ _ _ _ _ q1040 q1041 q1043)
     let q1050 := Cash.Proof.pre (Cash.L.Lg q117) 1 Cash.Proof.eps
     have q1051 := @Cash.Proof.aLeaf ℝ q10 q1050 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1052 := @Cash.Proof.cLeaf ℝ q10 q1050 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1053 := Cash.Proof.pre (Cash.L.Lg q115) 1 Cash.Proof.eps
     let q1054 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1053
     have q1055 := Cash.Proof.left1 _ _ _ _ _ q1052 (@Cash.Proof.azr ℝ q10 q1054)
     have q1056 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q117) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q115) q123 q1051 q1055
     have q1057 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1053) (@Eq.refl Bool true)
     have q1058 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q10 q1050) (@Eq.refl Bool true)
     let q1059 := Cash.Proof.leaf ⟨2, 0, 0⟩ q1053
     let q1060 := Cash.Proof.leaf ⟨0, 4, 0⟩ q1050
     have q1061 := Cash.Proof.mulL _ _ _ _ _ _ q1057 q1058 (@Cash.Proof.aj ℝ q10 q1059 q1060)
     have q1062 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1056)) q1061
     have q1064 := @Cash.Proof.hpos ℝ q10 (⟨50000000, 0, 34657358⟩) rfl
     have q1065 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
     have q1066 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q1067 := Cash.L.log2Lower _ _ q221 (Cash.Proof.left0 _ _ _ _ _ q1065 q1066)
     have q1068 := Cash.Proof.both _ _ _ _ _ _ _ q1065 q369 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1069 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q1070 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q226 rfl
     have q1071 := Cash.Proof.mulL _ _ _ _ _ _ q1069 q1070 (@Cash.Proof.aj ℝ _ _ _)
     have q1072 := Cash.L.posScaleD _ _ _ 2 q1064 q1071 (Cash.L.negD _ _ 1 q1068 (Cash.L.packD _ _ q1067))
     have q1073 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
     have q1074 := Cash.Proof.both _ _ _ _ _ _ _ q144 q1073 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1075 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q1074 q1072)
     have q1076 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨164161802878553231741728102744320303, 0, 892849999999⟩) (⟨0, 164161802878553231741728102744320303, 892849999999⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q1077 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨164161802878553231741728102744320303, 0, 892849999999⟩) (⟨4736708382152062762247062817, 0, 17856⟩) q226 rfl
     have q1078 := Cash.Proof.mulL _ _ _ _ _ _ q1076 q1077 (@Cash.Proof.aj ℝ _ _ _)
     let q1080 := Cash.Proof.leaf ⟨0, 1, 0⟩ q184
     let q1081 := Cash.Proof.leaf ⟨2, 0, 0⟩ q98
     let q1082 := Cash.Proof.pre (Cash.L.Lg q1081) 1 Cash.Proof.eps
     let q1083 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1082
     let q1084 := Cash.Proof.node (Cash.Proof.node q869 q1080) q1083
     have q1085 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1081
     have q1086 := @Cash.Proof.cLeaf ℝ q10 q1082 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1087 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ q185 q869 _ q185 q862 (@Cash.Proof.azl ℝ _ q185)) q1086 (@Cash.Proof.azr ℝ q10 q185)
     have q1088 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q1085 (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q845) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q176) q165 (@Cash.Proof.ajs ℝ q10 q1083 q869) q1087
     have q1089 := @Cash.Proof.cLeaf ℝ q10 q1082 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1090 := @Cash.Proof.cLeaf ℝ q10 q184 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1091 := Cash.Proof.both _ _ _ _ _ _ _ q866 q1090 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1092 := Cash.Proof.both _ _ _ _ _ _ _ q1091 q1089 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1096 := @Cash.Proof.aLeaf ℝ q10 q1036 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1097 := Cash.Proof.pre q690 10000 Cash.Proof.eps
     let q1098 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1097
     have q1099 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1098
     have q1100 := Cash.Proof.preB q690 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q1101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1100 rfl
     have q1102 := @Cash.Proof.cLeaf ℝ q10 q1036 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1103 := Cash.Proof.pre (Cash.L.Lg q1098) 1 Cash.Proof.eps
     let q1104 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1103
     have q1105 := Cash.Proof.left0 _ _ _ _ _ q1102 (@Cash.Proof.azl ℝ q10 q1104)
     have q1106 := Cash.L.sqLinked _ _ _ _ _ _ q1030 q1099 q1101 q1096 q1105
     have q1107 := @Cash.Proof.cLeaf ℝ q10 q1103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1108 := Cash.Proof.both _ _ _ _ _ _ _ q1102 q1107 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1109 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1036) rfl
     have q1110 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q1103) rfl
     let q1111 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1103
     have q1112 := Cash.Proof.mulL _ _ _ _ _ _ q1109 q1110 (@Cash.Proof.aj ℝ q10 q1037 q1111)
     have q1113 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl) q1112 (Cash.L.negD _ _ 4 q1108 (Cash.L.packD _ _ q1106))
     have q1114 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q1037 q1111) Cash.Proof.Kind.eq q1113
     have q1115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 12, 0⟩) (⟨0, 12, 0⟩) (@Cash.Proof.epsR ℝ q10 q1036) rfl
     have q1116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 12, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1103) rfl
     let q1117 := Cash.Proof.leaf ⟨0, 12, 0⟩ q1036
     let q1118 := Cash.Proof.leaf ⟨6, 0, 0⟩ q1103
     have q1119 := Cash.Proof.mulL _ _ _ _ _ _ q1115 q1116 (@Cash.Proof.aj ℝ q10 q1117 q1118)
     let q1120 := Cash.Proof.node q1080 q1118
     have q1121 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q1080 q1118) (@Cash.Proof.aj ℝ q10 q1117 q1120)
     let q1122 := Cash.Proof.node q1117 q1120
     have q1123 := Cash.Proof.left1 _ _ _ _ _ q1121 (@Cash.Proof.aj ℝ q10 q869 q1122)
     have q1124 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q869 q1122) q1083
     have q1126 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 164161802878553231741728102744320303, 892849999999⟩ Cash.Proof.eps) q869
     have q1127 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨4736708382152062762247062817, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1120
     let q1128 := Cash.Proof.node (Cash.Proof.leaf ⟨4736708382152062762247062817, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1120
     have q1129 := Cash.Proof.right1 _ _ _ _ _ q1127 (@Cash.Proof.aj ℝ q10 q1117 q1128)
     let q1130 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 164161802878553231741728102744320303, 892849999999⟩ Cash.Proof.eps) q869
     let q1131 := Cash.Proof.node q1117 q1128
     have q1132 := Cash.Proof.both _ _ _ _ _ _ _ q1126 q1129 (@Cash.Proof.aj ℝ q10 q1130 q1131)
     have q1133 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q1130 q1131) q1083
     have q1135 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨0, 164161802878553231741728102744320303, 892849999999⟩ Cash.Proof.eps)
     let q1136 := Cash.Proof.node q864 q1059
     let q1137 := Cash.Proof.node q1136 q1128
     have q1138 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q1136 q1128) (@Cash.Proof.aj ℝ q10 q1117 q1137)
     let q1139 := Cash.Proof.node q1117 q1137
     have q1140 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 164161802878553231741728102744320303, 892849999999⟩ Cash.Proof.eps) q1139
     have q1141 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q862 q1135) q1138 q1140
     have q1142 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 164161802878553231741728102744320303, 892849999999⟩ Cash.Proof.eps) q1139) (Cash.Proof.node q1060 q1083)
     have q1143 := Cash.Proof.both _ _ _ _ _ _ _ q1141 (@Cash.Proof.aj ℝ q10 q1060 q1083) q1142
     have q1145 := @Cash.Proof.cLeaf ℝ q10 q184 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1146 := @Cash.Proof.right0 ℝ _ q1080 q1118 q185 Cash.Proof.z q1118 q1145 (@Cash.Proof.azl ℝ q10 q1118)
     have q1147 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨4736708382152062762247062817, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1118
     let q1148 := Cash.Proof.node (Cash.Proof.leaf ⟨4736708382152062762247062817, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1118
     have q1149 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1146 q1147) (@Cash.Proof.aj ℝ q10 q1136 q1148)
     have q1150 := @Cash.Proof.cLeaf ℝ q10 q1036 (⟨12, 0, 0⟩) (⟨0, 12, 0⟩) rfl
     have q1151 := @Cash.Proof.left1 ℝ _ q1012 (Cash.Proof.leaf ⟨12, 0, 0⟩ q1036) q1117 Cash.Proof.z q1012 q1150 (@Cash.Proof.azr ℝ q10 q1012)
     let q1152 := Cash.Proof.node q1136 q1148
     have q1153 := Cash.Proof.both _ _ _ _ _ _ _ q1151 q1149 (@Cash.Proof.aj ℝ q10 q1012 q1152)
     let q1154 := Cash.Proof.node q1012 q1152
     have q1155 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 164161802878553231741728102744320303, 892849999999⟩ Cash.Proof.eps) q1154
     let q1156 := Cash.Proof.node q1013 q1083
     have q1157 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q1013 q1083) (@Cash.Proof.aj ℝ q10 q1042 q1156)
     let q1158 := Cash.Proof.node q189 q1060
     let q1159 := Cash.Proof.node q1042 q1156
     have q1160 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q189 q1060) q1157 (@Cash.Proof.aj ℝ q10 q1158 q1159)
     have q1161 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 164161802878553231741728102744320303, 892849999999⟩ Cash.Proof.eps) q1154) (Cash.Proof.node q1158 q1159)
     have q1162 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1153 q1155) q1160 q1161
     let q1164 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q690 19 Cash.Proof.eps)
     have q1165 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1164
     let q1166 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q690 38 Cash.Proof.eps)
     have q1167 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1166
     have q1168 := Cash.Proof.preB q690 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q1169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1168 rfl
     let q1170 := Cash.Proof.pre (Cash.L.Lg q1164) 1 Cash.Proof.eps
     have q1171 := @Cash.Proof.aLeaf ℝ q10 q1170 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1172 := @Cash.Proof.cLeaf ℝ q10 q1170 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1173 := Cash.Proof.pre (Cash.L.Lg q1166) 1 Cash.Proof.eps
     let q1174 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1173
     have q1175 := Cash.Proof.left1 _ _ _ _ _ q1172 (@Cash.Proof.azr ℝ q10 q1174)
     have q1176 := Cash.L.sqLinked _ _ _ _ _ _ q1165 q1167 q1169 q1171 q1175
     have q1177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1536, 0, 0⟩) (⟨1536, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1173) (@Eq.refl Bool true)
     have q1178 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1536, 0, 0⟩) (⟨0, 3072, 0⟩) (@Cash.Proof.epsR ℝ q10 q1170) (@Eq.refl Bool true)
     let q1179 := Cash.Proof.leaf ⟨1536, 0, 0⟩ q1173
     let q1180 := Cash.Proof.leaf ⟨0, 3072, 0⟩ q1170
     have q1181 := Cash.Proof.mulL _ _ _ _ _ _ q1177 q1178 (@Cash.Proof.aj ℝ q10 q1179 q1180)
     have q1182 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1176)) q1181
     let q1184 := Cash.Proof.pre q835 1 (Cash.Proof.pre (Real.log 2) 1 Cash.Proof.eps)
     let q1185 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1184
     let q1186 := Cash.Proof.pre (Cash.L.Lg q1185) 1 Cash.Proof.eps
     let q1187 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1186
     let q1188 := Cash.Proof.pre (Cash.L.Lg q839) 1 Cash.Proof.eps
     let q1189 := Cash.Proof.leaf ⟨0, 1, 0⟩ q1188
     let q1190 := Cash.Proof.node q1187 (Cash.Proof.node q832 q1189)
     have q1191 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1185
     have q1192 := @Cash.Proof.cLeaf ℝ q10 q1186 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1193 := @Cash.Proof.cLeaf ℝ q10 q831 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q1194 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1188
     have q1195 := Cash.Proof.left0 _ _ _ _ _ q1193 (@Cash.Proof.azl ℝ q10 q1194)
     have q1196 := Cash.Proof.both _ _ _ _ _ _ _ q1192 q1195 (@Cash.Proof.azl ℝ q10 q1194)
     have q1197 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q830) q1191 (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q839) q836 (@Cash.Proof.ajs ℝ q10 q832 q1187) q1196
     have q1199 := @Cash.Proof.cLeaf ℝ q10 q1186 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1200 := @Cash.Proof.cLeaf ℝ q10 q1188 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1201 := @Cash.Proof.both ℝ _ q832 q1189 q900 q1194 Cash.Proof.z Cash.Proof.z Cash.Proof.z q898 q1200 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     let q1202 := Cash.Proof.leaf ⟨0, 1, 0⟩ q1186
     have q1203 := @Cash.Proof.both ℝ _ q1187 (Cash.Proof.node q832 q1189) q1202 (Cash.Proof.node q900 q1194) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1199 q1201 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     let q1207 := Cash.Proof.node q1179 q832
     have q1208 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q1179 q832) (@Cash.Proof.aj ℝ q10 q1207 q1180)
     let q1209 := Cash.Proof.node q1207 q1180
     have q1210 := Cash.Proof.right0 _ _ _ _ _ q1208 (@Cash.Proof.aj ℝ q10 q1209 q1189)
     have q1211 := @Cash.Proof.aj ℝ q10 q1187 (Cash.Proof.node q1209 q1189)
     let q1214 := Cash.Proof.pre q690 1 Cash.Proof.eps
     let q1215 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1214
     let q1216 := Cash.Proof.pre (Cash.L.Lg q1215) 1 Cash.Proof.eps
     let q1217 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1216
     let q1218 := Cash.Proof.node (Cash.Proof.node q699 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1170)) q1217
     have q1219 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1215
     have q1220 := Cash.Proof.preB q690 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q1221 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1220 rfl
     have q1222 := @Cash.Proof.cLeaf ℝ q10 q1216 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1223 := @Cash.Proof.cLeaf ℝ q10 q698 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q1224 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1170
     have q1225 := Cash.Proof.left0 _ _ _ _ _ q1223 (@Cash.Proof.azl ℝ q10 q1224)
     have q1226 := Cash.Proof.both _ _ _ _ _ _ _ q1225 q1222 (@Cash.Proof.azr ℝ q10 q1224)
     have q1227 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q692) q1219 q1165 q1221 (@Cash.Proof.aj ℝ q10 q699 q1217) q1226
     let q1232 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q690 8 Cash.Proof.eps)
     let q1234 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q690 4 Cash.Proof.eps)
     let q1236 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q690 2 Cash.Proof.eps)
     let q1239 : ℝ := Cash.Proof.pre (Nat.cast q3.n) 1 Cash.Proof.eps
     let q1240 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1239
     have q1241 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1240
     let q1243 := Cash.Proof.pre q235 10000 Cash.Proof.eps
     let q1244 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1243
     let q1246 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q235 5000 Cash.Proof.eps)
     let q1248 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q235 2500 Cash.Proof.eps)
     let q1252 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q235 624 Cash.Proof.eps)
     let q1254 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q235 312 Cash.Proof.eps)
     let q1256 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q235 156 Cash.Proof.eps)
     let q1260 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q235 38 Cash.Proof.eps)
     let q1262 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q235 19 Cash.Proof.eps)
     have q1265 := fun (q1263 : Cash.L.D q255 6) => Cash.L.Product.conflict _ _ _ q257 _ _ _ (Cash.L.refute _ _ q780) (Cash.L.refute _ _ q780) q1263 rfl
     have q1266 := Cash.Proof.preB q235 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q1267 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1266 rfl
     have q1269 := fun (q1261 : Cash.L.D q1262 6) => Cash.L.Product.conflict _ _ _ q1267 _ _ _ (Cash.L.refute _ _ q1265) (Cash.L.refute _ _ q766) q1261 (@Eq.refl Bool true)
     have q1270 := Cash.Proof.preB q235 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q1271 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1270 rfl
     have q1273 := fun (q1259 : Cash.L.D q1260 6) => Cash.L.Product.conflict _ _ _ q1271 _ _ _ (Cash.L.refute _ _ q1269) (Cash.L.refute _ _ q1269) q1259 (@Eq.refl Bool true)
     have q1274 := Cash.Proof.preB q235 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q1275 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1274 rfl
     have q1277 := fun (q1258 : Cash.L.D q236 6) => Cash.L.Product.conflict _ _ _ q1275 _ _ _ (Cash.L.refute _ _ q1273) (Cash.L.refute _ _ q766) q1258 (@Eq.refl Bool true)
     have q1279 := fun (q1257 : Cash.L.D q237 6) => Cash.L.Product.conflict _ _ _ q239 _ _ _ (Cash.L.refute _ _ q1277) (Cash.L.refute _ _ q1277) q1257 rfl
     have q1280 := Cash.Proof.preB q235 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q1281 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1280 rfl
     have q1283 := fun (q1255 : Cash.L.D q1256 6) => Cash.L.Product.conflict _ _ _ q1281 _ _ _ (Cash.L.refute _ _ q1279) (Cash.L.refute _ _ q1279) q1255 (@Eq.refl Bool true)
     have q1284 := Cash.Proof.preB q235 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q1285 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1284 rfl
     have q1287 := fun (q1253 : Cash.L.D q1254 6) => Cash.L.Product.conflict _ _ _ q1285 _ _ _ (Cash.L.refute _ _ q1283) (Cash.L.refute _ _ q1283) q1253 (@Eq.refl Bool true)
     have q1288 := Cash.Proof.preB q235 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q1289 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1288 rfl
     have q1291 := fun (q1251 : Cash.L.D q1252 6) => Cash.L.Product.conflict _ _ _ q1289 _ _ _ (Cash.L.refute _ _ q1287) (Cash.L.refute _ _ q1287) q1251 (@Eq.refl Bool true)
     have q1292 := Cash.Proof.preB q235 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q1293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1292 rfl
     have q1295 := fun (q1250 : Cash.L.D q903 6) => Cash.L.Product.conflict _ _ _ q1293 _ _ _ (Cash.L.refute _ _ q1291) (Cash.L.refute _ _ q766) q1250 (@Eq.refl Bool true)
     have q1297 := fun (q1249 : Cash.L.D q904 6) => Cash.L.Product.conflict _ _ _ q906 _ _ _ (Cash.L.refute _ _ q1295) (Cash.L.refute _ _ q1295) q1249 rfl
     have q1298 := Cash.Proof.preB q235 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q1299 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1298 rfl
     have q1301 := fun (q1247 : Cash.L.D q1248 6) => Cash.L.Product.conflict _ _ _ q1299 _ _ _ (Cash.L.refute _ _ q1297) (Cash.L.refute _ _ q1297) q1247 (@Eq.refl Bool true)
     have q1302 := Cash.Proof.preB q235 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q1303 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1302 rfl
     have q1305 := fun (q1245 : Cash.L.D q1246 6) => Cash.L.Product.conflict _ _ _ q1303 _ _ _ (Cash.L.refute _ _ q1301) (Cash.L.refute _ _ q1301) q1245 (@Eq.refl Bool true)
     have q1306 := Cash.Proof.preB q235 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q1307 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1306 rfl
     have q1309 := fun (q1242 : Cash.L.D q1244 6) => Cash.L.Product.conflict _ _ _ q1307 _ _ _ (Cash.L.refute _ _ q1305) (Cash.L.refute _ _ q1305) q1242 (@Eq.refl Bool true)
     have q1310 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q10 q235)
     have q1311 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1310 q768) q772
     have q1312 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1311 q776) (@Cash.Proof.normAtom ℝ q10 q235) q752
     have q1313 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1312 q257) (@Cash.Proof.normAtom ℝ q10 q235) q1267
     have q1314 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1313 q1271) (@Cash.Proof.normAtom ℝ q10 q235) q1275
     have q1315 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1314 q239) q1281
     have q1316 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1315 q1285) q1289
     have q1317 := Cash.Proof.powSucc _ _ _ _ _ q1316 (@Cash.Proof.normAtom ℝ q10 q235) q1293
     have q1318 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1317 q906) q1299
     have q1319 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1318 q1303) q1307
     have q1320 := @Cash.Proof.cLeaf ℝ q10 q1243 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1321 := @Cash.Proof.normNeg ℝ _ (q235 ^ 10000 :) q1244 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1243) q1319 q1320
     have q1322 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 (Nat.cast q3.n)) q1321 (@Cash.Proof.ajs ℝ _ q1240 _)
     have q1323 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q1322 (And.left q78)
     have q1324 := @Cash.Proof.cLeaf ℝ q10 q1243 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1325 := @Cash.Proof.cLeaf ℝ q10 q1239 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1326 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q1243) q1240 q1244 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1239) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1324 q1325 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1327 := @Cash.Proof.cLeaf ℝ q10 q1239 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1328 := @Cash.Proof.both ℝ _ q1244 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1239) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1243) q1240 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1320 q1327 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1329 := Cash.L.negD _ _ 6 q1328 (Cash.L.negD _ _ 5 q1326 (Cash.L.packD _ _ q1323))
     have q1330 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1244
     have q1331 := Cash.Proof.left0 _ _ _ _ _ q1324 (@Cash.Proof.azl ℝ q10 q1240)
     let q1332 := Cash.Proof.pre (Cash.L.Lg q1244) 1 Cash.Proof.eps
     have q1333 := @Cash.Proof.cLeaf ℝ q10 q1332 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q1334 := Cash.Proof.pre (Cash.L.Lg q1240) 1 Cash.Proof.eps
     let q1335 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1334
     have q1336 := Cash.Proof.left0 _ _ _ _ _ q1333 (@Cash.Proof.azl ℝ q10 q1335)
     have q1337 := @Cash.Proof.cLeaf ℝ q10 q1332 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1338 := @Cash.Proof.cLeaf ℝ q10 q1334 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1339 := Cash.Proof.both _ _ _ _ _ _ _ q1337 q1338 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     let q1340 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1332
     let q1341 := Cash.Proof.leaf ⟨0, 1, 0⟩ q1334
     let q1342 := Cash.Proof.node q1340 q1341
     have q1343 := Cash.L.negD _ _ _ q1339 (@Cash.L.topD ℝ q10 q1342)
     have q1345 := fun (q1238 : Cash.L.D q1240 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q1241 q1330 q1331 q1336 _ _ 5 7 q1238 (Cash.L.refute _ _ q1309) q1329 q1343 (@Eq.refl Bool true)
     have q1346 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q690 _ q1215 _ _ (@Cash.Proof.normAtom ℝ _ q690) (@Cash.Proof.normNeg ℝ _ _ q1240 _ (@Cash.Proof.normAtom ℝ q10 (Nat.cast q3.n)) q1325)
       (@Cash.Proof.ajs ℝ _ q1215 _)) (And.left (And.right q78))
     have q1347 := @Cash.Proof.cLeaf ℝ q10 q1214 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1348 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q1239) q1215 q1240 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1214) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1327 q1347 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1349 := @Cash.Proof.cLeaf ℝ q10 q1214 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1350 := @Cash.Proof.both ℝ _ q1240 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1214) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1239) q1215 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1325 q1349 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1351 := Cash.L.negD _ _ 6 q1350 (Cash.L.negD _ _ 5 q1348 (Cash.L.packD _ _ q1346))
     have q1352 := Cash.Proof.left0 _ _ _ _ _ q1327 (@Cash.Proof.azl ℝ q10 q1215)
     have q1353 := Cash.Proof.left1 _ _ _ _ _ q1338 (@Cash.Proof.azr ℝ q10 q1217)
     let q1354 := Cash.Proof.node q1217 q1341
     have q1356 := fun (q1237 : Cash.L.D q1215 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q1219 q1241 q1352 q1353 _ _ 5 _ q1237 (Cash.L.refute _ _ q1345) q1351 (@Cash.L.topD ℝ q10 q1354) (@Eq.refl Bool true)
     have q1357 := Cash.Proof.preB q690 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q1358 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1357 rfl
     have q1360 := fun (q1235 : Cash.L.D q1236 6) => Cash.L.Product.conflict _ _ _ q1358 _ _ _ (Cash.L.refute _ _ q1356) (Cash.L.refute _ _ q1356) q1235 (@Eq.refl Bool true)
     have q1361 := Cash.Proof.preB q690 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q1362 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1361 rfl
     have q1364 := fun (q1233 : Cash.L.D q1234 6) => Cash.L.Product.conflict _ _ _ q1362 _ _ _ (Cash.L.refute _ _ q1360) (Cash.L.refute _ _ q1360) q1233 (@Eq.refl Bool true)
     have q1365 := Cash.Proof.preB q690 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q1366 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1365 rfl
     have q1368 := fun (q1231 : Cash.L.D q1232 6) => Cash.L.Product.conflict _ _ _ q1366 _ _ _ (Cash.L.refute _ _ q1364) (Cash.L.refute _ _ q1364) q1231 (@Eq.refl Bool true)
     have q1369 := Cash.Proof.preB q690 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q1370 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1369 rfl
     have q1372 := fun (q1230 : Cash.L.D q691 6) => Cash.L.Product.conflict _ _ _ q1370 _ _ _ (Cash.L.refute _ _ q1368) (Cash.L.refute _ _ q1356) q1230 (@Eq.refl Bool true)
     have q1374 := fun (q1229 : Cash.L.D q692 6) => Cash.L.Product.conflict _ _ _ q694 _ _ _ (Cash.L.refute _ _ q1372) (Cash.L.refute _ _ q1372) q1229 rfl
     have q1376 := fun (q1228 : Cash.L.D q1164 6) => Cash.L.Product.conflict _ _ _ q1221 _ _ _ (Cash.L.refute _ _ q1374) (Cash.L.refute _ _ q1356) q1228 rfl
     have q1377 := @Cash.L.weaken ℝ _ q1164 1 3 rfl (Cash.L.refute _ _ q1376)
     have q1378 := @Cash.Proof.cLeaf ℝ q10 q1216 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1379 := @Cash.Proof.cLeaf ℝ q10 q698 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1380 := @Cash.Proof.cLeaf ℝ q10 q1170 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1381 := @Cash.Proof.both ℝ _ q699 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1170) (Cash.Proof.leaf ⟨0, 1, 0⟩ q698) q1224 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1379 q1380 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1382 := Cash.Proof.both _ _ _ _ _ _ _ q1381 q1378 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1384 := fun (q1213 : Cash.L.D q1218 3) => Cash.L.orClash _ _ _ _ q1227 q1377 (Cash.L.negD _ _ _ q1382 q1213)
     have q1385 := @Cash.L.unpackD ℝ q10 q1218 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1384)
     have q1386 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3072, 0⟩) (⟨0, 3072, 0⟩) (@Cash.Proof.epsR ℝ q10 q1216) rfl
     have q1387 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3072, 0⟩) (⟨0, 3072, 0⟩) (@Cash.Proof.epsR ℝ q10 q698) rfl
     have q1388 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 3072, 0⟩) (⟨3072, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1170) rfl
     let q1389 := Cash.Proof.leaf ⟨0, 3072, 0⟩ q698
     let q1390 := Cash.Proof.leaf ⟨3072, 0, 0⟩ q1170
     have q1391 := Cash.Proof.mulL _ _ _ _ _ _ q1387 q1388 (@Cash.Proof.aj ℝ q10 q1389 q1390)
     let q1392 := Cash.Proof.leaf ⟨0, 3072, 0⟩ q1216
     have q1393 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q1389 q1390) q1392
     have q1394 := Cash.Proof.heqMul _ _ _ q1385 (Cash.Proof.mulL _ _ _ _ _ _ q1391 q1386 q1393)
     let q1396 := Cash.Proof.pre (Cash.L.Lg q532) 1 Cash.Proof.eps
     let q1397 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1396
     let q1398 := Cash.Proof.node (Cash.Proof.node q294 (Cash.Proof.leaf ⟨0, 1, 0⟩ q646)) q1397
     have q1399 := @Cash.Proof.cLeaf ℝ q10 q1396 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q1400 := Cash.Proof.leaf ⟨1, 0, 0⟩ q646
     have q1401 := Cash.Proof.left0 _ _ _ _ _ q296 (@Cash.Proof.azl ℝ q10 q1400)
     have q1402 := Cash.Proof.both _ _ _ _ _ _ _ q1401 q1399 (@Cash.Proof.azr ℝ q10 q1400)
     have q1403 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q532) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q286) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q530) q538
       (@Cash.Proof.ajs ℝ q10 q1397 q294) q1402
     have q1404 := @Cash.L.weaken ℝ _ q530 1 3 rfl (Cash.L.refute _ _ q540)
     have q1405 := @Cash.Proof.cLeaf ℝ q10 q1396 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1406 := @Cash.Proof.cLeaf ℝ q10 q287 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1407 := @Cash.Proof.cLeaf ℝ q10 q646 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1408 := @Cash.Proof.both ℝ _ q294 (Cash.Proof.leaf ⟨0, 1, 0⟩ q646) (Cash.Proof.leaf ⟨0, 1, 0⟩ q287) q1400 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1406 q1407 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1409 := Cash.Proof.both _ _ _ _ _ _ _ q1408 q1405 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1411 := fun (q1395 : Cash.L.D q1398 3) => Cash.L.orClash _ _ _ _ q1403 q1404 (Cash.L.negD _ _ _ q1409 q1395)
     have q1412 := @Cash.L.unpackD ℝ q10 q1398 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1411)
     have q1413 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 153600000000, 0⟩) (⟨0, 153600000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q1396) rfl
     have q1414 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 153600000000, 0⟩) (⟨0, 153600000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q287) rfl
     have q1415 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 153600000000, 0⟩) (⟨153600000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q646) rfl
     let q1416 := Cash.Proof.leaf ⟨0, 153600000000, 0⟩ q287
     let q1417 := Cash.Proof.leaf ⟨153600000000, 0, 0⟩ q646
     have q1418 := Cash.Proof.mulL _ _ _ _ _ _ q1414 q1415 (@Cash.Proof.aj ℝ q10 q1416 q1417)
     let q1419 := Cash.Proof.leaf ⟨0, 153600000000, 0⟩ q1396
     have q1420 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q1416 q1417) q1419
     have q1421 := Cash.Proof.heqMul _ _ _ q1412 (Cash.Proof.mulL _ _ _ _ _ _ q1418 q1413 q1420)
     have q1422 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1248
     have q1423 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1246
     let q1424 := Cash.Proof.pre (Cash.L.Lg q1248) 1 Cash.Proof.eps
     have q1425 := @Cash.Proof.aLeaf ℝ q10 q1424 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1426 := @Cash.Proof.cLeaf ℝ q10 q1424 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1427 := Cash.Proof.pre (Cash.L.Lg q1246) 1 Cash.Proof.eps
     let q1428 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1427
     have q1429 := Cash.Proof.left1 _ _ _ _ _ q1426 (@Cash.Proof.azr ℝ q10 q1428)
     have q1430 := Cash.L.sqLinked _ _ _ _ _ _ q1422 q1423 q1303 q1425 q1429
     have q1431 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨120000, 0, 0⟩) (⟨120000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1427) (@Eq.refl Bool true)
     have q1432 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨120000, 0, 0⟩) (⟨0, 240000, 0⟩) (@Cash.Proof.epsR ℝ q10 q1424) (@Eq.refl Bool true)
     let q1433 := Cash.Proof.leaf ⟨120000, 0, 0⟩ q1427
     let q1434 := Cash.Proof.leaf ⟨0, 240000, 0⟩ q1424
     have q1435 := Cash.Proof.mulL _ _ _ _ _ _ q1431 q1432 (@Cash.Proof.aj ℝ q10 q1433 q1434)
     have q1436 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1430)) q1435
     have q1437 := Cash.Proof.hadd _ _ _ _ _ q1421 q1436 (@Cash.Proof.both ℝ _ _ q1419 q1433 q1434 _ _ _ (@Cash.Proof.left1 ℝ _ q1416 q1417 q1433 _ _ (@Cash.Proof.aj ℝ _ q1417 q1433) (@Cash.Proof.aj ℝ _ q1416 _))
       (@Cash.Proof.aj ℝ _ q1419 q1434) (@Cash.Proof.aj ℝ _ _ _))
     have q1438 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q1394 q1437 (@Cash.Proof.both ℝ _ _ q1392 _ _ _ _ _ (@Cash.Proof.both ℝ _ q1389 q1390 q1416 _ _ _ _ (@Cash.Proof.ajs ℝ _ q1389 q1416) (@Cash.Proof.aj ℝ _ q1390 _)
       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.right0 ℝ _ q1419 q1434 q1392 _ _ (@Cash.Proof.aj ℝ _ q1392 q1419) (@Cash.Proof.aj ℝ _ _ q1434)) (@Cash.Proof.aj ℝ _ _ _))
     have q1439 := @Cash.Proof.cLeaf ℝ q10 q1170 (⟨0, 3072, 0⟩) (⟨3072, 0, 0⟩) rfl
     let q1440 := Cash.Proof.node q1417 q1433
     have q1441 := Cash.Proof.right0 _ _ _ _ _ q1439 (@Cash.Proof.azl ℝ q10 q1440)
     have q1442 := Cash.Proof.left1 _ _ _ _ _ q1441 (@Cash.Proof.aj ℝ q10 q1207 q1440)
     let q1443 := Cash.Proof.node q1207 q1440
     have q1444 := Cash.Proof.left0 _ _ _ _ _ q1442 (@Cash.Proof.aj ℝ q10 q1443 q1189)
     let q1445 := Cash.Proof.node q1416 q1389
     let q1446 := Cash.Proof.node q1445 q1187
     let q1447 := Cash.Proof.node q1443 q1189
     have q1448 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q1187 q1445) q1444 (@Cash.Proof.aj ℝ q10 q1446 q1447)
     have q1449 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q1446 q1447) (Cash.Proof.node (Cash.Proof.node q1392 q1419) q1434)
     have q1451 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 164161802878553231741728102744320303, 892849999999⟩ Cash.Proof.eps) q1446
     let q1452 := Cash.Proof.node q1154 q1443
     have q1453 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q1154 q1443) (@Cash.Proof.aj ℝ q10 q1452 q1189)
     let q1454 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 164161802878553231741728102744320303, 892849999999⟩ Cash.Proof.eps) q1446
     let q1455 := Cash.Proof.node q1452 q1189
     have q1456 := Cash.Proof.both _ _ _ _ _ _ _ q1451 q1453 (@Cash.Proof.aj ℝ q10 q1454 q1455)
     let q1457 := Cash.Proof.node q1392 q189
     let q1458 := Cash.Proof.node q1060 q1419
     have q1459 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q189 q1392) (@Cash.Proof.aj ℝ q10 q1060 q1419) (@Cash.Proof.aj ℝ q10 q1457 q1458)
     let q1460 := Cash.Proof.node q1434 q1042
     have q1461 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q1042 q1434) (@Cash.Proof.aj ℝ q10 q1460 q1156)
     let q1462 := Cash.Proof.node q1457 q1458
     let q1463 := Cash.Proof.node q1460 q1156
     have q1464 := Cash.Proof.both _ _ _ _ _ _ _ q1459 q1461 (@Cash.Proof.aj ℝ q10 q1462 q1463)
     have q1465 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q1454 q1455) (Cash.Proof.node q1462 q1463)
     have q1467 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1236
     have q1468 := @Cash.Proof.aLeaf ℝ q10 q1216 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1469 := @Cash.Proof.cLeaf ℝ q10 q1216 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1470 := Cash.Proof.pre (Cash.L.Lg q1236) 1 Cash.Proof.eps
     let q1471 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1470
     have q1472 := Cash.Proof.left1 _ _ _ _ _ q1469 (@Cash.Proof.azr ℝ q10 q1471)
     have q1473 := Cash.L.sqLinked _ _ _ _ _ _ q1219 q1467 q1358 q1468 q1472
     have q1474 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨24576, 0, 0⟩) (⟨24576, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1470) (@Eq.refl Bool true)
     have q1475 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨24576, 0, 0⟩) (⟨0, 49152, 0⟩) (@Cash.Proof.epsR ℝ q10 q1216) rfl
     let q1476 := Cash.Proof.leaf ⟨24576, 0, 0⟩ q1470
     let q1477 := Cash.Proof.leaf ⟨0, 49152, 0⟩ q1216
     have q1478 := Cash.Proof.mulL _ _ _ _ _ _ q1474 q1475 (@Cash.Proof.aj ℝ q10 q1476 q1477)
     have q1479 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1473)) q1478
     let q1481 := Cash.Proof.leaf ⟨2, 0, 0⟩ q11
     let q1482 := Cash.Proof.pre (Cash.L.Lg q1481) 1 Cash.Proof.eps
     let q1483 := Cash.Proof.leaf ⟨0, 1, 0⟩ q1482
     let q1484 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q14) q1483
     have q1485 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1481
     have q1486 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q14
     have q1487 := @Cash.Proof.cLeaf ℝ q10 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1488 := Cash.Proof.both _ _ _ _ _ _ _ q222 q1487 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     let q1489 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1482
     have q1490 := Cash.Proof.left0 _ _ _ _ _ q1488 (@Cash.Proof.azl ℝ q10 q1489)
     have q1491 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q221 (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q12) q1485 q162 q1486 q1490
     have q1492 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q11) rfl
     have q1499 := @Cash.Proof.aLeaf ℝ q10 q1427 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1500 := @Cash.Proof.cLeaf ℝ q10 q1427 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1501 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1427) q1340 (Cash.Proof.leaf ⟨2, 0, 0⟩ q1427) Cash.Proof.z q1340 q1500 (@Cash.Proof.azl ℝ q10 q1340)
     have q1502 := Cash.L.sqLinked _ _ _ _ _ _ q1423 q1330 q1307 q1499 q1501
     have q1503 := Cash.Proof.both _ _ _ _ _ _ _ q1500 q1337 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1504 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1427) rfl
     have q1505 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q1332) rfl
     let q1506 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1332
     have q1507 := Cash.Proof.mulL _ _ _ _ _ _ q1504 q1505 (@Cash.Proof.aj ℝ q10 q1428 q1506)
     have q1508 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl) q1507 (Cash.L.negD _ _ 4 q1503 (Cash.L.packD _ _ q1502))
     have q1509 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q1428 q1506) Cash.Proof.Kind.eq q1508
     have q1510 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 120000, 0⟩) (⟨0, 120000, 0⟩) (@Cash.Proof.epsR ℝ q10 q1427) rfl
     have q1511 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 120000, 0⟩) (⟨60000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1332) rfl
     let q1512 := Cash.Proof.leaf ⟨0, 120000, 0⟩ q1427
     let q1513 := Cash.Proof.leaf ⟨60000, 0, 0⟩ q1332
     have q1514 := Cash.Proof.mulL _ _ _ _ _ _ q1510 q1511 (@Cash.Proof.aj ℝ q10 q1512 q1513)
     let q1516 := Cash.Proof.pre (Real.log q7) 1 Cash.Proof.eps
     let q1517 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1516
     let q1518 := Cash.Proof.node (Cash.Proof.node q1054 (Cash.Proof.leaf ⟨0, 1, 0⟩ q666)) q1517
     have q1519 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q10 q7) (@Cash.Proof.normAtom ℝ q10 (Real.log q7))
     have q1520 := @Cash.Proof.cLeaf ℝ q10 q1516 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1521 := @Cash.Proof.cLeaf ℝ q10 q1053 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q1522 := Cash.Proof.leaf ⟨1, 0, 0⟩ q666
     have q1523 := Cash.Proof.left0 _ _ _ _ _ q1521 (@Cash.Proof.azl ℝ q10 q1522)
     have q1524 := Cash.Proof.both _ _ _ _ _ _ _ q1523 q1520 (@Cash.Proof.azr ℝ q10 q1522)
     have q1525 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q115) q1519 (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q113) q127 (@Cash.Proof.aj ℝ q10 q1054 q1517) q1524
     have q1526 := @Cash.L.weaken ℝ _ q113 1 3 rfl (Cash.L.refute _ _ q129)
     have q1527 := @Cash.Proof.cLeaf ℝ q10 q1516 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1528 := @Cash.Proof.cLeaf ℝ q10 q1053 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1529 := @Cash.Proof.cLeaf ℝ q10 q666 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1530 := @Cash.Proof.both ℝ _ q1054 (Cash.Proof.leaf ⟨0, 1, 0⟩ q666) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1053) q1522 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1528 q1529 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1531 := Cash.Proof.both _ _ _ _ _ _ _ q1530 q1527 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1533 := fun (q1515 : Cash.L.D q1518 3) => Cash.L.orClash _ _ _ _ q1525 q1526 (Cash.L.negD _ _ _ q1531 q1515)
     have q1534 := @Cash.L.unpackD ℝ q10 q1518 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1533)
     have q1535 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q10 q1516) (@Eq.refl Bool true)
     have q1536 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q10 q1053) rfl
     have q1537 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q666) (@Eq.refl Bool true)
     let q1538 := Cash.Proof.leaf ⟨0, 2, 0⟩ q1053
     let q1539 := Cash.Proof.leaf ⟨2, 0, 0⟩ q666
     have q1540 := Cash.Proof.mulL _ _ _ _ _ _ q1536 q1537 (@Cash.Proof.aj ℝ q10 q1538 q1539)
     let q1541 := Cash.Proof.leaf ⟨0, 2, 0⟩ q1516
     have q1542 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q1538 q1539) q1541
     have q1543 := Cash.Proof.heqMul _ _ _ q1534 (Cash.Proof.mulL _ _ _ _ _ _ q1540 q1535 q1542)
     have q1544 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1509 q1514) q1543 (@Cash.Proof.right0 ℝ _ _ q1541 _ _ _ (@Cash.Proof.both ℝ _ q1512 q1513 q1538 q1539 _ _ _ (@Cash.Proof.ajs ℝ _ q1512 q1538)
       (@Cash.Proof.aj ℝ _ q1513 q1539) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q1541))
     let q1546 := Cash.Proof.pre (Cash.L.Lg q841) 1 Cash.Proof.eps
     let q1547 := Cash.Proof.leaf ⟨0, 1, 0⟩ q1546
     let q1548 := Cash.Proof.node (Cash.Proof.node q864 q1189) q1547
     have q1549 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q841) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q839) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q843) q853 (@Cash.Proof.ajs ℝ _ _ q1194)
       (@Cash.Proof.both ℝ _ _ q1547 q1194 _ q864 _ q864 (@Cash.Proof.left1 ℝ _ q864 q1189 q1194 _ q864 q1200 (@Cash.Proof.azr ℝ _ q864)) (@Cash.Proof.cLeaf ℝ _ q1546 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q864))
     have q1553 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1546) (@Eq.refl Bool true)
     have q1554 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q10 q863) rfl
     have q1555 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1188) (@Eq.refl Bool true)
     have q1556 := @Cash.Proof.mulL ℝ _ q864 q1189 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q870 q1194 (Cash.Proof.node q870 q1194) q1554 q1555 (@Cash.Proof.aj ℝ q10 q870 q1194)
     let q1557 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1546
     have q1558 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q870 q1194) q1557
     let q1560 := Cash.Proof.node q870 q1538
     have q1561 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q1538 q870) (@Cash.Proof.aj ℝ q10 q1560 q1512)
     let q1562 := Cash.Proof.node q1513 q1539
     let q1563 := Cash.Proof.node q1560 q1512
     let q1564 := Cash.Proof.node q1562 q1194
     have q1565 := Cash.Proof.both _ _ _ _ _ _ _ q1561 (@Cash.Proof.aj ℝ q10 q1562 q1194) (@Cash.Proof.aj ℝ q10 q1563 q1564)
     have q1566 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q1563 q1564) (Cash.Proof.node q1541 q1557)
     have q1567 := Cash.Proof.both _ _ _ _ _ _ _ q1565 (@Cash.Proof.aj ℝ q10 q1541 q1557) q1566
     have q1569 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1560
     let q1570 := Cash.Proof.node q1560 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q1571 := Cash.Proof.right0 _ _ _ _ _ q1569 (@Cash.Proof.aj ℝ q10 q1570 q1512)
     let q1572 := Cash.Proof.node q1476 q14
     let q1573 := Cash.Proof.node q1570 q1512
     let q1574 := Cash.Proof.node q1572 q1564
     have q1575 := Cash.Proof.both _ _ _ _ _ _ _ q1571 (@Cash.Proof.aj ℝ q10 q1572 q1564) (@Cash.Proof.aj ℝ q10 q1573 q1574)
     let q1576 := Cash.Proof.node q1483 q1541
     have q1577 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q1483 q1541) (@Cash.Proof.aj ℝ q10 q1576 q1557)
     let q1578 := Cash.Proof.node q1576 q1557
     have q1579 := Cash.Proof.left1 _ _ _ _ _ q1577 (@Cash.Proof.aj ℝ q10 q1477 q1578)
     have q1580 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q1573 q1574) (Cash.Proof.node q1477 q1578)
     let q1583 := Cash.Proof.leaf ⟨1, 0, 0⟩ q695
     let q1584 := Cash.Proof.pre (Cash.L.Lg q1232) 1 Cash.Proof.eps
     let q1585 := Cash.Proof.node q1583 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q1216) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1584))
     have q1586 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1232
     let q1587 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1584
     have q1588 := @Cash.Proof.cLeaf ℝ q10 q1584 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1589 := Cash.Proof.both _ _ _ _ _ _ _ q1222 q1588 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1590 := Cash.Proof.left1 _ _ _ _ _ q1589 (@Cash.Proof.azr ℝ q10 q1583)
     have q1591 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q1586 q1219 (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q691) q1370 (@Cash.Proof.ajs ℝ q10 q1587 q1217) q1590
     have q1592 := @Cash.L.weaken ℝ _ q691 1 3 rfl (Cash.L.refute _ _ q1372)
     have q1593 := fun (q1582 : Cash.L.D q1585 3) => Cash.L.orClash _ _ _ _ q1591 q1592 q1582
     have q1594 := @Cash.L.unpackD ℝ q10 q1585 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1593)
     have q1595 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6144, 0, 0⟩) (⟨6144, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q695) rfl
     have q1596 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6144, 0, 0⟩) (⟨0, 6144, 0⟩) (@Cash.Proof.epsR ℝ q10 q1216) rfl
     have q1597 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6144, 0, 0⟩) (⟨0, 6144, 0⟩) (@Cash.Proof.epsR ℝ q10 q1584) rfl
     have q1598 := Cash.Proof.mulL _ _ _ _ _ _ q1596 q1597 (@Cash.Proof.aj ℝ _ _ _)
     let q1599 := Cash.Proof.leaf ⟨6144, 0, 0⟩ q695
     let q1600 := Cash.Proof.leaf ⟨0, 6144, 0⟩ q1216
     let q1601 := Cash.Proof.leaf ⟨0, 6144, 0⟩ q1584
     have q1602 := @Cash.Proof.aj ℝ q10 q1599 (Cash.Proof.node q1600 q1601)
     have q1603 := Cash.Proof.heqMul _ _ _ q1594 (Cash.Proof.mulL _ _ _ _ _ _ q1595 q1598 q1602)
     have q1606 := fun (q1604 : Cash.L.D q374 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q325) q337 q339 q379 _ _ _ _ (@Cash.L.topD ℝ q10 q325) q341 q359 (@Cash.L.posScaleD ℝ _ _ _ _ 2
       (@Cash.Proof.hpos ℝ q10 (⟨6, 0, 0⟩) rfl) q368 (@Cash.L.negD ℝ _ q374 _ 1 q373 q1604)) rfl
     have q1607 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 5⟩ q361))
       (Cash.Proof.leaf ⟨0, 1, 5⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q373 (Cash.L.refute _ _ q1606))
     have q1608 := @Cash.Proof.hpos ℝ q10 (⟨1152000000000000, 0, 0⟩) rfl
     have q1609 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1152000000000000, 0, 0⟩) (⟨0, 1152000000000000, 0⟩) q226 rfl
     have q1610 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨1152000000000000, 0, 0⟩) (⟨192000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q361) rfl
     have q1611 := Cash.Proof.mulL _ _ _ _ _ _ q1609 q1610 (@Cash.Proof.aj ℝ _ _ _)
     have q1612 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨1152000000000000, 0, 0⟩) (⟨0, 192000000000000, 0⟩) q365 rfl
     let q1613 := Cash.Proof.leaf ⟨192000000000000, 0, 0⟩ q361
     have q1614 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1152000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1613) (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩
       (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q1615 := Cash.Proof.hmul _ _ _ _ _ q1607 q1608 (Cash.Proof.mulL _ _ _ _ _ _ q1611 q1612 q1614)
     let q1617 := Cash.Proof.pre (Real.log q21) 1 Cash.Proof.eps
     let q1618 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1617
     let q1619 := Cash.Proof.leaf ⟨0, 1, 0⟩ q1082
     let q1620 := Cash.Proof.node q1618 (Cash.Proof.node q1489 q1619)
     have q1621 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q10 q21) (@Cash.Proof.normAtom ℝ _ _)
     have q1622 := @Cash.Proof.cLeaf ℝ q10 q1617 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1623 := @Cash.Proof.cLeaf ℝ q10 q1482 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1624 := @Cash.Proof.left0 ℝ _ q1483 q1083 q1489 Cash.Proof.z q1083 q1623 (@Cash.Proof.azl ℝ q10 q1083)
     let q1625 := Cash.Proof.leaf ⟨0, 1, 0⟩ q1617
     have q1626 := @Cash.Proof.both ℝ _ q1625 (Cash.Proof.node q1483 q1083) q1618 q1489 Cash.Proof.z q1083 q1083 q1622 q1624 (@Cash.Proof.azl ℝ q10 q1083)
     have q1627 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q1485 q1621 q1085 q161 (@Cash.Proof.ajs ℝ q10 q1489 q1618) q1626
     have q1628 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q98) rfl
     have q1630 := @Cash.Proof.cLeaf ℝ q10 q1617 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1631 := @Cash.Proof.cLeaf ℝ q10 q1482 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1632 := Cash.Proof.both _ _ _ _ _ _ _ q1631 q1086 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1633 := @Cash.Proof.both ℝ _ q1618 (Cash.Proof.node q1489 q1619) q1625 (Cash.Proof.node q1483 q1083) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1630 q1632 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     let q1638 := Cash.Proof.node q1613 q1618
     let q1639 := Cash.Proof.node q1599 q1638
     have q1640 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1152000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1639
     have q1641 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q1599 q1638) q1640
     have q1642 := @Cash.Proof.aj ℝ q10 q1600 (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q1643 := Cash.Proof.node q1601 q1619
     have q1644 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q1601 q1619) (@Cash.Proof.aj ℝ q10 q1489 q1643)
     let q1645 := Cash.Proof.node q1600 (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q1646 := Cash.Proof.node q1489 q1643
     have q1647 := Cash.Proof.both _ _ _ _ _ _ _ q1642 q1644 (@Cash.Proof.aj ℝ q10 q1645 q1646)
     have q1648 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1152000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1639) (Cash.Proof.node q1645 q1646)
     let q1650 := Cash.Proof.pre (Cash.L.Lg q309) 1 Cash.Proof.eps
     have q1651 := @Cash.Proof.aLeaf ℝ q10 q1650 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1652 := @Cash.Proof.cLeaf ℝ q10 q1650 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1653 := Cash.Proof.pre (Cash.L.Lg q307) 1 Cash.Proof.eps
     let q1654 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1653
     have q1655 := Cash.Proof.left1 _ _ _ _ _ q1652 (@Cash.Proof.azr ℝ q10 q1654)
     have q1656 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q309) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q307) q427 q1651 q1655
     have q1657 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1228800000000, 0, 0⟩) (⟨1228800000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1653) (@Eq.refl Bool true)
     have q1658 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1228800000000, 0, 0⟩) (⟨0, 2457600000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q1650) (@Eq.refl Bool true)
     let q1659 := Cash.Proof.leaf ⟨1228800000000, 0, 0⟩ q1653
     let q1660 := Cash.Proof.leaf ⟨0, 2457600000000, 0⟩ q1650
     have q1661 := Cash.Proof.mulL _ _ _ _ _ _ q1657 q1658 (@Cash.Proof.aj ℝ q10 q1659 q1660)
     have q1662 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1656)) q1661
     have q1664 := @Cash.Proof.aLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1152000000000000, 0⟩) (⟨0, 1151999999999999, 0⟩) rfl
     have q1665 := @Cash.Proof.aj ℝ q10 q1560 (Cash.Proof.leaf ⟨0, 1151999999999999, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q1666 := Cash.Proof.node q1560 (Cash.Proof.leaf ⟨0, 1151999999999999, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q1667 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1664 q1665) (@Cash.Proof.aj ℝ q10 q1666 q1512)
     let q1668 := Cash.Proof.node q1639 q1659
     have q1669 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q1666 q1512) (Cash.Proof.node q1574 q1668)
     have q1670 := Cash.Proof.both _ _ _ _ _ _ _ q1667 (@Cash.Proof.aj ℝ q10 q1574 q1668) q1669
     have q1671 := @Cash.Proof.aLeaf ℝ q10 q1216 (⟨0, 49152, 0⟩) (⟨0, 6144, 0⟩) (⟨0, 55296, 0⟩) rfl
     let q1672 := Cash.Proof.leaf ⟨0, 55296, 0⟩ q1216
     have q1673 := @Cash.Proof.aj ℝ q10 q1672 (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q1674 := Cash.Proof.node q1672 (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q1675 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q1671 q1673) (@Cash.Proof.aj ℝ q10 q1674 q1660)
     have q1676 := @Cash.Proof.left0 ℝ _ q1483 q1541 q1489 Cash.Proof.z q1541 q1623 (@Cash.Proof.azl ℝ q10 q1541)
     let q1677 := Cash.Proof.node q1601 q1557
     have q1678 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q1557 q1601) (@Cash.Proof.aj ℝ q10 q1677 q1619)
     let q1679 := Cash.Proof.node q1677 q1619
     have q1680 := Cash.Proof.both _ _ _ _ _ _ _ q1676 q1678 (@Cash.Proof.aj ℝ q10 q1541 q1679)
     have q1681 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q1674 q1660) (Cash.Proof.node q1541 q1679)
     have q1682 := Cash.Proof.both _ _ _ _ _ _ _ q1670 (Cash.Proof.both _ _ _ _ _ _ _ q1675 q1680 q1681) (@Cash.Proof.aj ℝ _ _ _)
     have q1684 := @Cash.Proof.cLeaf ℝ q10 q863 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1685 := @Cash.Proof.cLeaf ℝ q10 q1053 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q1686 := @Cash.Proof.both ℝ _ q864 q1059 q870 q1538 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1684 q1685 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1687 := @Cash.Proof.aLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4736708382152062762247062817, 0, 17856⟩) (⟨0, 1151999999999999, 0⟩)
       (⟨4736708361580798762247080674, 0, 17856⟩) rfl
     have q1688 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨4736708361580798762247080674, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1118
     let q1689 := Cash.Proof.node (Cash.Proof.leaf ⟨4736708361580798762247080674, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1118
     have q1690 := Cash.Proof.both _ _ _ _ _ _ _ q1686 (Cash.Proof.left0 _ _ _ _ _ q1687 q1688) (@Cash.Proof.azl ℝ q10 q1689)
     have q1691 := Cash.Proof.left1 _ _ _ _ _ q1690 (@Cash.Proof.aj ℝ q10 q1012 q1689)
     have q1692 := @Cash.Proof.cLeaf ℝ q10 q1427 (⟨120000, 0, 0⟩) (⟨0, 120000, 0⟩) rfl
     have q1693 := @Cash.Proof.left1 ℝ _ q1417 q1433 q1512 Cash.Proof.z q1417 q1692 (@Cash.Proof.azr ℝ q10 q1417)
     let q1694 := Cash.Proof.node q1207 q1417
     have q1695 := @Cash.Proof.left1 ℝ _ q1207 q1440 q1512 q1417 q1694 q1693 (@Cash.Proof.aj ℝ q10 q1207 q1417)
     let q1696 := Cash.Proof.node q1012 q1689
     have q1697 := Cash.Proof.both _ _ _ _ _ _ _ q1691 q1695 (@Cash.Proof.aj ℝ q10 q1696 q1694)
     have q1698 := @Cash.Proof.right1 ℝ _ q1562 q1194 q1189 Cash.Proof.z q1562 q1200 (@Cash.Proof.azr ℝ q10 q1562)
     let q1699 := Cash.Proof.node q1572 q1562
     have q1700 := @Cash.Proof.right1 ℝ _ q1572 q1564 q1189 q1562 q1699 q1698 (@Cash.Proof.aj ℝ q10 q1572 q1562)
     have q1701 := Cash.Proof.right0 _ _ _ _ _ q1700 (@Cash.Proof.aj ℝ q10 q1699 q1668)
     have q1702 := Cash.Proof.both _ _ _ _ _ _ _ q1697 q1701 (@Cash.Proof.aj ℝ _ _ _)
     have q1703 := @Cash.Proof.aj ℝ q10 q1454 (Cash.Proof.node (Cash.Proof.node q1696 q1694) (Cash.Proof.node q1699 q1668))
     have q1704 := @Cash.Proof.aLeaf ℝ q10 q1216 (⟨0, 3072, 0⟩) (⟨0, 55296, 0⟩) (⟨0, 58368, 0⟩) rfl
     let q1705 := Cash.Proof.leaf ⟨0, 58368, 0⟩ q1216
     have q1706 := @Cash.Proof.aj ℝ q10 q1705 (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q1707 := Cash.Proof.node q1705 (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q1708 := Cash.Proof.node q1660 q189
     have q1709 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q1704 q1706) (@Cash.Proof.ajs ℝ q10 q189 q1660) (@Cash.Proof.aj ℝ q10 q1707 q1708)
     let q1710 := Cash.Proof.node q1707 q1708
     have q1711 := Cash.Proof.left0 _ _ _ _ _ q1709 (@Cash.Proof.aj ℝ q10 q1710 q1458)
     have q1712 := @Cash.Proof.left1 ℝ _ q1013 q1083 q1619 Cash.Proof.z q1013 q1089 (@Cash.Proof.azr ℝ q10 q1013)
     have q1713 := @Cash.Proof.right1 ℝ _ q1677 q1619 q1156 q1013 (Cash.Proof.node q1677 q1013) q1712 (@Cash.Proof.aj ℝ q10 q1677 q1013)
     have q1714 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q1541 q1460) (Cash.Proof.node q1677 q1013)
     have q1715 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q1460 q1541) q1713 q1714
     have q1716 := Cash.Proof.both _ _ _ _ _ _ _ q1711 q1715 (@Cash.Proof.aj ℝ _ _ _)
     have q1717 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1702 q1703) q1716 (@Cash.Proof.aj ℝ _ _ _)
     have q1719 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨164161802878553231741728102744320303, 0, 892849999999⟩) (⟨0, 164161802878553231741728102744320303, 892849999999⟩) rfl
     have q1720 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨164161802878553231741728102744320303, 0, 892849999999⟩ Cash.Proof.eps) q249 (Cash.Proof.leaf
       ⟨0, 164161802878553231741728102744320303, 892849999999⟩ Cash.Proof.eps) Cash.Proof.z q249 q1719 (@Cash.Proof.azl ℝ q10 q249)
     have q1721 := Cash.Proof.left0 _ _ _ _ _ q1720 (@Cash.Proof.aj ℝ q10 q249 q267)
     let q1722 := Cash.Proof.node q249 q267
     have q1723 := Cash.Proof.left0 _ _ _ _ _ q1721 (@Cash.Proof.aj ℝ q10 q1722 q450)
     have q1724 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q1722 q450) q495
     have q1725 := @Cash.Proof.cLeaf ℝ q10 q698 (⟨3072, 0, 0⟩) (⟨0, 3072, 0⟩) rfl
     have q1726 := @Cash.Proof.left0 ℝ _ q704 q717 q1389 Cash.Proof.z q717 q1725 (@Cash.Proof.azl ℝ q10 q717)
     have q1727 := @Cash.Proof.aLeaf ℝ q10 q287 (⟨5692800000000, 0, 0⟩) (⟨0, 153600000000, 0⟩) (⟨5539200000000, 0, 0⟩) rfl
     let q1728 := Cash.Proof.leaf ⟨5539200000000, 0, 0⟩ q287
     have q1729 := Cash.Proof.left0 _ _ _ _ _ q1727 (@Cash.Proof.aj ℝ q10 q1728 q655)
     let q1730 := Cash.Proof.node q1728 q655
     have q1731 := Cash.Proof.left0 _ _ _ _ _ q1729 (@Cash.Proof.aj ℝ q10 q1730 q670)
     let q1732 := Cash.Proof.node q1730 q670
     have q1733 := Cash.Proof.both _ _ _ _ _ _ _ q1731 q1726 (@Cash.Proof.aj ℝ q10 q1732 q717)
     let q1734 := Cash.Proof.node q1732 q717
     have q1735 := Cash.Proof.left1 _ _ _ _ _ q1733 (@Cash.Proof.aj ℝ q10 q948 q1734)
     let q1736 := Cash.Proof.node q1187 q916
     have q1737 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q916 q1187) (@Cash.Proof.aj ℝ q10 q823 q1736)
     have q1738 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q948 q1734) (Cash.Proof.node q823 q1736)
     have q1739 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q1723 q1724) (Cash.Proof.both _ _ _ _ _ _ _ q1735 q1737 q1738) (@Cash.Proof.aj ℝ _ _ _)
     have q1740 := @Cash.Proof.cLeaf ℝ q10 q708 (⟨0, 19200000000, 0⟩) (⟨19200000000, 0, 0⟩) rfl
     have q1741 := @Cash.Proof.aLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4736708313815806762247080674, 17856⟩) (⟨4736708361580798762247080674, 0, 17856⟩)
       (⟨47764992000000000000, 0, 17856⟩) rfl
     have q1742 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨47764992000000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1118
     let q1743 := Cash.Proof.node (Cash.Proof.leaf ⟨47764992000000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1118
     have q1744 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q1741 q1742) (@Cash.Proof.aj ℝ q10 q801 q1743)
     let q1745 := Cash.Proof.node q801 q1743
     have q1746 := Cash.Proof.both _ _ _ _ _ _ _ q1740 q1744 (@Cash.Proof.azl ℝ q10 q1745)
     have q1747 := @Cash.Proof.right1 ℝ _ q1179 q832 q900 Cash.Proof.z q1179 q1193 (@Cash.Proof.azr ℝ q10 q1179)
     have q1748 := @Cash.Proof.cLeaf ℝ q10 q646 (⟨0, 153600000000, 0⟩) (⟨153600000000, 0, 0⟩) rfl
     have q1749 := @Cash.Proof.both ℝ _ q900 q656 q1207 q1417 q1179 Cash.Proof.z q1179 q1747 q1748 (@Cash.Proof.azr ℝ q10 q1179)
     have q1750 := @Cash.Proof.both ℝ _ q991 q956 q1696 q1694 q1745 q1179 (Cash.Proof.node q1745 q1179) q1746 q1749 (@Cash.Proof.aj ℝ q10 q1745 q1179)
     have q1751 := @Cash.Proof.cLeaf ℝ q10 q695 (⟨0, 6144, 0⟩) (⟨6144, 0, 0⟩) rfl
     have q1752 := @Cash.Proof.cLeaf ℝ q10 q361 (⟨0, 192000000000000, 0⟩) (⟨192000000000000, 0, 0⟩) rfl
     have q1753 := Cash.Proof.right0 _ _ _ _ _ q1752 (@Cash.Proof.azl ℝ q10 q1618)
     have q1754 := @Cash.Proof.both ℝ _ q705 q687 q1599 q1638 Cash.Proof.z q1618 q1618 q1751 q1753 (@Cash.Proof.azl ℝ q10 q1618)
     have q1755 := @Cash.Proof.right0 ℝ _ q1639 q1659 q729 q1618 (Cash.Proof.node q1618 q1659) q1754 (@Cash.Proof.aj ℝ q10 q1618 q1659)
     have q1756 := @Cash.Proof.right1 ℝ _ q1513 q1539 q677 Cash.Proof.z q1513 q668 (@Cash.Proof.azr ℝ q10 q1513)
     have q1757 := @Cash.Proof.right1 ℝ _ q1572 q1562 q677 q1513 (Cash.Proof.node q1572 q1513) q1756 (@Cash.Proof.aj ℝ q10 q1572 q1513)
     have q1758 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q1572 q1513) (Cash.Proof.node q1618 q1659)
     have q1759 := Cash.Proof.both _ _ _ _ _ _ _ q1750 (Cash.Proof.both _ _ _ _ _ _ _ q1757 q1755 q1758) (@Cash.Proof.aj ℝ _ _ _)
     have q1760 := Cash.Proof.both _ _ _ _ _ _ _ q1739 q1759 (@Cash.Proof.aj ℝ _ _ _)
     let q1761 := Cash.Proof.node q453 q1060
     have q1762 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q453 q1060) (@Cash.Proof.aj ℝ q10 q1761 q924)
     let q1763 := Cash.Proof.node q1419 q471
     have q1764 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q471 q1419) (@Cash.Proof.aj ℝ q10 q1763 q814)
     let q1765 := Cash.Proof.node q1763 q814
     have q1766 := Cash.Proof.left0 _ _ _ _ _ q1764 (@Cash.Proof.aj ℝ q10 q1765 q962)
     let q1767 := Cash.Proof.node q1761 q924
     let q1768 := Cash.Proof.node q1765 q962
     have q1769 := Cash.Proof.both _ _ _ _ _ _ _ q1762 q1766 (@Cash.Proof.aj ℝ q10 q1767 q1768)
     let q1770 := Cash.Proof.node q1767 q1768
     have q1771 := Cash.Proof.right1 _ _ _ _ _ q1769 (@Cash.Proof.aj ℝ q10 q1710 q1770)
     let q1772 := Cash.Proof.node q917 q1460
     have q1773 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q917 q1460) (@Cash.Proof.aj ℝ q10 q1541 q1772)
     let q1774 := Cash.Proof.node q1000 q1013
     have q1775 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q1000 q1013) (@Cash.Proof.aj ℝ q10 q1677 q1774)
     let q1776 := Cash.Proof.node q1541 q1772
     let q1777 := Cash.Proof.node q1677 q1774
     have q1778 := Cash.Proof.both _ _ _ _ _ _ _ q1773 q1775 (@Cash.Proof.aj ℝ q10 q1776 q1777)
     have q1779 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q1710 q1770) (Cash.Proof.node q1776 q1777)
     have q1780 := Cash.Proof.both _ _ _ _ _ _ _ q1760 (Cash.Proof.both _ _ _ _ _ _ _ q1771 q1778 q1779) (@Cash.Proof.aj ℝ _ _ _)
     have q1782 := @Cash.Proof.aLeaf ℝ q10 q512 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1783 := @Cash.Proof.cLeaf ℝ q10 q512 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1784 := Cash.Proof.pre (Cash.L.Lg q763) 1 Cash.Proof.eps
     let q1785 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1784
     have q1786 := Cash.Proof.left0 _ _ _ _ _ q1783 (@Cash.Proof.azl ℝ q10 q1785)
     have q1787 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q511) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q763) q768 q1782 q1786
     have q1788 := @Cash.Proof.cLeaf ℝ q10 q1784 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1789 := Cash.Proof.both _ _ _ _ _ _ _ q1783 q1788 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1790 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q512) rfl
     have q1791 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q1784) rfl
     have q1792 := Cash.Proof.mulL _ _ _ _ _ _ q1790 q1791 (@Cash.Proof.aj ℝ _ q598 _)
     have q1793 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl) q1792 (Cash.L.negD _ _ 4 q1789 (Cash.L.packD _ _ q1787))
     have q1794 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q598 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1784)) Cash.Proof.Kind.eq q1793
     have q1795 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 491520000, 0⟩) (⟨0, 491520000, 0⟩) (@Cash.Proof.epsR ℝ q10 q512) rfl
     have q1796 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 491520000, 0⟩) (⟨245760000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1784) rfl
     have q1797 := Cash.Proof.mulL _ _ _ _ _ _ q1795 q1796 (@Cash.Proof.aj ℝ _ _ _)
     have q1800 := fun (q1798 : Cash.L.D q1354 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q1219 q1241 q1352 q1353 _ _ 5 _ (@Cash.L.topD ℝ q10 q1215) (Cash.L.refute _ _ q1345) q1351 q1798 rfl
     have q1801 := @Cash.L.unpackD ℝ q10 q1354 Cash.Proof.Kind.ge (Cash.L.refute _ _ q1800)
     have q1802 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨60000, 0, 0⟩) (⟨60000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1216) rfl
     have q1803 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨60000, 0, 0⟩) (⟨0, 60000, 0⟩) (@Cash.Proof.epsR ℝ q10 q1334) rfl
     have q1804 := Cash.Proof.mulL _ _ _ _ _ _ q1802 q1803 (@Cash.Proof.aj ℝ _ _ _)
     have q1805 := Cash.Proof.hmul _ _ _ _ _ q1801 (@Cash.Proof.hpos ℝ q10 (⟨60000, 0, 0⟩) rfl) q1804
     have q1806 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q1794 q1797) q1805 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ _))
     let q1808 := Cash.Proof.pre (Cash.L.Lg q520) 1 Cash.Proof.eps
     let q1809 := Cash.Proof.node (Cash.Proof.node q294 q712) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1808)
     have q1810 := @Cash.Proof.cLeaf ℝ q10 q711 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1811 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q287) (Cash.Proof.leaf ⟨0, 1, 0⟩ q711) q294 q712 Cash.Proof.z Cash.Proof.z Cash.Proof.z q296 q1810 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     let q1812 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1808
     have q1813 := Cash.Proof.left0 _ _ _ _ _ q1811 (@Cash.Proof.azl ℝ q10 q1812)
     have q1814 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q522) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q286) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q520) q558
       (@Cash.Proof.ajs ℝ q10 q712 q294) q1813
     have q1815 := @Cash.L.weaken ℝ _ q520 1 3 rfl (Cash.L.refute _ _ q560)
     have q1816 := @Cash.Proof.cLeaf ℝ q10 q1808 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1817 := @Cash.Proof.cLeaf ℝ q10 q711 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1818 := @Cash.Proof.both ℝ _ q294 q712 (Cash.Proof.leaf ⟨0, 1, 0⟩ q287) (Cash.Proof.leaf ⟨0, 1, 0⟩ q711) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1406 q1817 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1819 := Cash.Proof.both _ _ _ _ _ _ _ q1818 q1816 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1821 := fun (q1807 : Cash.L.D q1809 3) => Cash.L.orClash _ _ _ _ q1814 q1815 (Cash.L.negD _ _ _ q1819 q1807)
     have q1822 := @Cash.L.unpackD ℝ q10 q1809 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1821)
     have q1823 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 9600000000, 0⟩) (⟨9600000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1808) rfl
     have q1824 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 9600000000, 0⟩) (⟨0, 9600000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q287) rfl
     have q1825 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 9600000000, 0⟩) (⟨0, 9600000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q711) rfl
     let q1826 := Cash.Proof.leaf ⟨0, 9600000000, 0⟩ q287
     let q1827 := Cash.Proof.leaf ⟨0, 9600000000, 0⟩ q711
     have q1828 := Cash.Proof.mulL _ _ _ _ _ _ q1824 q1825 (@Cash.Proof.aj ℝ q10 q1826 q1827)
     let q1829 := Cash.Proof.leaf ⟨9600000000, 0, 0⟩ q1808
     have q1830 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q1826 q1827) q1829
     have q1831 := Cash.Proof.heqMul _ _ _ q1822 (Cash.Proof.mulL _ _ _ _ _ _ q1828 q1823 q1830)
     have q1832 := @Cash.Proof.epsL ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q1833 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q1832 rfl
     have q1834 := @Cash.Proof.epsL ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q1835 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q1834 (@Eq.refl Bool true)
     have q1836 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
     have q1837 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨17857, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q1838 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q221 q335 (@Cash.Proof.hpos ℝ q10 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q10 (⟨15625, 0, 0⟩) rfl) q1833 q1835 (Cash.Proof.left0 _ _ _ _ _ q1836 q1837) (@Eq.refl Bool true)
     have q1839 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨17857, 0, 0⟩) (⟨0, 17857, 0⟩) rfl
     have q1840 := Cash.Proof.both _ _ _ _ _ _ _ q1836 q1839 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1841 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) q226 rfl
     have q1842 := Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) q365 rfl
     have q1843 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q1844 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 248775⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q1841 q1842 q1843) (Cash.L.negD _ _ 1 q1840 (Cash.L.packD _ _ q1838))
     have q1845 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 17857, 248775⟩) (⟨17857, 0, 248775⟩) rfl
     have q1846 := Cash.Proof.both _ _ _ _ _ _ _ q369 q1845 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1847 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨17857, 0, 248775⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q1846 q1844)
     have q1848 := @Cash.Proof.hpos ℝ q10 (⟨47764992000000000000, 0, 17856⟩) rfl
     have q1849 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨47764992000000000000, 0, 17856⟩) (⟨0, 47764992000000000000, 17856⟩) q226 rfl
     have q1850 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨47764992000000000000, 0, 17856⟩) (⟨192000000000000, 0, 0⟩) q365 rfl
     have q1851 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 47764992000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨192000000000000, 0, 0⟩ (Cash.Proof.pre
       (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q1852 := Cash.Proof.hmul _ _ _ _ _ q1847 q1848 (Cash.Proof.mulL _ _ _ _ _ _ q1849 q1850 q1851)
     have q1853 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q1831 q1852 (@Cash.Proof.both ℝ _ _ q1829 _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q1829 _) (@Cash.Proof.aj ℝ _ _ _))
     have q1854 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q1806 q1853 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q1857 := fun (q1855 : Cash.L.D q1342 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q1241 q1330 q1331 q1336 _ _ 5 2 (@Cash.L.topD ℝ q10 q1240) (Cash.L.refute _ _ q1309) q1329 (@Cash.L.negD ℝ _ q1342 _ 1 q1339 q1855) rfl
     have q1858 := Cash.L.negD _ _ _ q1339 (Cash.L.refute _ _ q1857)
     have q1859 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q1332) q1335) Cash.Proof.Kind.ge q1858
     have q1860 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨60000, 0, 0⟩) (⟨0, 60000, 0⟩) (@Cash.Proof.epsR ℝ q10 q1332) rfl
     have q1861 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨60000, 0, 0⟩) (⟨60000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1334) rfl
     have q1862 := Cash.Proof.mulL _ _ _ _ _ _ q1860 q1861 (@Cash.Proof.aj ℝ _ _ _)
     have q1863 := Cash.Proof.hmul _ _ _ _ _ q1859 (@Cash.Proof.hpos ℝ q10 (⟨60000, 0, 0⟩) rfl) q1862
     have q1864 := @Cash.Proof.aLeaf ℝ q10 q287 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1865 := @Cash.Proof.cLeaf ℝ q10 q287 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1866 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1650)
     have q1867 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q286) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q309) q423 q1864 (Cash.Proof.left0 _ _ _ _ _ q1865 q1866)
     have q1868 := @Cash.Proof.cLeaf ℝ q10 q1650 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1869 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q287) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1650) (Cash.Proof.leaf ⟨2, 0, 0⟩ q287) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1650) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1865 q1868
       (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1870 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q287) rfl
     have q1871 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q1650) rfl
     let q1872 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1650
     have q1873 := Cash.Proof.mulL _ _ _ _ _ _ q1870 q1871 (@Cash.Proof.aj ℝ q10 q294 q1872)
     have q1874 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl) q1873 (Cash.L.negD _ _ 4 q1869 (Cash.L.packD _ _ q1867))
     have q1875 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q294 q1872) Cash.Proof.Kind.eq q1874
     have q1876 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4915200000000, 0⟩) (⟨0, 4915200000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q287) rfl
     have q1877 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4915200000000, 0⟩) (⟨2457600000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1650) rfl
     let q1878 := Cash.Proof.leaf ⟨2457600000000, 0, 0⟩ q1650
     have q1879 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 4915200000000, 0⟩ q287) q1878
     have q1880 := Cash.Proof.heqMul _ _ _ q1875 (Cash.Proof.mulL _ _ _ _ _ _ q1876 q1877 q1879)
     have q1881 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q1863 q1880 (@Cash.Proof.both ℝ _ _ _ _ q1878 _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q1878) (@Cash.Proof.aj ℝ _ _ _))
     let q1883 := Cash.Proof.pre (Cash.L.Lg q135) 1 Cash.Proof.eps
     let q1884 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1883
     let q1885 := Cash.Proof.node (Cash.Proof.node q670 q1884) q189
     have q1886 := @Cash.Proof.cLeaf ℝ q10 q669 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1887 := @Cash.Proof.cLeaf ℝ q10 q1883 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q1888 := Cash.Proof.leaf ⟨0, 1, 0⟩ q669
     let q1889 := Cash.Proof.leaf ⟨0, 1, 0⟩ q1883
     have q1890 := @Cash.Proof.both ℝ _ q1888 q1889 q670 q1884 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1886 q1887 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     let q1891 := Cash.Proof.leaf ⟨1, 0, 0⟩ q182
     have q1892 := Cash.Proof.left0 _ _ _ _ _ q1890 (@Cash.Proof.azl ℝ q10 q1891)
     have q1893 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q111) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q135) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q109) q157
       (@Cash.Proof.aj ℝ q10 q670 q1884) q1892
     have q1895 := @Cash.Proof.cLeaf ℝ q10 q669 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1896 := @Cash.Proof.cLeaf ℝ q10 q1883 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1897 := @Cash.Proof.both ℝ _ q670 q1884 q1888 q1889 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1895 q1896 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1898 := @Cash.Proof.both ℝ _ (Cash.Proof.node q670 q1884) q189 (Cash.Proof.node q1888 q1889) q1891 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1897 q183 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q1902 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q182) (@Eq.refl Bool true)
     have q1903 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q10 q669) (@Eq.refl Bool true)
     have q1904 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q10 q1883) (@Eq.refl Bool true)
     have q1905 := @Cash.Proof.mulL ℝ _ q670 q1884 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q1888 q1889 (Cash.Proof.node q1888 q1889) q1903 q1904 (@Cash.Proof.aj ℝ q10 q1888 q1889)
     have q1906 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q1888 q1889) q1891
     have q1908 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1256
     have q1909 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1254
     let q1910 := Cash.Proof.pre (Cash.L.Lg q1256) 1 Cash.Proof.eps
     have q1911 := @Cash.Proof.aLeaf ℝ q10 q1910 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1912 := @Cash.Proof.cLeaf ℝ q10 q1910 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1913 := Cash.Proof.pre (Cash.L.Lg q1254) 1 Cash.Proof.eps
     let q1914 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1913
     have q1915 := Cash.Proof.left1 _ _ _ _ _ q1912 (@Cash.Proof.azr ℝ q10 q1914)
     have q1916 := Cash.L.sqLinked _ _ _ _ _ _ q1908 q1909 q1285 q1911 q1915
     have q1917 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1920000, 0, 0⟩) (⟨1920000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1913) (@Eq.refl Bool true)
     have q1918 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1920000, 0, 0⟩) (⟨0, 3840000, 0⟩) (@Cash.Proof.epsR ℝ q10 q1910) (@Eq.refl Bool true)
     let q1919 := Cash.Proof.leaf ⟨1920000, 0, 0⟩ q1913
     let q1920 := Cash.Proof.leaf ⟨0, 3840000, 0⟩ q1910
     have q1921 := Cash.Proof.mulL _ _ _ _ _ _ q1917 q1918 (@Cash.Proof.aj ℝ q10 q1919 q1920)
     have q1922 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1916)) q1921
     have q1925 := @Cash.Proof.aLeaf ℝ q10 q287 (⟨0, 9600000000, 0⟩) (⟨0, 4915200000000, 0⟩) (⟨0, 4924800000000, 0⟩) rfl
     let q1926 := Cash.Proof.leaf ⟨0, 4924800000000, 0⟩ q287
     have q1927 := Cash.Proof.right0 _ _ _ _ _ q1925 (@Cash.Proof.aj ℝ q10 q1926 q1888)
     let q1928 := Cash.Proof.node q1926 q1888
     have q1929 := Cash.Proof.left0 _ _ _ _ _ q1927 (@Cash.Proof.aj ℝ q10 q1928 q1827)
     let q1930 := Cash.Proof.leaf ⟨0, 491520000, 0⟩ q512
     let q1931 := Cash.Proof.node q1928 q1827
     have q1932 := Cash.Proof.left1 _ _ _ _ _ q1929 (@Cash.Proof.aj ℝ q10 q1930 q1931)
     have q1933 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨0, 47764992000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1889
     let q1934 := Cash.Proof.node q1889 (Cash.Proof.leaf ⟨0, 47764992000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q1935 := Cash.Proof.leaf ⟨0, 60000, 0⟩ q1332
     have q1936 := Cash.Proof.right0 _ _ _ _ _ q1933 (@Cash.Proof.aj ℝ q10 q1934 q1935)
     let q1937 := Cash.Proof.node q1930 q1931
     have q1938 := @Cash.Proof.aj ℝ q10 q1937 (Cash.Proof.node q1934 q1935)
     have q1939 := @Cash.Proof.cLeaf ℝ q10 q1334 (⟨0, 60000, 0⟩) (⟨60000, 0, 0⟩) rfl
     have q1940 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨60000, 0, 0⟩ q1334) q1878 (Cash.Proof.leaf ⟨0, 60000, 0⟩ q1334) Cash.Proof.z q1878 q1939 (@Cash.Proof.azl ℝ q10 q1878)
     let q1941 := Cash.Proof.node q1891 q1919
     have q1942 := Cash.Proof.right0 _ _ _ _ _ q1940 (@Cash.Proof.aj ℝ q10 q1878 q1941)
     let q1943 := Cash.Proof.node (Cash.Proof.leaf ⟨245760000, 0, 0⟩ q1784) (Cash.Proof.leaf ⟨60000, 0, 0⟩ q1216)
     let q1944 := Cash.Proof.node q1943 (Cash.Proof.node q1829 (Cash.Proof.leaf ⟨192000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     let q1945 := Cash.Proof.node q1878 q1941
     have q1946 := Cash.Proof.left1 _ _ _ _ _ q1942 (@Cash.Proof.aj ℝ q10 q1944 q1945)
     have q1947 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q1944 q1945) q1920
     have q1948 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1932 q1936 q1938) (Cash.Proof.right0 _ _ _ _ _ q1946 q1947) (@Cash.Proof.aj ℝ _ _ _)
     let q1950 := Cash.Proof.pre (Cash.L.Lg q303) 1 Cash.Proof.eps
     have q1951 := @Cash.Proof.aLeaf ℝ q10 q1950 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1952 := @Cash.Proof.cLeaf ℝ q10 q1950 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1953 := @Cash.Proof.left1 ℝ _ q293 (Cash.Proof.leaf ⟨0, 2, 0⟩ q1950) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1950) Cash.Proof.z q293 q1952 (@Cash.Proof.azr ℝ q10 q293)
     have q1954 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q303) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q288) q439 q1951 q1953
     have q1955 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨307200000000, 0, 0⟩) (⟨307200000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q289) rfl
     have q1956 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨307200000000, 0, 0⟩) (⟨0, 614400000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q1950) (@Eq.refl Bool true)
     let q1957 := Cash.Proof.leaf ⟨307200000000, 0, 0⟩ q289
     let q1958 := Cash.Proof.leaf ⟨0, 614400000000, 0⟩ q1950
     have q1959 := Cash.Proof.mulL _ _ _ _ _ _ q1955 q1956 (@Cash.Proof.aj ℝ q10 q1957 q1958)
     have q1960 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1954)) q1959
     have q1961 := @Cash.Proof.aLeaf ℝ q10 q1516 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1962 := @Cash.Proof.cLeaf ℝ q10 q1516 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1963 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1050)
     have q1964 := Cash.L.sqLinked _ _ _ _ _ _ q1519 (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q117) q119 q1961 (Cash.Proof.left1 _ _ _ _ _ q1962 q1963)
     have q1965 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1050) rfl
     have q1966 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q10 q1516) rfl
     let q1967 := Cash.Proof.leaf ⟨4, 0, 0⟩ q1050
     let q1968 := Cash.Proof.leaf ⟨0, 8, 0⟩ q1516
     have q1969 := Cash.Proof.mulL _ _ _ _ _ _ q1965 q1966 (@Cash.Proof.aj ℝ q10 q1967 q1968)
     have q1970 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1964)) q1969
     have q1971 := Cash.Proof.hadd _ _ _ _ _ q1960 q1970 (@Cash.Proof.both ℝ _ q1957 q1958 q1967 q1968 _ _ _ (@Cash.Proof.aj ℝ _ q1957 q1967) (@Cash.Proof.ajs ℝ _ q1958 q1968) (@Cash.Proof.aj ℝ _ _ _))
     let q1972 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q690 39 Cash.Proof.eps)
     have q1973 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1972
     let q1974 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q690 78 Cash.Proof.eps)
     have q1975 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1974
     have q1976 := Cash.Proof.preB q690 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q1977 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1976 rfl
     let q1978 := Cash.Proof.pre (Cash.L.Lg q1972) 1 Cash.Proof.eps
     have q1979 := @Cash.Proof.aLeaf ℝ q10 q1978 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1980 := @Cash.Proof.cLeaf ℝ q10 q1978 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1981 := Cash.Proof.pre (Cash.L.Lg q1974) 1 Cash.Proof.eps
     let q1982 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1981
     have q1983 := Cash.Proof.left1 _ _ _ _ _ q1980 (@Cash.Proof.azr ℝ q10 q1982)
     have q1984 := Cash.L.sqLinked _ _ _ _ _ _ q1973 q1975 q1977 q1979 q1983
     have q1985 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨768, 0, 0⟩) (⟨768, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1981) (@Eq.refl Bool true)
     have q1986 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨768, 0, 0⟩) (⟨0, 1536, 0⟩) (@Cash.Proof.epsR ℝ q10 q1978) (@Eq.refl Bool true)
     let q1987 := Cash.Proof.leaf ⟨768, 0, 0⟩ q1981
     let q1988 := Cash.Proof.leaf ⟨0, 1536, 0⟩ q1978
     have q1989 := Cash.Proof.mulL _ _ _ _ _ _ q1985 q1986 (@Cash.Proof.aj ℝ q10 q1987 q1988)
     have q1990 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1984)) q1989
     let q1991 := Cash.Proof.pre (Cash.L.Lg q56) 1 Cash.Proof.eps
     have q1992 := @Cash.Proof.aLeaf ℝ q10 q1991 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1993 := @Cash.Proof.cLeaf ℝ q10 q1991 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1994 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q818)
     have q1995 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q56) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q54) q36 q1992 (Cash.Proof.left1 _ _ _ _ _ q1993 q1994)
     have q1996 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q818) (@Eq.refl Bool true)
     have q1997 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q10 q1991) (@Eq.refl Bool true)
     let q1998 := Cash.Proof.leaf ⟨2, 0, 0⟩ q818
     let q1999 := Cash.Proof.leaf ⟨0, 4, 0⟩ q1991
     have q2000 := Cash.Proof.mulL _ _ _ _ _ _ q1996 q1997 (@Cash.Proof.aj ℝ q10 q1998 q1999)
     have q2001 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1995)) q2000
     have q2002 := Cash.Proof.hadd _ _ _ _ _ q1990 q2001 (@Cash.Proof.both ℝ _ q1987 q1988 q1998 q1999 _ _ _ (@Cash.Proof.aj ℝ _ q1987 q1998) (@Cash.Proof.ajs ℝ _ q1988 q1999) (@Cash.Proof.aj ℝ _ _ _))
     let q2003 := Cash.Proof.node q1957 q1967
     let q2004 := Cash.Proof.node q1987 q1998
     let q2005 := Cash.Proof.node q1999 q1968
     have q2006 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q1968 q1999) (@Cash.Proof.aj ℝ q10 q2005 q1988)
     let q2007 := Cash.Proof.node q2005 q1988
     have q2008 := Cash.Proof.left0 _ _ _ _ _ q2006 (@Cash.Proof.aj ℝ q10 q2007 q1958)
     let q2009 := Cash.Proof.node q2003 q2004
     have q2010 := @Cash.Proof.aj ℝ q10 q2009 (Cash.Proof.node q2007 q1958)
     have q2011 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2003 q2004) q2008 q2010
     have q2012 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1971 q2002 q2011
     have q2013 := @Cash.Proof.aLeaf ℝ q10 q283 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2014 := @Cash.Proof.cLeaf ℝ q10 q283 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2015 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q283) q1397 (Cash.Proof.leaf ⟨2, 0, 0⟩ q283) Cash.Proof.z q1397 q2014 (@Cash.Proof.azl ℝ q10 q1397)
     have q2016 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q282) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q532) q534 q2013 q2015
     have q2017 := Cash.Proof.both _ _ _ _ _ _ _ q2014 q1405 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2018 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q283) rfl
     have q2019 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q1396) rfl
     let q2020 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1396
     have q2021 := Cash.Proof.mulL _ _ _ _ _ _ q2018 q2019 (@Cash.Proof.aj ℝ q10 q284 q2020)
     have q2022 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl) q2021 (Cash.L.negD _ _ 4 q2017 (Cash.L.packD _ _ q2016))
     have q2023 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q284 q2020) Cash.Proof.Kind.eq q2022
     have q2024 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 307200000000, 0⟩) (⟨0, 307200000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q283) rfl
     have q2025 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 307200000000, 0⟩) (⟨153600000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1396) rfl
     let q2026 := Cash.Proof.leaf ⟨0, 307200000000, 0⟩ q283
     let q2027 := Cash.Proof.leaf ⟨153600000000, 0, 0⟩ q1396
     have q2028 := Cash.Proof.mulL _ _ _ _ _ _ q2024 q2025 (@Cash.Proof.aj ℝ q10 q2026 q2027)
     let q2029 := Cash.Proof.pre (Cash.L.Lg q516) 1 Cash.Proof.eps
     have q2030 := @Cash.Proof.aLeaf ℝ q10 q2029 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2031 := @Cash.Proof.cLeaf ℝ q10 q2029 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2032 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q461)
     have q2033 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q516) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q456) q570 q2030 (Cash.Proof.left1 _ _ _ _ _ q2031 q2032)
     have q2034 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1200000000, 0, 0⟩) (⟨1200000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q461) rfl
     have q2035 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1200000000, 0, 0⟩) (⟨0, 2400000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q2029) (@Eq.refl Bool true)
     let q2036 := Cash.Proof.leaf ⟨1200000000, 0, 0⟩ q461
     let q2037 := Cash.Proof.leaf ⟨0, 2400000000, 0⟩ q2029
     have q2038 := Cash.Proof.mulL _ _ _ _ _ _ q2034 q2035 (@Cash.Proof.aj ℝ q10 q2036 q2037)
     have q2039 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q2033)) q2038
     have q2040 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2023 q2028) q2039 (@Cash.Proof.left1 ℝ _ q2026 q2027 _ _ _ (@Cash.Proof.right0 ℝ _ q2036 q2037 q2027 _ _ (@Cash.Proof.aj ℝ _ q2027 q2036) (@Cash.Proof.aj ℝ _ _ q2037))
       (@Cash.Proof.aj ℝ _ q2026 _))
     have q2041 := @Cash.Proof.aLeaf ℝ q10 q489 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2042 := @Cash.Proof.cLeaf ℝ q10 q489 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2043 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q806)
     have q2044 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q318) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q316) q395 q2041 (Cash.Proof.left0 _ _ _ _ _ q2042 q2043)
     have q2045 := @Cash.Proof.cLeaf ℝ q10 q806 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2046 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q489) (Cash.Proof.leaf ⟨1, 0, 0⟩ q806) (Cash.Proof.leaf ⟨2, 0, 0⟩ q489) (Cash.Proof.leaf ⟨0, 1, 0⟩ q806) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2042 q2045
       (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2047 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q489) rfl
     have q2048 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q806) rfl
     let q2049 := Cash.Proof.leaf ⟨0, 1, 1⟩ q806
     have q2050 := Cash.Proof.mulL _ _ _ _ _ _ q2047 q2048 (@Cash.Proof.aj ℝ q10 q490 q2049)
     have q2051 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl) q2050 (Cash.L.negD _ _ 4 q2046 (Cash.L.packD _ _ q2044))
     have q2052 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q490 q2049) Cash.Proof.Kind.eq q2051
     have q2053 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 24000000000000, 0⟩) (⟨0, 24000000000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q489) rfl
     have q2054 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 24000000000000, 0⟩) (⟨12000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q806) rfl
     let q2055 := Cash.Proof.leaf ⟨0, 24000000000000, 0⟩ q489
     let q2056 := Cash.Proof.leaf ⟨12000000000000, 0, 0⟩ q806
     have q2057 := Cash.Proof.mulL _ _ _ _ _ _ q2053 q2054 (@Cash.Proof.aj ℝ q10 q2055 q2056)
     have q2058 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q2040 (Cash.Proof.heqMul _ _ _ q2052 q2057) (@Cash.Proof.both ℝ _ q2026 _ q2055 q2056 _ _ _ (@Cash.Proof.aj ℝ _ q2026 q2055) (@Cash.Proof.left0 ℝ _ _ q2037 q2056 _ _
       (@Cash.Proof.aj ℝ _ _ q2056) (@Cash.Proof.aj ℝ _ _ q2037)) (@Cash.Proof.aj ℝ _ _ _))
     have q2059 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1262
     have q2060 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1260
     let q2061 := Cash.Proof.pre (Cash.L.Lg q1262) 1 Cash.Proof.eps
     have q2062 := @Cash.Proof.aLeaf ℝ q10 q2061 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2063 := @Cash.Proof.cLeaf ℝ q10 q2061 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q2064 := Cash.Proof.pre (Cash.L.Lg q1260) 1 Cash.Proof.eps
     let q2065 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2064
     have q2066 := Cash.Proof.left1 _ _ _ _ _ q2063 (@Cash.Proof.azr ℝ q10 q2065)
     have q2067 := Cash.L.sqLinked _ _ _ _ _ _ q2059 q2060 q1271 q2062 q2066
     have q2068 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨15360000, 0, 0⟩) (⟨15360000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q2064) (@Eq.refl Bool true)
     have q2069 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨15360000, 0, 0⟩) (⟨0, 30720000, 0⟩) (@Cash.Proof.epsR ℝ q10 q2061) (@Eq.refl Bool true)
     let q2070 := Cash.Proof.leaf ⟨15360000, 0, 0⟩ q2064
     let q2071 := Cash.Proof.leaf ⟨0, 30720000, 0⟩ q2061
     have q2072 := Cash.Proof.mulL _ _ _ _ _ _ q2068 q2069 (@Cash.Proof.aj ℝ q10 q2070 q2071)
     have q2073 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q2067)) q2072
     have q2074 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q2058 q2073 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q2037 q2070 q2071 _ _ _ (@Cash.Proof.aj ℝ _ _ q2070) (@Cash.Proof.ajs ℝ _ q2037 q2071)
       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q2075 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q10 q15) (@Cash.Proof.normAtom ℝ _ _)
     have q2076 := @Cash.Proof.aLeaf ℝ q10 q16 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2077 := @Cash.Proof.cLeaf ℝ q10 q16 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2078 := @Cash.Proof.left1 ℝ _ q901 (Cash.Proof.leaf ⟨0, 2, 0⟩ q16) (Cash.Proof.leaf ⟨2, 0, 0⟩ q16) Cash.Proof.z q901 q2077 (@Cash.Proof.azr ℝ q10 q901)
     have q2079 := Cash.L.sqLinked _ _ _ _ _ _ q2075 (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q61) q28 q2076 q2078
     have q2080 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q610) rfl
     have q2081 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨7, 0, 0⟩) (⟨0, 14, 0⟩) (@Cash.Proof.epsR ℝ q10 q16) rfl
     have q2082 := Cash.Proof.mulL _ _ _ _ _ _ q2080 q2081 (@Cash.Proof.aj ℝ _ _ _)
     have q2083 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q2079)) q2082
     have q2084 := @Cash.Proof.aLeaf ℝ q10 q1808 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2085 := @Cash.Proof.cLeaf ℝ q10 q1808 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q2086 := Cash.Proof.pre (Cash.L.Lg q518) 1 Cash.Proof.eps
     let q2087 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2086
     have q2088 := Cash.Proof.left0 _ _ _ _ _ q2085 (@Cash.Proof.azl ℝ q10 q2087)
     have q2089 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q520) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q518) q562 q2084 q2088
     have q2090 := @Cash.Proof.cLeaf ℝ q10 q2086 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2091 := Cash.Proof.both _ _ _ _ _ _ _ q2085 q2090 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2092 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1808) rfl
     have q2093 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q2086) rfl
     have q2094 := Cash.Proof.mulL _ _ _ _ _ _ q2092 q2093 (@Cash.Proof.aj ℝ _ q1812 _)
     have q2095 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl) q2094 (Cash.L.negD _ _ 4 q2091 (Cash.L.packD _ _ q2089))
     have q2096 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q1812 (Cash.Proof.leaf ⟨0, 1, 1⟩ q2086)) Cash.Proof.Kind.eq q2095
     have q2097 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 9600000000, 0⟩) (⟨0, 9600000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q1808) rfl
     have q2098 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 9600000000, 0⟩) (⟨4800000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q2086) rfl
     have q2099 := Cash.Proof.mulL _ _ _ _ _ _ q2097 q2098 (@Cash.Proof.aj ℝ _ _ _)
     have q2100 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1234
     have q2101 := @Cash.Proof.aLeaf ℝ q10 q1470 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2102 := @Cash.Proof.cLeaf ℝ q10 q1470 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q2103 := Cash.Proof.pre (Cash.L.Lg q1234) 1 Cash.Proof.eps
     let q2104 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2103
     have q2105 := Cash.Proof.left0 _ _ _ _ _ q2102 (@Cash.Proof.azl ℝ q10 q2104)
     have q2106 := Cash.L.sqLinked _ _ _ _ _ _ q1467 q2100 q1362 q2101 q2105
     have q2107 := @Cash.Proof.cLeaf ℝ q10 q2103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2108 := Cash.Proof.both _ _ _ _ _ _ _ q2102 q2107 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2109 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1470) rfl
     have q2110 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q2103) rfl
     let q2111 := Cash.Proof.leaf ⟨0, 1, 1⟩ q2103
     have q2112 := Cash.Proof.mulL _ _ _ _ _ _ q2109 q2110 (@Cash.Proof.aj ℝ q10 q1471 q2111)
     have q2113 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl) q2112 (Cash.L.negD _ _ 4 q2108 (Cash.L.packD _ _ q2106))
     have q2114 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q1471 q2111) Cash.Proof.Kind.eq q2113
     have q2115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 24576, 0⟩) (⟨0, 24576, 0⟩) (@Cash.Proof.epsR ℝ q10 q1470) rfl
     have q2116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 24576, 0⟩) (⟨12288, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q2103) rfl
     let q2117 := Cash.Proof.leaf ⟨0, 24576, 0⟩ q1470
     let q2118 := Cash.Proof.leaf ⟨12288, 0, 0⟩ q2103
     have q2119 := Cash.Proof.mulL _ _ _ _ _ _ q2115 q2116 (@Cash.Proof.aj ℝ q10 q2117 q2118)
     have q2120 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2096 q2099) (Cash.Proof.heqMul _ _ _ q2114 q2119) (@Cash.Proof.right1 ℝ _ q2117 q2118 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q2118 _ _ (@Cash.Proof.aj ℝ _ _ q2118)
       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q2117 _))
     let q2121 := Cash.Proof.leaf ⟨7, 0, 0⟩ q610
     let q2122 := Cash.Proof.node (Cash.Proof.leaf ⟨4800000000, 0, 0⟩ q2086) q2118
     let q2123 := Cash.Proof.leaf ⟨0, 9600000000, 0⟩ q1808
     let q2124 := Cash.Proof.node q2121 q2122
     have q2125 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2121 q2122) (@Cash.Proof.aj ℝ q10 q2123 q2124)
     let q2126 := Cash.Proof.node q2123 q2124
     let q2127 := Cash.Proof.leaf ⟨0, 14, 0⟩ q16
     have q2128 := Cash.Proof.left0 _ _ _ _ _ q2125 (@Cash.Proof.aj ℝ q10 q2126 q2127)
     have q2129 := @Cash.Proof.aj ℝ q10 q2117 (Cash.Proof.node q2126 q2127)
     have q2130 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q2083 q2120 (Cash.Proof.right1 _ _ _ _ _ q2128 q2129)
     let q2131 := Cash.Proof.node q2026 q2055
     let q2132 := Cash.Proof.node (Cash.Proof.node q2027 q2036) q2056
     let q2133 := Cash.Proof.node q2132 q2070
     let q2134 := Cash.Proof.node q2133 q2124
     have q2135 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2133 q2124) (@Cash.Proof.aj ℝ q10 q2123 q2134)
     let q2136 := Cash.Proof.node q2071 q2037
     let q2137 := Cash.Proof.node q2123 q2134
     let q2138 := Cash.Proof.node q2127 q2136
     have q2139 := Cash.Proof.both _ _ _ _ _ _ _ q2135 (@Cash.Proof.ajs ℝ q10 q2136 q2127) (@Cash.Proof.aj ℝ q10 q2137 q2138)
     let q2140 := Cash.Proof.node q2131 q2117
     have q2141 := @Cash.Proof.aj ℝ q10 q2140 (Cash.Proof.node q2137 q2138)
     have q2142 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2131 q2117) q2139 q2141
     have q2143 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2074 q2130 q2142
     let q2144 := Cash.Proof.node q2127 q1968
     have q2145 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q1968 q2127) (@Cash.Proof.aj ℝ q10 q1999 q2144)
     let q2146 := Cash.Proof.node q1999 q2144
     let q2147 := Cash.Proof.node q2136 q1988
     have q2148 := Cash.Proof.both _ _ _ _ _ _ _ q2145 (@Cash.Proof.ajs ℝ q10 q1988 q2136) (@Cash.Proof.aj ℝ q10 q2146 q2147)
     let q2149 := Cash.Proof.node q2146 q2147
     have q2150 := Cash.Proof.left0 _ _ _ _ _ q2148 (@Cash.Proof.aj ℝ q10 q2149 q1958)
     let q2151 := Cash.Proof.node q2009 q2134
     have q2152 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2009 q2134) (@Cash.Proof.aj ℝ q10 q2123 q2151)
     let q2153 := Cash.Proof.node q2123 q2151
     let q2154 := Cash.Proof.node q2149 q1958
     have q2155 := Cash.Proof.both _ _ _ _ _ _ _ q2152 q2150 (@Cash.Proof.aj ℝ q10 q2153 q2154)
     have q2156 := @Cash.Proof.aj ℝ q10 q2140 (Cash.Proof.node q2153 q2154)
     have q2157 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2012 q2143 (Cash.Proof.right1 _ _ _ _ _ q2155 q2156)
     have q2158 := @Cash.Proof.cLeaf ℝ q10 q1808 (⟨9600000000, 0, 0⟩) (⟨0, 9600000000, 0⟩) rfl
     have q2159 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨192000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q2160 := @Cash.Proof.aj ℝ q10 q1943 (Cash.Proof.leaf ⟨192000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q2161 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q2158 q2159) q2160
     let q2162 := Cash.Proof.node q1943 (Cash.Proof.leaf ⟨192000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q2163 := Cash.Proof.left0 _ _ _ _ _ q2161 (@Cash.Proof.aj ℝ q10 q2162 q1945)
     let q2164 := Cash.Proof.node q2162 q1945
     have q2165 := Cash.Proof.right0 _ _ _ _ _ q2163 (@Cash.Proof.aj ℝ q10 q2164 q2151)
     let q2166 := Cash.Proof.node q1920 q1958
     have q2167 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q1920 q1958) (@Cash.Proof.aj ℝ q10 q2149 q2166)
     let q2168 := Cash.Proof.node q2164 q2151
     let q2169 := Cash.Proof.node q2149 q2166
     have q2170 := Cash.Proof.both _ _ _ _ _ _ _ q2165 q2167 (@Cash.Proof.aj ℝ q10 q2168 q2169)
     let q2171 := Cash.Proof.node q2117 q1935
     have q2172 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q1935 q2117) (@Cash.Proof.aj ℝ q10 q1934 q2171)
     let q2173 := Cash.Proof.node q2131 q1937
     let q2174 := Cash.Proof.node q1934 q2171
     have q2175 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q1937 q2131) q2172 (@Cash.Proof.aj ℝ q10 q2173 q2174)
     have q2176 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q2173 q2174) (Cash.Proof.node q2168 q2169)
     let q2179 := Cash.Proof.node q614 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q1991) q218)
     have q2180 := @Cash.Proof.cLeaf ℝ q10 q613 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q2181 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1991
     have q2182 := Cash.Proof.left1 _ _ _ _ _ q216 (@Cash.Proof.azr ℝ q10 q2181)
     have q2183 := Cash.Proof.both _ _ _ _ _ _ _ q2180 q2182 (@Cash.Proof.azl ℝ q10 q2181)
     have q2184 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q58) q2075 (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q56) q33 (@Cash.Proof.aj ℝ q10 q614 q218) q2183
     have q2185 := @Cash.L.weaken ℝ _ q56 1 3 rfl (Cash.L.refute _ _ q89)
     have q2186 := @Cash.Proof.cLeaf ℝ q10 q613 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2187 := @Cash.Proof.cLeaf ℝ q10 q1991 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q2188 := @Cash.Proof.cLeaf ℝ q10 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2189 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q1991) q218 q2181 q17 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2187 q2188 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2190 := Cash.Proof.both _ _ _ _ _ _ _ q2186 q2189 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2192 := fun (q2178 : Cash.L.D q2179 3) => Cash.L.orClash _ _ _ _ q2184 q2185 (Cash.L.negD _ _ _ q2190 q2178)
     have q2193 := @Cash.L.unpackD ℝ q10 q2179 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2192)
     have q2194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q10 q613) rfl
     have q2195 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1991) rfl
     have q2196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q10 q16) rfl
     let q2197 := Cash.Proof.leaf ⟨4, 0, 0⟩ q1991
     let q2198 := Cash.Proof.leaf ⟨0, 4, 0⟩ q16
     have q2199 := Cash.Proof.mulL _ _ _ _ _ _ q2195 q2196 (@Cash.Proof.aj ℝ q10 q2197 q2198)
     let q2200 := Cash.Proof.leaf ⟨0, 4, 0⟩ q613
     have q2201 := @Cash.Proof.aj ℝ q10 q2200 (Cash.Proof.node q2197 q2198)
     have q2202 := Cash.Proof.heqMul _ _ _ q2193 (Cash.Proof.mulL _ _ _ _ _ _ q2194 q2199 q2201)
     have q2203 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q1252
     have q2204 := @Cash.Proof.aLeaf ℝ q10 q1913 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2205 := @Cash.Proof.cLeaf ℝ q10 q1913 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q2206 := Cash.Proof.pre (Cash.L.Lg q1252) 1 Cash.Proof.eps
     let q2207 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2206
     have q2208 := Cash.Proof.left0 _ _ _ _ _ q2205 (@Cash.Proof.azl ℝ q10 q2207)
     have q2209 := Cash.L.sqLinked _ _ _ _ _ _ q1909 q2203 q1289 q2204 q2208
     have q2210 := @Cash.Proof.cLeaf ℝ q10 q2206 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2211 := Cash.Proof.both _ _ _ _ _ _ _ q2205 q2210 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2212 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1913) rfl
     have q2213 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q2206) rfl
     let q2214 := Cash.Proof.leaf ⟨0, 1, 1⟩ q2206
     have q2215 := Cash.Proof.mulL _ _ _ _ _ _ q2212 q2213 (@Cash.Proof.aj ℝ q10 q1914 q2214)
     have q2216 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl) q2215 (Cash.L.negD _ _ 4 q2211 (Cash.L.packD _ _ q2209))
     have q2217 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q1914 q2214) Cash.Proof.Kind.eq q2216
     have q2218 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1920000, 0⟩) (⟨0, 1920000, 0⟩) (@Cash.Proof.epsR ℝ q10 q1913) rfl
     have q2219 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1920000, 0⟩) (⟨960000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q2206) rfl
     let q2220 := Cash.Proof.leaf ⟨0, 1920000, 0⟩ q1913
     let q2221 := Cash.Proof.leaf ⟨960000, 0, 0⟩ q2206
     have q2222 := Cash.Proof.mulL _ _ _ _ _ _ q2218 q2219 (@Cash.Proof.aj ℝ q10 q2220 q2221)
     have q2224 := @Cash.Proof.left1 ℝ _ q1104 q17 q218 Cash.Proof.z q1104 q216 (@Cash.Proof.azr ℝ q10 q1104)
     let q2229 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q690 1250 Cash.Proof.eps)
     let q2231 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q690 625 Cash.Proof.eps)
     let q2233 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q690 624 Cash.Proof.eps)
     let q2235 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q690 312 Cash.Proof.eps)
     let q2237 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q690 156 Cash.Proof.eps)
     have q2242 := fun (q2240 : Cash.L.D q1166 6) => Cash.L.Product.conflict _ _ _ q1169 _ _ _ (Cash.L.refute _ _ q1376) (Cash.L.refute _ _ q1376) q2240 rfl
     have q2243 := Cash.Proof.preB q690 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q2244 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q2243 rfl
     have q2246 := fun (q2239 : Cash.L.D q1972 6) => Cash.L.Product.conflict _ _ _ q2244 _ _ _ (Cash.L.refute _ _ q2242) (Cash.L.refute _ _ q1356) q2239 (@Eq.refl Bool true)
     have q2248 := fun (q2238 : Cash.L.D q1974 6) => Cash.L.Product.conflict _ _ _ q1977 _ _ _ (Cash.L.refute _ _ q2246) (Cash.L.refute _ _ q2246) q2238 rfl
     have q2249 := Cash.Proof.preB q690 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q2250 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q2249 rfl
     have q2252 := fun (q2236 : Cash.L.D q2237 6) => Cash.L.Product.conflict _ _ _ q2250 _ _ _ (Cash.L.refute _ _ q2248) (Cash.L.refute _ _ q2248) q2236 (@Eq.refl Bool true)
     have q2253 := Cash.Proof.preB q690 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q2254 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q2253 rfl
     have q2256 := fun (q2234 : Cash.L.D q2235 6) => Cash.L.Product.conflict _ _ _ q2254 _ _ _ (Cash.L.refute _ _ q2252) (Cash.L.refute _ _ q2252) q2234 (@Eq.refl Bool true)
     have q2257 := Cash.Proof.preB q690 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q2258 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q2257 rfl
     have q2260 := fun (q2232 : Cash.L.D q2233 6) => Cash.L.Product.conflict _ _ _ q2258 _ _ _ (Cash.L.refute _ _ q2256) (Cash.L.refute _ _ q2256) q2232 (@Eq.refl Bool true)
     have q2261 := Cash.Proof.preB q690 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q2262 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q2261 rfl
     have q2264 := fun (q2230 : Cash.L.D q2231 6) => Cash.L.Product.conflict _ _ _ q2262 _ _ _ (Cash.L.refute _ _ q2260) (Cash.L.refute _ _ q1356) q2230 (@Eq.refl Bool true)
     have q2265 := Cash.Proof.preB q690 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q2266 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q2265 rfl
     have q2268 := fun (q2228 : Cash.L.D q2229 6) => Cash.L.Product.conflict _ _ _ q2266 _ _ _ (Cash.L.refute _ _ q2264) (Cash.L.refute _ _ q2264) q2228 (@Eq.refl Bool true)
     have q2269 := Cash.Proof.preB q690 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
     have q2270 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q2269 rfl
     have q2272 := fun (q2227 : Cash.L.D q1027 6) => Cash.L.Product.conflict _ _ _ q2270 _ _ _ (Cash.L.refute _ _ q2268) (Cash.L.refute _ _ q2268) q2227 (@Eq.refl Bool true)
     have q2274 := fun (q2226 : Cash.L.D q1029 6) => Cash.L.Product.conflict _ _ _ q1032 _ _ _ (Cash.L.refute _ _ q2272) (Cash.L.refute _ _ q2272) q2226 rfl
     have q2276 := fun (q2225 : Cash.L.D q1098 6) => Cash.L.Product.conflict _ _ _ q1101 _ _ _ (Cash.L.refute _ _ q2274) (Cash.L.refute _ _ q2274) q2225 rfl
     have q2277 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q10 q690)
     have q2278 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q2277 q1358) q1362
     have q2279 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q2278 q1366) (@Cash.Proof.normAtom ℝ q10 q690) q1370
     have q2280 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q2279 q694) (@Cash.Proof.normAtom ℝ q10 q690) q1221
     have q2281 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q2280 q1169) (@Cash.Proof.normAtom ℝ q10 q690) q2244
     have q2282 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q2281 q1977) q2250
     have q2283 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q2282 q2254) q2258
     have q2284 := Cash.Proof.powSucc _ _ _ _ _ q2283 (@Cash.Proof.normAtom ℝ q10 q690) q2262
     have q2285 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q2284 q2266) q2270
     have q2286 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q2285 q1032) q1101
     have q2287 := @Cash.Proof.cLeaf ℝ q10 q1097 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2288 := @Cash.Proof.normNeg ℝ _ (q690 ^ 10000 :) q1098 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1097) q2286 q2287
     have q2289 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q15) q2288 (@Cash.Proof.ajs ℝ _ q64 _)
     have q2290 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q2289 (And.left (And.right (And.right (And.right q78))))
     have q2291 := @Cash.Proof.cLeaf ℝ q10 q1097 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q2292 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q1097) q64 q1098 (Cash.Proof.leaf ⟨0, 1, 0⟩ q63) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2291 q211 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2293 := @Cash.Proof.cLeaf ℝ q10 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q2294 := @Cash.Proof.left1 ℝ _ q1098 (Cash.Proof.leaf ⟨0, 1, 0⟩ q63) q64 Cash.Proof.z q1098 q2293 (@Cash.Proof.azr ℝ q10 q1098)
     have q2296 := fun (q2223 : Cash.L.D (Cash.Proof.node q1104 q17) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q1099 q2075 q2294 q2224 _ _ 6 _ (Cash.L.refute _ _ q2276) (@Cash.L.topD ℝ q10 q64) (Cash.L.negD _ _ 5 q2292
       (Cash.L.packD _ _ q2290)) q2223 (@Eq.refl Bool true)
     have q2297 := Cash.L.negD _ _ _ (@Cash.Proof.both ℝ _ q1104 q17 _ q218 _ _ _ q1107 q216 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) (Cash.L.refute _ _ q2296)
     have q2298 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q1103) q218) Cash.Proof.Kind.ge q2297
     have q2299 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) (@Cash.Proof.epsR ℝ q10 q1103) rfl
     have q2300 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q16) rfl
     have q2301 := Cash.Proof.mulL _ _ _ _ _ _ q2299 q2300 (@Cash.Proof.aj ℝ _ _ _)
     have q2302 := Cash.Proof.hmul _ _ _ _ _ q2298 (@Cash.Proof.hpos ℝ q10 (⟨6, 0, 0⟩) rfl) q2301
     have q2303 := Cash.Proof.both _ _ _ _ _ _ _ q1199 q216 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2305 := Cash.Proof.left1 _ _ _ _ _ q216 (@Cash.Proof.azr ℝ q10 q1187)
     have q2309 := @Cash.Proof.cLeaf ℝ q10 q1184 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2310 := @Cash.Proof.normNeg ℝ _ (q835 * Real.log 2) q1185 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1184) q850 q2309
     have q2311 := @Cash.Proof.ajs ℝ q10 q64 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1184)
     have q2312 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q15) q2310 q2311
     have q2313 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q2312 (width t)
     have q2314 := @Cash.Proof.cLeaf ℝ q10 q1184 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q2315 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q1184) q64 q1185 (Cash.Proof.leaf ⟨0, 1, 0⟩ q63) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2314 q211 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2320 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q17 _ (@Cash.Proof.normNeg ℝ _ _ q1517 _ (@Cash.Proof.normAtom ℝ q10 (Real.log q7)) q1527) (@Cash.Proof.normNeg ℝ _ _ q218 q17
       (@Cash.Proof.normAtom ℝ _ _) q2188) (@Cash.Proof.ajs ℝ _ _ q17)) (And.right (And.right (Cash.L.Rules.inv q7)))
     have q2321 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ q17 _ q218 q1517 _ _ _ q216 q1520 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) (Cash.L.packD _ _ q2320)
     have q2322 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q218 q1517) Cash.Proof.Kind.eq q2321
     have q2323 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q16) rfl
     have q2324 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1516) rfl
     let q2325 := Cash.Proof.leaf ⟨10, 0, 0⟩ q1516
     have q2326 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨10, 0, 0⟩ q16) q2325
     have q2327 := Cash.Proof.heqMul _ _ _ q2322 (Cash.Proof.mulL _ _ _ _ _ _ q2323 q2324 q2326)
     have q2328 := @Cash.Proof.aLeaf ℝ q10 q16 (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨11, 0, 0⟩) rfl
     let q2329 := Cash.Proof.leaf ⟨11, 0, 0⟩ q16
     have q2330 := Cash.Proof.right0 _ _ _ _ _ q2328 (@Cash.Proof.aj ℝ q10 q2329 q2325)
     have q2331 := @Cash.Proof.aj ℝ q10 q1202 (Cash.Proof.node q2329 q2325)
     let q2333 := Cash.Proof.leaf ⟨0, 6, 0⟩ q1103
     have q2334 := @Cash.Proof.aLeaf ℝ q10 q16 (⟨6, 0, 0⟩) (⟨11, 0, 0⟩) (⟨17, 0, 0⟩) rfl
     let q2335 := Cash.Proof.leaf ⟨17, 0, 0⟩ q16
     have q2336 := Cash.Proof.right0 _ _ _ _ _ q2334 (@Cash.Proof.aj ℝ q10 q2335 q2325)
     have q2337 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q1202 q2333) (Cash.Proof.node q2335 q2325)
     have q2338 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q2333 q1202) q2336 q2337
     have q2341 := @Cash.Proof.aLeaf ℝ q10 q16 (⟨0, 4, 0⟩) (⟨17, 0, 0⟩) (⟨13, 0, 0⟩) rfl
     let q2342 := Cash.Proof.leaf ⟨13, 0, 0⟩ q16
     have q2343 := Cash.Proof.right0 _ _ _ _ _ q2341 (@Cash.Proof.aj ℝ q10 q2342 q2325)
     let q2344 := Cash.Proof.node q2342 q2325
     have q2345 := Cash.Proof.right1 _ _ _ _ _ q2343 (@Cash.Proof.aj ℝ q10 q2221 q2344)
     let q2346 := Cash.Proof.node q2221 q2344
     have q2347 := Cash.Proof.left1 _ _ _ _ _ q2345 (@Cash.Proof.aj ℝ q10 q2197 q2346)
     let q2348 := Cash.Proof.node q2197 q2346
     have q2349 := Cash.Proof.right1 _ _ _ _ _ q2347 (@Cash.Proof.aj ℝ q10 q2220 q2348)
     let q2350 := Cash.Proof.node q2200 q1202
     have q2351 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2200 q1202) (@Cash.Proof.aj ℝ q10 q2350 q2333)
     let q2352 := Cash.Proof.node q2350 q2333
     have q2353 := @Cash.Proof.aj ℝ q10 q2352 (Cash.Proof.node q2220 q2348)
     let q2356 := Cash.Proof.pre (Cash.L.Lg q2231) 1 Cash.Proof.eps
     let q2357 := Cash.Proof.pre (Cash.L.Lg q2233) 1 Cash.Proof.eps
     let q2358 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2357
     let q2359 := Cash.Proof.node q1217 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q2356) q2358)
     have q2360 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q2233
     have q2361 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q2231
     have q2362 := @Cash.Proof.cLeaf ℝ q10 q2357 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q2363 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2356
     have q2364 := Cash.Proof.left1 _ _ _ _ _ q2362 (@Cash.Proof.azr ℝ q10 q2363)
     have q2365 := Cash.Proof.both _ _ _ _ _ _ _ q1222 q2364 (@Cash.Proof.azl ℝ q10 q2363)
     have q2366 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q2360 q1219 q2361 q2262 (@Cash.Proof.ajs ℝ q10 q2358 q1217) q2365
     have q2367 := @Cash.L.weaken ℝ _ q2231 1 3 rfl (Cash.L.refute _ _ q2264)
     have q2368 := @Cash.Proof.cLeaf ℝ q10 q2356 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q2369 := @Cash.Proof.cLeaf ℝ q10 q2357 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2370 := Cash.Proof.both _ _ _ _ _ _ _ q2368 q2369 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2371 := Cash.Proof.both _ _ _ _ _ _ _ q1378 q2370 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2373 := fun (q2355 : Cash.L.D q2359 3) => Cash.L.orClash _ _ _ _ q2366 q2367 (Cash.L.negD _ _ _ q2371 q2355)
     have q2374 := @Cash.L.unpackD ℝ q10 q2359 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2373)
     have q2375 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 96, 0⟩) (⟨0, 96, 0⟩) (@Cash.Proof.epsR ℝ q10 q1216) rfl
     have q2376 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 96, 0⟩) (⟨96, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q2356) rfl
     have q2377 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 96, 0⟩) (⟨0, 96, 0⟩) (@Cash.Proof.epsR ℝ q10 q2357) rfl
     have q2378 := Cash.Proof.mulL _ _ _ _ _ _ q2376 q2377 (@Cash.Proof.aj ℝ _ _ _)
     let q2379 := Cash.Proof.leaf ⟨0, 96, 0⟩ q1216
     let q2380 := Cash.Proof.leaf ⟨96, 0, 0⟩ q2356
     let q2381 := Cash.Proof.leaf ⟨0, 96, 0⟩ q2357
     have q2382 := @Cash.Proof.aj ℝ q10 q2379 (Cash.Proof.node q2380 q2381)
     have q2383 := Cash.Proof.heqMul _ _ _ q2374 (Cash.Proof.mulL _ _ _ _ _ _ q2375 q2378 q2382)
     have q2384 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q2237
     have q2385 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q2235
     let q2386 := Cash.Proof.pre (Cash.L.Lg q2237) 1 Cash.Proof.eps
     have q2387 := @Cash.Proof.aLeaf ℝ q10 q2386 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2388 := @Cash.Proof.cLeaf ℝ q10 q2386 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q2389 := Cash.Proof.pre (Cash.L.Lg q2235) 1 Cash.Proof.eps
     let q2390 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2389
     have q2391 := Cash.Proof.left1 _ _ _ _ _ q2388 (@Cash.Proof.azr ℝ q10 q2390)
     have q2392 := Cash.L.sqLinked _ _ _ _ _ _ q2384 q2385 q2254 q2387 q2391
     have q2393 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨192, 0, 0⟩) (⟨192, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q2389) (@Eq.refl Bool true)
     have q2394 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨192, 0, 0⟩) (⟨0, 384, 0⟩) (@Cash.Proof.epsR ℝ q10 q2386) (@Eq.refl Bool true)
     let q2395 := Cash.Proof.leaf ⟨192, 0, 0⟩ q2389
     let q2396 := Cash.Proof.leaf ⟨0, 384, 0⟩ q2386
     have q2397 := Cash.Proof.mulL _ _ _ _ _ _ q2393 q2394 (@Cash.Proof.aj ℝ q10 q2395 q2396)
     have q2398 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q2392)) q2397
     let q2399 := Cash.Proof.node q2380 q2395
     have q2400 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2380 q2395) (@Cash.Proof.aj ℝ q10 q2399 q2381)
     let q2401 := Cash.Proof.node q2399 q2381
     have q2402 := Cash.Proof.right0 _ _ _ _ _ q2400 (@Cash.Proof.aj ℝ q10 q2401 q2396)
     have q2403 := @Cash.Proof.aj ℝ q10 q2379 (Cash.Proof.node q2401 q2396)
     have q2404 := Cash.Proof.hadd _ _ _ _ _ q2383 q2398 (Cash.Proof.left1 _ _ _ _ _ q2402 q2403)
     let q2405 := Cash.Proof.node q2348 q2399
     have q2406 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2348 q2399) (@Cash.Proof.aj ℝ q10 q2405 q2381)
     let q2407 := Cash.Proof.node q2405 q2381
     have q2408 := Cash.Proof.right0 _ _ _ _ _ q2406 (@Cash.Proof.aj ℝ q10 q2407 q2396)
     let q2409 := Cash.Proof.node q2379 q2220
     let q2410 := Cash.Proof.node q2407 q2396
     have q2411 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q2220 q2379) q2408 (@Cash.Proof.aj ℝ q10 q2409 q2410)
     have q2412 := @Cash.Proof.aj ℝ q10 q2352 (Cash.Proof.node q2409 q2410)
     have q2414 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q2229
     have q2415 := @Cash.Proof.aLeaf ℝ q10 q2356 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2416 := @Cash.Proof.cLeaf ℝ q10 q2356 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q2417 := Cash.Proof.pre (Cash.L.Lg q2229) 1 Cash.Proof.eps
     let q2418 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2417
     have q2419 := Cash.Proof.left0 _ _ _ _ _ q2416 (@Cash.Proof.azl ℝ q10 q2418)
     have q2420 := Cash.L.sqLinked _ _ _ _ _ _ q2361 q2414 q2266 q2415 q2419
     have q2421 := @Cash.Proof.cLeaf ℝ q10 q2417 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2422 := Cash.Proof.both _ _ _ _ _ _ _ q2416 q2421 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2423 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q2356) rfl
     have q2424 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q2417) rfl
     have q2425 := Cash.Proof.mulL _ _ _ _ _ _ q2423 q2424 (@Cash.Proof.aj ℝ _ q2363 _)
     have q2426 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl) q2425 (Cash.L.negD _ _ 4 q2422 (Cash.L.packD _ _ q2420))
     have q2427 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q2363 (Cash.Proof.leaf ⟨0, 1, 1⟩ q2417)) Cash.Proof.Kind.eq q2426
     have q2428 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 96, 0⟩) (⟨0, 96, 0⟩) (@Cash.Proof.epsR ℝ q10 q2356) rfl
     have q2429 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 96, 0⟩) (⟨48, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q2417) rfl
     have q2430 := Cash.Proof.mulL _ _ _ _ _ _ q2428 q2429 (@Cash.Proof.aj ℝ _ _ _)
     have q2431 := @Cash.Proof.aLeaf ℝ q10 q1784 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2432 := @Cash.Proof.cLeaf ℝ q10 q1784 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q2433 := Cash.Proof.pre (Cash.L.Lg q761) 1 Cash.Proof.eps
     let q2434 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2433
     have q2435 := Cash.Proof.left0 _ _ _ _ _ q2432 (@Cash.Proof.azl ℝ q10 q2434)
     have q2436 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q763) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q761) q772 q2431 q2435
     have q2437 := @Cash.Proof.cLeaf ℝ q10 q2433 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2438 := Cash.Proof.both _ _ _ _ _ _ _ q2432 q2437 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2439 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1784) rfl
     have q2440 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q2433) rfl
     have q2441 := Cash.Proof.mulL _ _ _ _ _ _ q2439 q2440 (@Cash.Proof.aj ℝ _ q1785 _)
     have q2442 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl) q2441 (Cash.L.negD _ _ 4 q2438 (Cash.L.packD _ _ q2436))
     have q2443 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q1785 (Cash.Proof.leaf ⟨0, 1, 1⟩ q2433)) Cash.Proof.Kind.eq q2442
     have q2444 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 245760000, 0⟩) (⟨0, 245760000, 0⟩) (@Cash.Proof.epsR ℝ q10 q1784) rfl
     have q2445 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 245760000, 0⟩) (⟨122880000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q2433) rfl
     have q2446 := Cash.Proof.mulL _ _ _ _ _ _ q2444 q2445 (@Cash.Proof.aj ℝ _ _ _)
     have q2447 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2427 q2430) (Cash.Proof.heqMul _ _ _ q2443 q2446) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ _))
     let q2449 := Cash.Proof.node q598 (Cash.Proof.node q2207 (Cash.Proof.leaf ⟨0, 1, 0⟩ q907))
     have q2450 := @Cash.Proof.cLeaf ℝ q10 q2206 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q2451 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q907)
     have q2452 := Cash.Proof.both _ _ _ _ _ _ _ q601 (Cash.Proof.left0 _ _ _ _ _ q2450 q2451) q2451
     have q2453 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q2203 (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q511) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q903) q1293 (@Cash.Proof.ajs ℝ q10 q2207 q598) q2452
     have q2454 := @Cash.L.weaken ℝ _ q903 1 3 rfl (Cash.L.refute _ _ q1295)
     have q2455 := @Cash.Proof.cLeaf ℝ q10 q907 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q2456 := @Cash.Proof.both ℝ _ q2207 (Cash.Proof.leaf ⟨0, 1, 0⟩ q907) (Cash.Proof.leaf ⟨0, 1, 0⟩ q2206) (Cash.Proof.leaf ⟨1, 0, 0⟩ q907) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2210 q2455 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2457 := Cash.Proof.both _ _ _ _ _ _ _ q783 q2456 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2459 := fun (q2448 : Cash.L.D q2449 3) => Cash.L.orClash _ _ _ _ q2453 q2454 (Cash.L.negD _ _ _ q2457 q2448)
     have q2460 := @Cash.L.unpackD ℝ q10 q2449 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2459)
     have q2461 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 960000, 0⟩) (⟨0, 960000, 0⟩) (@Cash.Proof.epsR ℝ q10 q512) rfl
     have q2462 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 960000, 0⟩) (⟨0, 960000, 0⟩) (@Cash.Proof.epsR ℝ q10 q2206) rfl
     have q2463 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 960000, 0⟩) (⟨960000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q907) rfl
     let q2464 := Cash.Proof.leaf ⟨0, 960000, 0⟩ q2206
     let q2465 := Cash.Proof.leaf ⟨960000, 0, 0⟩ q907
     have q2466 := Cash.Proof.mulL _ _ _ _ _ _ q2462 q2463 (@Cash.Proof.aj ℝ q10 q2464 q2465)
     have q2467 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 960000, 0⟩ q512) (Cash.Proof.node q2464 q2465)
     have q2468 := Cash.Proof.heqMul _ _ _ q2460 (Cash.Proof.mulL _ _ _ _ _ _ q2461 q2466 q2467)
     let q2470 := Cash.Proof.node (Cash.Proof.node q262 q598) (Cash.Proof.leaf ⟨0, 1, 0⟩ q2061)
     have q2471 := @Cash.Proof.cLeaf ℝ q10 q261 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q2472 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q261) (Cash.Proof.leaf ⟨0, 1, 0⟩ q512) q262 q598 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2471 q601 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2473 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q2061)
     have q2474 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q255) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q511) q2059 q1267 (@Cash.Proof.aj ℝ q10 q262 q598) (Cash.Proof.left0 _ _ _ _ _ q2472 q2473)
     have q2475 := @Cash.L.weaken ℝ _ q1262 1 3 rfl (Cash.L.refute _ _ q1269)
     have q2476 := @Cash.Proof.cLeaf ℝ q10 q2061 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q2477 := @Cash.Proof.cLeaf ℝ q10 q261 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2478 := @Cash.Proof.both ℝ _ q262 q598 (Cash.Proof.leaf ⟨0, 1, 0⟩ q261) (Cash.Proof.leaf ⟨0, 1, 0⟩ q512) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2477 q783 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2479 := Cash.Proof.both _ _ _ _ _ _ _ q2478 q2476 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2481 := fun (q2469 : Cash.L.D q2470 3) => Cash.L.orClash _ _ _ _ q2474 q2475 (Cash.L.negD _ _ _ q2479 q2469)
     have q2482 := @Cash.L.unpackD ℝ q10 q2470 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2481)
     have q2483 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 30720000, 0⟩) (⟨30720000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q2061) rfl
     have q2484 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 30720000, 0⟩) (⟨0, 30720000, 0⟩) (@Cash.Proof.epsR ℝ q10 q261) rfl
     have q2485 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 30720000, 0⟩) (⟨0, 30720000, 0⟩) (@Cash.Proof.epsR ℝ q10 q512) rfl
     let q2486 := Cash.Proof.leaf ⟨0, 30720000, 0⟩ q261
     let q2487 := Cash.Proof.leaf ⟨0, 30720000, 0⟩ q512
     have q2488 := Cash.Proof.mulL _ _ _ _ _ _ q2484 q2485 (@Cash.Proof.aj ℝ q10 q2486 q2487)
     let q2489 := Cash.Proof.leaf ⟨30720000, 0, 0⟩ q2061
     have q2490 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q2486 q2487) q2489
     have q2491 := Cash.Proof.heqMul _ _ _ q2482 (Cash.Proof.mulL _ _ _ _ _ _ q2488 q2483 q2490)
     have q2492 := @Cash.Proof.aLeaf ℝ q10 q512 (⟨0, 960000, 0⟩) (⟨0, 30720000, 0⟩) (⟨0, 31680000, 0⟩) rfl
     let q2493 := Cash.Proof.leaf ⟨0, 31680000, 0⟩ q512
     have q2494 := Cash.Proof.right1 _ _ _ _ _ q2492 (@Cash.Proof.aj ℝ q10 q2486 q2493)
     let q2495 := Cash.Proof.node q2465 q2489
     have q2496 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2465 q2489) (@Cash.Proof.aj ℝ q10 q2464 q2495)
     let q2497 := Cash.Proof.node q2486 q2493
     have q2498 := @Cash.Proof.aj ℝ q10 q2497 (Cash.Proof.node q2464 q2495)
     have q2499 := Cash.Proof.hadd _ _ _ _ _ q2468 q2491 (Cash.Proof.both _ _ _ _ _ _ _ q2494 q2496 q2498)
     let q2500 := Cash.Proof.leaf ⟨0, 96, 0⟩ q2356
     let q2501 := Cash.Proof.leaf ⟨122880000, 0, 0⟩ q2433
     let q2502 := Cash.Proof.node (Cash.Proof.leaf ⟨48, 0, 0⟩ q2417) q2501
     let q2503 := Cash.Proof.node q2464 q2500
     let q2504 := Cash.Proof.node q2502 q2495
     have q2505 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q2500 q2464) (@Cash.Proof.aj ℝ q10 q2502 q2495) (@Cash.Proof.aj ℝ q10 q2503 q2504)
     let q2506 := Cash.Proof.leaf ⟨0, 245760000, 0⟩ q1784
     let q2507 := Cash.Proof.node q2503 q2504
     have q2508 := Cash.Proof.left1 _ _ _ _ _ q2505 (@Cash.Proof.aj ℝ q10 q2506 q2507)
     have q2509 := @Cash.Proof.aj ℝ q10 q2497 (Cash.Proof.node q2506 q2507)
     have q2510 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2447 q2499 (Cash.Proof.right1 _ _ _ _ _ q2508 q2509)
     have q2511 := @Cash.Proof.aLeaf ℝ q10 q2086 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2512 := @Cash.Proof.cLeaf ℝ q10 q2086 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2513 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q2029)
     have q2514 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q518) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q516) q566 q2511 (Cash.Proof.left0 _ _ _ _ _ q2512 q2513)
     have q2515 := @Cash.Proof.cLeaf ℝ q10 q2029 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2516 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q2086) (Cash.Proof.leaf ⟨1, 0, 0⟩ q2029) (Cash.Proof.leaf ⟨2, 0, 0⟩ q2086) (Cash.Proof.leaf ⟨0, 1, 0⟩ q2029) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2512 q2515
       (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2517 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q2086) rfl
     have q2518 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q2029) rfl
     let q2519 := Cash.Proof.leaf ⟨0, 1, 1⟩ q2029
     have q2520 := Cash.Proof.mulL _ _ _ _ _ _ q2517 q2518 (@Cash.Proof.aj ℝ q10 q2087 q2519)
     have q2521 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl) q2520 (Cash.L.negD _ _ 4 q2516 (Cash.L.packD _ _ q2514))
     have q2522 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q2087 q2519) Cash.Proof.Kind.eq q2521
     have q2523 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4800000000, 0⟩) (⟨0, 4800000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q2086) rfl
     have q2524 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4800000000, 0⟩) (⟨2400000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q2029) rfl
     let q2525 := Cash.Proof.leaf ⟨0, 4800000000, 0⟩ q2086
     let q2526 := Cash.Proof.leaf ⟨2400000000, 0, 0⟩ q2029
     have q2527 := Cash.Proof.mulL _ _ _ _ _ _ q2523 q2524 (@Cash.Proof.aj ℝ q10 q2525 q2526)
     have q2528 := @Cash.Proof.aLeaf ℝ q10 q1653 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2529 := @Cash.Proof.cLeaf ℝ q10 q1653 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q2530 := Cash.Proof.pre (Cash.L.Lg q305) 1 Cash.Proof.eps
     let q2531 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2530
     have q2532 := Cash.Proof.left0 _ _ _ _ _ q2529 (@Cash.Proof.azl ℝ q10 q2531)
     have q2533 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q307) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q305) q431 q2528 q2532
     have q2534 := @Cash.Proof.cLeaf ℝ q10 q2530 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2535 := Cash.Proof.both _ _ _ _ _ _ _ q2529 q2534 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2536 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1653) rfl
     have q2537 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q2530) rfl
     let q2538 := Cash.Proof.leaf ⟨0, 1, 1⟩ q2530
     have q2539 := Cash.Proof.mulL _ _ _ _ _ _ q2536 q2537 (@Cash.Proof.aj ℝ q10 q1654 q2538)
     have q2540 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl) q2539 (Cash.L.negD _ _ 4 q2535 (Cash.L.packD _ _ q2533))
     have q2541 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q1654 q2538) Cash.Proof.Kind.eq q2540
     have q2542 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1228800000000, 0⟩) (⟨0, 1228800000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q1653) rfl
     have q2543 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1228800000000, 0⟩) (⟨614400000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q2530) rfl
     let q2544 := Cash.Proof.leaf ⟨0, 1228800000000, 0⟩ q1653
     let q2545 := Cash.Proof.leaf ⟨614400000000, 0, 0⟩ q2530
     have q2546 := Cash.Proof.mulL _ _ _ _ _ _ q2542 q2543 (@Cash.Proof.aj ℝ q10 q2544 q2545)
     have q2547 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2522 q2527) (Cash.Proof.heqMul _ _ _ q2541 q2546) (@Cash.Proof.right1 ℝ _ q2544 q2545 _ _ _ (@Cash.Proof.left1 ℝ _ q2525 q2526 q2545 _ _ (@Cash.Proof.aj ℝ _ q2526 q2545)
       (@Cash.Proof.aj ℝ _ q2525 _)) (@Cash.Proof.aj ℝ _ q2544 _))
     let q2548 := Cash.Proof.node q2526 q2545
     let q2549 := Cash.Proof.node q2504 q2548
     have q2550 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2504 q2548) (@Cash.Proof.aj ℝ q10 q2503 q2549)
     let q2551 := Cash.Proof.node q2506 q2525
     let q2552 := Cash.Proof.node q2503 q2549
     have q2553 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2506 q2525) q2550 (@Cash.Proof.aj ℝ q10 q2551 q2552)
     have q2554 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q2497 q2544) (Cash.Proof.node q2551 q2552)
     have q2555 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2497 q2544) q2553 q2554
     have q2556 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2510 q2547 q2555
     have q2557 := @Cash.Proof.aLeaf ℝ q10 q910 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2558 := @Cash.Proof.cLeaf ℝ q10 q910 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2559 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1424)
     have q2560 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q904) q1422 q1299 q2557 (Cash.Proof.left0 _ _ _ _ _ q2558 q2559)
     have q2561 := @Cash.Proof.cLeaf ℝ q10 q1424 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2562 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q910) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1424) (Cash.Proof.leaf ⟨2, 0, 0⟩ q910) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1424) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2558 q2561
       (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2563 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q910) rfl
     have q2564 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q1424) rfl
     let q2565 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1424
     have q2566 := Cash.Proof.mulL _ _ _ _ _ _ q2563 q2564 (@Cash.Proof.aj ℝ q10 q911 q2565)
     have q2567 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl) q2566 (Cash.L.negD _ _ 4 q2562 (Cash.L.packD _ _ q2560))
     have q2568 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q911 q2565) Cash.Proof.Kind.eq q2567
     have q2569 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 480000, 0⟩) (⟨0, 480000, 0⟩) (@Cash.Proof.epsR ℝ q10 q910) rfl
     have q2570 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 480000, 0⟩) (⟨240000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1424) rfl
     let q2571 := Cash.Proof.leaf ⟨0, 480000, 0⟩ q910
     let q2572 := Cash.Proof.leaf ⟨240000, 0, 0⟩ q1424
     have q2573 := Cash.Proof.mulL _ _ _ _ _ _ q2569 q2570 (@Cash.Proof.aj ℝ q10 q2571 q2572)
     let q2575 := Cash.Proof.node q1174 (Cash.Proof.node q1217 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1978))
     have q2576 := @Cash.Proof.cLeaf ℝ q10 q1173 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q2577 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1978)
     have q2578 := Cash.Proof.both _ _ _ _ _ _ _ q2576 (Cash.Proof.left0 _ _ _ _ _ q1222 q2577) q2577
     have q2579 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q1167 q1219 q1973 q2244 (@Cash.Proof.aj ℝ q10 q1174 q1217) q2578
     have q2580 := @Cash.L.weaken ℝ _ q1972 1 3 rfl (Cash.L.refute _ _ q2246)
     have q2581 := @Cash.Proof.cLeaf ℝ q10 q1173 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2582 := @Cash.Proof.cLeaf ℝ q10 q1978 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q2583 := @Cash.Proof.both ℝ _ q1217 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1978) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1216) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1978) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1378 q2582 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2584 := Cash.Proof.both _ _ _ _ _ _ _ q2581 q2583 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2586 := fun (q2574 : Cash.L.D q2575 3) => Cash.L.orClash _ _ _ _ q2579 q2580 (Cash.L.negD _ _ _ q2584 q2574)
     have q2587 := @Cash.L.unpackD ℝ q10 q2575 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2586)
     have q2588 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1536, 0⟩) (⟨0, 1536, 0⟩) (@Cash.Proof.epsR ℝ q10 q1173) rfl
     have q2589 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1536, 0⟩) (⟨0, 1536, 0⟩) (@Cash.Proof.epsR ℝ q10 q1216) rfl
     have q2590 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1536, 0⟩) (⟨1536, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1978) rfl
     let q2591 := Cash.Proof.leaf ⟨0, 1536, 0⟩ q1216
     let q2592 := Cash.Proof.leaf ⟨1536, 0, 0⟩ q1978
     have q2593 := Cash.Proof.mulL _ _ _ _ _ _ q2589 q2590 (@Cash.Proof.aj ℝ q10 q2591 q2592)
     let q2594 := Cash.Proof.leaf ⟨0, 1536, 0⟩ q1173
     have q2595 := @Cash.Proof.aj ℝ q10 q2594 (Cash.Proof.node q2591 q2592)
     have q2596 := Cash.Proof.heqMul _ _ _ q2587 (Cash.Proof.mulL _ _ _ _ _ _ q2588 q2593 q2595)
     have q2597 := @Cash.Proof.aLeaf ℝ q10 q2389 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2598 := @Cash.Proof.cLeaf ℝ q10 q2389 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2599 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q2389) q2358 (Cash.Proof.leaf ⟨2, 0, 0⟩ q2389) Cash.Proof.z q2358 q2598 (@Cash.Proof.azl ℝ q10 q2358)
     have q2600 := Cash.L.sqLinked _ _ _ _ _ _ q2385 q2360 q2258 q2597 q2599
     have q2601 := Cash.Proof.both _ _ _ _ _ _ _ q2598 q2369 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2602 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q2389) rfl
     have q2603 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q2357) rfl
     let q2604 := Cash.Proof.leaf ⟨0, 1, 1⟩ q2357
     have q2605 := Cash.Proof.mulL _ _ _ _ _ _ q2602 q2603 (@Cash.Proof.aj ℝ q10 q2390 q2604)
     have q2606 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl) q2605 (Cash.L.negD _ _ 4 q2601 (Cash.L.packD _ _ q2600))
     have q2607 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q2390 q2604) Cash.Proof.Kind.eq q2606
     have q2608 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 192, 0⟩) (⟨0, 192, 0⟩) (@Cash.Proof.epsR ℝ q10 q2389) rfl
     have q2609 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 192, 0⟩) (⟨96, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q2357) rfl
     let q2610 := Cash.Proof.leaf ⟨0, 192, 0⟩ q2389
     let q2611 := Cash.Proof.leaf ⟨96, 0, 0⟩ q2357
     have q2612 := Cash.Proof.mulL _ _ _ _ _ _ q2608 q2609 (@Cash.Proof.aj ℝ q10 q2610 q2611)
     let q2613 := Cash.Proof.node q2592 q2611
     have q2614 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2592 q2611) (@Cash.Proof.aj ℝ q10 q2610 q2613)
     let q2615 := Cash.Proof.node q2610 q2613
     have q2616 := Cash.Proof.left1 _ _ _ _ _ q2614 (@Cash.Proof.aj ℝ q10 q2591 q2615)
     have q2617 := @Cash.Proof.aj ℝ q10 q2594 (Cash.Proof.node q2591 q2615)
     have q2618 := Cash.Proof.hadd _ _ _ _ _ q2596 (Cash.Proof.heqMul _ _ _ q2607 q2612) (Cash.Proof.left1 _ _ _ _ _ q2616 q2617)
     let q2619 := Cash.Proof.node q2572 q2613
     have q2620 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2572 q2613) (@Cash.Proof.aj ℝ q10 q2610 q2619)
     let q2621 := Cash.Proof.node q2610 q2619
     have q2622 := Cash.Proof.right1 _ _ _ _ _ q2620 (@Cash.Proof.aj ℝ q10 q2591 q2621)
     let q2623 := Cash.Proof.node q2571 q2594
     have q2624 := @Cash.Proof.aj ℝ q10 q2623 (Cash.Proof.node q2591 q2621)
     have q2625 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2571 q2594) q2622 q2624
     have q2626 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q2568 q2573) q2618 q2625
     have q2627 := @Cash.Proof.aLeaf ℝ q10 q2417 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2628 := @Cash.Proof.cLeaf ℝ q10 q2417 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2629 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1033)
     have q2630 := Cash.L.sqLinked _ _ _ _ _ _ q2414 q1028 q2270 q2627 (Cash.Proof.left0 _ _ _ _ _ q2628 q2629)
     have q2631 := @Cash.Proof.cLeaf ℝ q10 q1033 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2632 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q2417) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1033) (Cash.Proof.leaf ⟨2, 0, 0⟩ q2417) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1033) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2628 q2631
       (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2633 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q2417) rfl
     have q2634 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q1033) rfl
     let q2635 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1033
     have q2636 := Cash.Proof.mulL _ _ _ _ _ _ q2633 q2634 (@Cash.Proof.aj ℝ q10 q2418 q2635)
     have q2637 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl) q2636 (Cash.L.negD _ _ 4 q2632 (Cash.L.packD _ _ q2630))
     have q2638 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q2418 q2635) Cash.Proof.Kind.eq q2637
     have q2639 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 48, 0⟩) (⟨0, 48, 0⟩) (@Cash.Proof.epsR ℝ q10 q2417) rfl
     have q2640 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 48, 0⟩) (⟨24, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1033) rfl
     let q2641 := Cash.Proof.leaf ⟨0, 48, 0⟩ q2417
     let q2642 := Cash.Proof.leaf ⟨24, 0, 0⟩ q1033
     have q2643 := Cash.Proof.mulL _ _ _ _ _ _ q2639 q2640 (@Cash.Proof.aj ℝ q10 q2641 q2642)
     let q2644 := Cash.Proof.node q2619 q2642
     have q2645 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2619 q2642) (@Cash.Proof.aj ℝ q10 q2641 q2644)
     let q2646 := Cash.Proof.node q2641 q2644
     have q2647 := Cash.Proof.left1 _ _ _ _ _ q2645 (@Cash.Proof.aj ℝ q10 q2610 q2646)
     let q2648 := Cash.Proof.node q2610 q2646
     have q2649 := Cash.Proof.left1 _ _ _ _ _ q2647 (@Cash.Proof.aj ℝ q10 q2591 q2648)
     have q2650 := @Cash.Proof.aj ℝ q10 q2623 (Cash.Proof.node q2591 q2648)
     have q2651 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q2626 (Cash.Proof.heqMul _ _ _ q2638 q2643) (Cash.Proof.left1 _ _ _ _ _ q2649 q2650)
     have q2652 := @Cash.Proof.cLeaf ℝ q10 q2417 (⟨48, 0, 0⟩) (⟨0, 48, 0⟩) rfl
     have q2653 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨48, 0, 0⟩ q2417) q2501 q2641 Cash.Proof.z q2501 q2652 (@Cash.Proof.azl ℝ q10 q2501)
     have q2654 := Cash.Proof.left0 _ _ _ _ _ q2653 (@Cash.Proof.aj ℝ q10 q2501 q2495)
     let q2655 := Cash.Proof.node q2501 q2495
     have q2656 := Cash.Proof.left0 _ _ _ _ _ q2654 (@Cash.Proof.aj ℝ q10 q2655 q2548)
     let q2657 := Cash.Proof.node q2655 q2548
     have q2658 := Cash.Proof.right0 _ _ _ _ _ q2656 (@Cash.Proof.aj ℝ q10 q2657 q2644)
     let q2659 := Cash.Proof.node q2500 q2610
     have q2660 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2500 q2610) (@Cash.Proof.aj ℝ q10 q2464 q2659)
     let q2661 := Cash.Proof.node q2464 q2659
     let q2662 := Cash.Proof.node q2657 q2644
     have q2663 := Cash.Proof.both _ _ _ _ _ _ _ q2660 q2658 (@Cash.Proof.aj ℝ q10 q2661 q2662)
     let q2664 := Cash.Proof.node q2506 q2591
     have q2665 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2506 q2591) (@Cash.Proof.aj ℝ q10 q2664 q2525)
     let q2666 := Cash.Proof.node q2664 q2525
     let q2667 := Cash.Proof.node q2661 q2662
     have q2668 := Cash.Proof.both _ _ _ _ _ _ _ q2665 q2663 (@Cash.Proof.aj ℝ q10 q2666 q2667)
     let q2669 := Cash.Proof.node q2493 q2571
     have q2670 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2493 q2571) (@Cash.Proof.aj ℝ q10 q2486 q2669)
     let q2671 := Cash.Proof.node q2486 q2669
     let q2672 := Cash.Proof.node q2594 q2544
     have q2673 := Cash.Proof.both _ _ _ _ _ _ _ q2670 (@Cash.Proof.ajs ℝ q10 q2544 q2594) (@Cash.Proof.aj ℝ q10 q2671 q2672)
     have q2674 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q2671 q2672) (Cash.Proof.node q2666 q2667)
     have q2675 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2556 q2651 (Cash.Proof.both _ _ _ _ _ _ _ q2673 q2668 q2674)
     let q2676 := Cash.Proof.node q2493 q2200
     let q2677 := Cash.Proof.node q1202 q2571
     have q2678 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q2200 q2493) (@Cash.Proof.aj ℝ q10 q1202 q2571) (@Cash.Proof.aj ℝ q10 q2676 q2677)
     let q2679 := Cash.Proof.node q2676 q2677
     have q2680 := Cash.Proof.right1 _ _ _ _ _ q2678 (@Cash.Proof.aj ℝ q10 q2486 q2679)
     let q2681 := Cash.Proof.node q2333 q2594
     have q2682 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2333 q2594) (@Cash.Proof.aj ℝ q10 q2681 q2544)
     have q2683 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q2486 q2679) (Cash.Proof.node q2681 q2544)
     have q2684 := @Cash.Proof.aLeaf ℝ q10 q1216 (⟨0, 96, 0⟩) (⟨0, 1536, 0⟩) (⟨0, 1632, 0⟩) rfl
     let q2685 := Cash.Proof.leaf ⟨0, 1632, 0⟩ q1216
     have q2686 := Cash.Proof.right1 _ _ _ _ _ q2684 (@Cash.Proof.aj ℝ q10 q2506 q2685)
     let q2687 := Cash.Proof.node q2506 q2685
     have q2688 := Cash.Proof.left0 _ _ _ _ _ q2686 (@Cash.Proof.aj ℝ q10 q2687 q2220)
     let q2689 := Cash.Proof.node q2687 q2220
     have q2690 := Cash.Proof.right0 _ _ _ _ _ q2688 (@Cash.Proof.aj ℝ q10 q2689 q2525)
     have q2691 := @Cash.Proof.cLeaf ℝ q10 q2356 (⟨96, 0, 0⟩) (⟨0, 96, 0⟩) rfl
     have q2692 := @Cash.Proof.cLeaf ℝ q10 q2389 (⟨192, 0, 0⟩) (⟨0, 192, 0⟩) rfl
     have q2693 := @Cash.Proof.both ℝ _ q2380 q2395 q2500 q2610 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2691 q2692 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2694 := @Cash.Proof.cLeaf ℝ q10 q2206 (⟨960000, 0, 0⟩) (⟨0, 960000, 0⟩) rfl
     have q2695 := @Cash.Proof.left0 ℝ _ q2221 q2344 q2464 Cash.Proof.z q2344 q2694 (@Cash.Proof.azl ℝ q10 q2344)
     let q2696 := Cash.Proof.node q2197 q2344
     have q2697 := @Cash.Proof.left1 ℝ _ q2197 q2346 q2464 q2344 q2696 q2695 (@Cash.Proof.aj ℝ q10 q2197 q2344)
     have q2698 := Cash.Proof.both _ _ _ _ _ _ _ q2697 q2693 (@Cash.Proof.azr ℝ q10 q2696)
     have q2699 := @Cash.Proof.cLeaf ℝ q10 q2357 (⟨0, 96, 0⟩) (⟨96, 0, 0⟩) rfl
     have q2700 := @Cash.Proof.right1 ℝ _ q2592 q2611 q2381 Cash.Proof.z q2592 q2699 (@Cash.Proof.azr ℝ q10 q2592)
     let q2701 := Cash.Proof.node q2572 q2592
     have q2702 := @Cash.Proof.right1 ℝ _ q2572 q2613 q2381 q2592 q2701 q2700 (@Cash.Proof.aj ℝ q10 q2572 q2592)
     have q2703 := Cash.Proof.right0 _ _ _ _ _ q2702 (@Cash.Proof.aj ℝ q10 q2701 q2642)
     let q2704 := Cash.Proof.node q2701 q2642
     have q2705 := Cash.Proof.right1 _ _ _ _ _ q2703 (@Cash.Proof.aj ℝ q10 q2657 q2704)
     have q2706 := Cash.Proof.both _ _ _ _ _ _ _ q2698 q2705 (@Cash.Proof.aj ℝ _ q2696 _)
     have q2707 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q2696 (Cash.Proof.node q2657 q2704)) q2396
     have q2708 := Cash.Proof.both _ _ _ _ _ _ _ q2690 (Cash.Proof.left0 _ _ _ _ _ q2706 q2707) (@Cash.Proof.aj ℝ _ _ _)
     have q2709 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q2680 q2682 q2683) q2708 (@Cash.Proof.aj ℝ _ _ _)
     have q2711 := @Cash.Proof.aLeaf ℝ q10 q1981 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2712 := @Cash.Proof.cLeaf ℝ q10 q1981 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2713 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q2386)
     have q2714 := Cash.L.sqLinked _ _ _ _ _ _ q1975 q2384 q2250 q2711 (Cash.Proof.left0 _ _ _ _ _ q2712 q2713)
     have q2715 := @Cash.Proof.cLeaf ℝ q10 q2386 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2716 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1981) (Cash.Proof.leaf ⟨1, 0, 0⟩ q2386) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1981) (Cash.Proof.leaf ⟨0, 1, 0⟩ q2386) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2712 q2715
       (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2717 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1981) rfl
     have q2718 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q2386) rfl
     let q2719 := Cash.Proof.leaf ⟨0, 1, 1⟩ q2386
     have q2720 := Cash.Proof.mulL _ _ _ _ _ _ q2717 q2718 (@Cash.Proof.aj ℝ q10 q1982 q2719)
     have q2721 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl) q2720 (Cash.L.negD _ _ 4 q2716 (Cash.L.packD _ _ q2714))
     have q2722 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q1982 q2719) Cash.Proof.Kind.eq q2721
     have q2723 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 768, 0⟩) (⟨0, 768, 0⟩) (@Cash.Proof.epsR ℝ q10 q1981) rfl
     have q2724 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 768, 0⟩) (⟨384, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q2386) rfl
     let q2725 := Cash.Proof.leaf ⟨0, 768, 0⟩ q1981
     let q2726 := Cash.Proof.leaf ⟨384, 0, 0⟩ q2386
     have q2727 := Cash.Proof.mulL _ _ _ _ _ _ q2723 q2724 (@Cash.Proof.aj ℝ q10 q2725 q2726)
     have q2728 := @Cash.Proof.aLeaf ℝ q10 q243 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2729 := @Cash.Proof.cLeaf ℝ q10 q243 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2730 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1910)
     have q2731 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q237) q1908 q1281 q2728 (Cash.Proof.left0 _ _ _ _ _ q2729 q2730)
     have q2732 := @Cash.Proof.cLeaf ℝ q10 q1910 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2733 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q243) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1910) (Cash.Proof.leaf ⟨2, 0, 0⟩ q243) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1910) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2729 q2732
       (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2734 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q243) rfl
     have q2735 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q1910) rfl
     let q2736 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1910
     have q2737 := Cash.Proof.mulL _ _ _ _ _ _ q2734 q2735 (@Cash.Proof.aj ℝ q10 q244 q2736)
     have q2738 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl) q2737 (Cash.L.negD _ _ 4 q2733 (Cash.L.packD _ _ q2731))
     have q2739 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q244 q2736) Cash.Proof.Kind.eq q2738
     have q2740 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 7680000, 0⟩) (⟨0, 7680000, 0⟩) (@Cash.Proof.epsR ℝ q10 q243) rfl
     have q2741 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 7680000, 0⟩) (⟨3840000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1910) rfl
     let q2742 := Cash.Proof.leaf ⟨0, 7680000, 0⟩ q243
     let q2743 := Cash.Proof.leaf ⟨3840000, 0, 0⟩ q1910
     have q2744 := Cash.Proof.mulL _ _ _ _ _ _ q2740 q2741 (@Cash.Proof.aj ℝ q10 q2742 q2743)
     have q2745 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2722 q2727) (Cash.Proof.heqMul _ _ _ q2739 q2744) (@Cash.Proof.right1 ℝ _ q2742 q2743 _ _ _ (@Cash.Proof.left1 ℝ _ q2725 q2726 q2743 _ _ (@Cash.Proof.aj ℝ _ q2726 q2743)
       (@Cash.Proof.aj ℝ _ q2725 _)) (@Cash.Proof.aj ℝ _ q2742 _))
     have q2746 := @Cash.Proof.aLeaf ℝ q10 q2103 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2747 := @Cash.Proof.cLeaf ℝ q10 q2103 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2748 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q2103) q1587 (Cash.Proof.leaf ⟨2, 0, 0⟩ q2103) Cash.Proof.z q1587 q2747 (@Cash.Proof.azl ℝ q10 q1587)
     have q2749 := Cash.L.sqLinked _ _ _ _ _ _ q2100 q1586 q1366 q2746 q2748
     have q2750 := @Cash.Proof.cLeaf ℝ q10 q1584 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2751 := Cash.Proof.both _ _ _ _ _ _ _ q2747 q2750 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2752 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q2103) rfl
     have q2753 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q1584) rfl
     have q2754 := Cash.Proof.mulL _ _ _ _ _ _ q2752 q2753 (@Cash.Proof.aj ℝ _ q2104 _)
     have q2755 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl) q2754 (Cash.L.negD _ _ 4 q2751 (Cash.L.packD _ _ q2749))
     have q2756 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q2104 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1584)) Cash.Proof.Kind.eq q2755
     have q2757 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 12288, 0⟩) (⟨0, 12288, 0⟩) (@Cash.Proof.epsR ℝ q10 q2103) rfl
     have q2758 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 12288, 0⟩) (⟨6144, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1584) rfl
     have q2759 := Cash.Proof.mulL _ _ _ _ _ _ q2757 q2758 (@Cash.Proof.aj ℝ _ _ _)
     let q2761 := Cash.Proof.leaf ⟨0, 1, 0⟩ q800
     let q2762 := Cash.Proof.node q1884 q2761
     let q2763 := Cash.Proof.node q2762 q1547
     have q2764 := @Cash.Proof.cLeaf ℝ q10 q800 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q2765 := Cash.Proof.left1 _ _ _ _ _ q2764 (@Cash.Proof.azr ℝ q10 q1884)
     have q2766 := @Cash.Proof.cLeaf ℝ q10 q1546 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q2767 := @Cash.Proof.both ℝ _ q2762 q1547 q801 q1557 q1884 Cash.Proof.z q1884 q2765 q2766 (@Cash.Proof.azr ℝ q10 q1884)
     have q2768 := @Cash.L.prodLinked ℝ _ _ q140 q841 q135 q801 q1557 q1884 (Cash.Proof.node q801 q1557) q2763 (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q140) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q841)
       (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q135) q137 (@Cash.Proof.aj ℝ q10 q801 q1557) q2767
     let q2774 := Cash.Proof.node q294 (Cash.Proof.node q2531 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1950))
     have q2775 := @Cash.Proof.cLeaf ℝ q10 q2530 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q2776 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1950)
     have q2777 := Cash.Proof.both _ _ _ _ _ _ _ q296 (Cash.Proof.left0 _ _ _ _ _ q2775 q2776) q2776
     have q2778 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q305) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q286) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q303) q435
       (@Cash.Proof.ajs ℝ q10 q2531 q294) q2777
     have q2779 := @Cash.L.weaken ℝ _ q303 1 3 rfl (Cash.L.refute _ _ q437)
     have q2780 := @Cash.Proof.cLeaf ℝ q10 q1950 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q2781 := @Cash.Proof.both ℝ _ q2531 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1950) (Cash.Proof.leaf ⟨0, 1, 0⟩ q2530) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1950) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2534 q2780 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2782 := Cash.Proof.both _ _ _ _ _ _ _ q1406 q2781 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2784 := fun (q2773 : Cash.L.D q2774 3) => Cash.L.orClash _ _ _ _ q2778 q2779 (Cash.L.negD _ _ _ q2782 q2773)
     have q2785 := @Cash.L.unpackD ℝ q10 q2774 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2784)
     have q2786 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 614400000000, 0⟩) (⟨0, 614400000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q287) rfl
     have q2787 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 614400000000, 0⟩) (⟨0, 614400000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q2530) rfl
     have q2788 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 614400000000, 0⟩) (⟨614400000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1950) rfl
     let q2789 := Cash.Proof.leaf ⟨0, 614400000000, 0⟩ q2530
     let q2790 := Cash.Proof.leaf ⟨614400000000, 0, 0⟩ q1950
     have q2791 := Cash.Proof.mulL _ _ _ _ _ _ q2787 q2788 (@Cash.Proof.aj ℝ q10 q2789 q2790)
     let q2792 := Cash.Proof.leaf ⟨0, 614400000000, 0⟩ q287
     have q2793 := @Cash.Proof.aj ℝ q10 q2792 (Cash.Proof.node q2789 q2790)
     have q2794 := Cash.Proof.heqMul _ _ _ q2785 (Cash.Proof.mulL _ _ _ _ _ _ q2786 q2791 q2793)
     let q2795 := Cash.Proof.node (Cash.Proof.leaf ⟨6144, 0, 0⟩ q1584) q1547
     let q2796 := Cash.Proof.node q2795 q2790
     have q2797 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2795 q2790) (@Cash.Proof.aj ℝ q10 q2789 q2796)
     let q2798 := Cash.Proof.leaf ⟨0, 12288, 0⟩ q2103
     let q2799 := Cash.Proof.node q2789 q2796
     have q2800 := Cash.Proof.left1 _ _ _ _ _ q2797 (@Cash.Proof.aj ℝ q10 q2798 q2799)
     have q2801 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q2792 q2762) (Cash.Proof.node q2798 q2799)
     have q2802 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q2762 q2792) q2800 q2801
     let q2804 := Cash.Proof.node q2742 q2792
     have q2805 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2742 q2792) (@Cash.Proof.aj ℝ q10 q2804 q2762)
     let q2806 := Cash.Proof.node q2726 q2743
     let q2807 := Cash.Proof.node q2806 q2796
     have q2808 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2806 q2796) (@Cash.Proof.aj ℝ q10 q2789 q2807)
     let q2809 := Cash.Proof.node q2725 q2798
     let q2810 := Cash.Proof.node q2789 q2807
     have q2811 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2725 q2798) q2808 (@Cash.Proof.aj ℝ q10 q2809 q2810)
     have q2812 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q2804 q2762) (Cash.Proof.node q2809 q2810)
     have q2814 := @Cash.Proof.aLeaf ℝ q10 q2433 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2815 := @Cash.Proof.cLeaf ℝ q10 q2433 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2816 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q2433) q749 (Cash.Proof.leaf ⟨2, 0, 0⟩ q2433) Cash.Proof.z q749 q2815 (@Cash.Proof.azl ℝ q10 q749)
     have q2817 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q761) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q747) q776 q2814 q2816
     have q2818 := Cash.Proof.both _ _ _ _ _ _ _ q2815 q782 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2819 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q2433) rfl
     have q2820 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q748) rfl
     have q2821 := Cash.Proof.mulL _ _ _ _ _ _ q2819 q2820 (@Cash.Proof.aj ℝ _ q2434 _)
     have q2822 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl) q2821 (Cash.L.negD _ _ 4 q2818 (Cash.L.packD _ _ q2817))
     have q2823 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q2434 (Cash.Proof.leaf ⟨0, 1, 1⟩ q748)) Cash.Proof.Kind.eq q2822
     have q2824 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 122880000, 0⟩) (⟨0, 122880000, 0⟩) (@Cash.Proof.epsR ℝ q10 q2433) rfl
     have q2825 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 122880000, 0⟩) (⟨61440000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q748) rfl
     have q2826 := Cash.Proof.mulL _ _ _ _ _ _ q2824 q2825 (@Cash.Proof.aj ℝ _ _ _)
     let q2828 := Cash.Proof.node q598 (Cash.Proof.node q2065 (Cash.Proof.leaf ⟨0, 1, 0⟩ q240))
     have q2829 := @Cash.Proof.cLeaf ℝ q10 q2064 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q2830 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q240)
     have q2831 := Cash.Proof.both _ _ _ _ _ _ _ q601 (Cash.Proof.left0 _ _ _ _ _ q2829 q2830) q2830
     have q2832 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q2060 (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q511) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q236) q1275 (@Cash.Proof.ajs ℝ q10 q2065 q598) q2831
     have q2833 := @Cash.L.weaken ℝ _ q236 1 3 rfl (Cash.L.refute _ _ q1277)
     have q2834 := @Cash.Proof.cLeaf ℝ q10 q2064 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2835 := @Cash.Proof.cLeaf ℝ q10 q240 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q2836 := @Cash.Proof.both ℝ _ q2065 (Cash.Proof.leaf ⟨0, 1, 0⟩ q240) (Cash.Proof.leaf ⟨0, 1, 0⟩ q2064) (Cash.Proof.leaf ⟨1, 0, 0⟩ q240) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2834 q2835 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2837 := Cash.Proof.both _ _ _ _ _ _ _ q783 q2836 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2839 := fun (q2827 : Cash.L.D q2828 3) => Cash.L.orClash _ _ _ _ q2832 q2833 (Cash.L.negD _ _ _ q2837 q2827)
     have q2840 := @Cash.L.unpackD ℝ q10 q2828 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2839)
     have q2841 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 15360000, 0⟩) (⟨0, 15360000, 0⟩) (@Cash.Proof.epsR ℝ q10 q512) rfl
     have q2842 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 15360000, 0⟩) (⟨0, 15360000, 0⟩) (@Cash.Proof.epsR ℝ q10 q2064) rfl
     have q2843 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 15360000, 0⟩) (⟨15360000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q240) rfl
     let q2844 := Cash.Proof.leaf ⟨0, 15360000, 0⟩ q2064
     let q2845 := Cash.Proof.leaf ⟨15360000, 0, 0⟩ q240
     have q2846 := Cash.Proof.mulL _ _ _ _ _ _ q2842 q2843 (@Cash.Proof.aj ℝ q10 q2844 q2845)
     let q2847 := Cash.Proof.leaf ⟨0, 15360000, 0⟩ q512
     have q2848 := @Cash.Proof.aj ℝ q10 q2847 (Cash.Proof.node q2844 q2845)
     have q2849 := Cash.Proof.heqMul _ _ _ q2840 (Cash.Proof.mulL _ _ _ _ _ _ q2841 q2846 q2848)
     let q2850 := Cash.Proof.leaf ⟨61440000, 0, 0⟩ q748
     let q2851 := Cash.Proof.leaf ⟨0, 122880000, 0⟩ q2433
     let q2852 := Cash.Proof.node q2850 q2845
     have q2853 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2850 q2845) (@Cash.Proof.aj ℝ q10 q2851 q2852)
     let q2854 := Cash.Proof.node q2851 q2852
     have q2855 := Cash.Proof.right1 _ _ _ _ _ q2853 (@Cash.Proof.aj ℝ q10 q2844 q2854)
     have q2856 := @Cash.Proof.aj ℝ q10 q2847 (Cash.Proof.node q2844 q2854)
     have q2857 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2823 q2826) q2849 (Cash.Proof.right1 _ _ _ _ _ q2855 q2856)
     have q2858 := @Cash.Proof.aLeaf ℝ q10 q649 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2859 := @Cash.Proof.cLeaf ℝ q10 q649 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2860 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1005)
     have q2861 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q528) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q526) q546 q2858 (Cash.Proof.left0 _ _ _ _ _ q2859 q2860)
     have q2862 := @Cash.Proof.cLeaf ℝ q10 q1005 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2863 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q649) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1005) (Cash.Proof.leaf ⟨2, 0, 0⟩ q649) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1005) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2859 q2862
       (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2864 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q649) rfl
     have q2865 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q1005) rfl
     let q2866 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1005
     have q2867 := Cash.Proof.mulL _ _ _ _ _ _ q2864 q2865 (@Cash.Proof.aj ℝ q10 q650 q2866)
     have q2868 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl) q2867 (Cash.L.negD _ _ 4 q2863 (Cash.L.packD _ _ q2861))
     have q2869 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q650 q2866) Cash.Proof.Kind.eq q2868
     have q2870 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 76800000000, 0⟩) (⟨0, 76800000000, 0⟩) (@Cash.Proof.epsR ℝ q10 q649) rfl
     have q2871 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 76800000000, 0⟩) (⟨38400000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q1005) rfl
     let q2872 := Cash.Proof.leaf ⟨0, 76800000000, 0⟩ q649
     let q2873 := Cash.Proof.leaf ⟨38400000000, 0, 0⟩ q1005
     have q2874 := Cash.Proof.mulL _ _ _ _ _ _ q2870 q2871 (@Cash.Proof.aj ℝ q10 q2872 q2873)
     have q2875 := @Cash.Proof.cLeaf ℝ q10 q822 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q2876 := Cash.Proof.leaf ⟨0, 1, 0⟩ q822
     have q2877 := @Cash.Proof.normNeg ℝ _ q821 q823 q2876 (@Cash.Proof.normAtom ℝ q10 q821) q2875
     have q2878 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q1630
     have q2879 := Cash.Proof.normSub _ _ _ _ _ q2877 q2878 (@Cash.Proof.aj ℝ q10 q2876 q1625)
     have q2880 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q2879 (And.right (And.right (Cash.L.Rules.inv q20)))
     have q2881 := @Cash.Proof.cLeaf ℝ q10 q822 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q2882 := @Cash.Proof.both ℝ _ q2876 q1625 q823 q1618 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2881 q1622 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2883 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q823 q1618) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q2882 (Cash.L.packD _ _ q2880))
     have q2884 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q10 q822) (@Eq.refl Bool true)
     have q2885 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q10 q1617) (@Eq.refl Bool true)
     have q2886 := @Cash.Proof.mulL ℝ _ q823 q1618 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q2876 q1625 (Cash.Proof.node q2876 q1625) q2884 q2885 (@Cash.Proof.aj ℝ q10 q2876 q1625)
     have q2887 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2869 q2874) (Cash.Proof.heqMul _ _ _ q2883 q2886) (@Cash.Proof.left0 ℝ _ q2872 q2873 _ _ _ (@Cash.Proof.right0 ℝ _ q2876 q1625 q2872 _ _ (@Cash.Proof.aj ℝ _ q2872 q2876)
       (@Cash.Proof.aj ℝ _ _ q1625)) (@Cash.Proof.aj ℝ _ _ q2873))
     let q2888 := Cash.Proof.node q2847 q2872
     have q2889 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2847 q2872) (@Cash.Proof.aj ℝ q10 q2888 q2876)
     let q2890 := Cash.Proof.node q2888 q2876
     have q2891 := Cash.Proof.right0 _ _ _ _ _ q2889 (@Cash.Proof.aj ℝ q10 q2890 q1625)
     let q2892 := Cash.Proof.node q2852 q2873
     have q2893 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2852 q2873) (@Cash.Proof.aj ℝ q10 q2851 q2892)
     let q2894 := Cash.Proof.node q2851 q2892
     have q2895 := Cash.Proof.left1 _ _ _ _ _ q2893 (@Cash.Proof.aj ℝ q10 q2844 q2894)
     have q2896 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q2890 q1625) (Cash.Proof.node q2844 q2894)
     have q2897 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2857 q2887 (Cash.Proof.both _ _ _ _ _ _ _ q2891 q2895 q2896)
     let q2898 := Cash.Proof.node q2792 q2872
     have q2899 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2792 q2872) (@Cash.Proof.aj ℝ q10 q2847 q2898)
     let q2900 := Cash.Proof.node q2847 q2898
     have q2901 := Cash.Proof.right0 _ _ _ _ _ q2899 (@Cash.Proof.aj ℝ q10 q2900 q2876)
     let q2902 := Cash.Proof.node q2900 q2876
     have q2903 := Cash.Proof.left1 _ _ _ _ _ q2901 (@Cash.Proof.aj ℝ q10 q2742 q2902)
     let q2904 := Cash.Proof.node q2742 q2902
     let q2905 := Cash.Proof.node q2762 q1625
     have q2906 := Cash.Proof.both _ _ _ _ _ _ _ q2903 (@Cash.Proof.aj ℝ q10 q2762 q1625) (@Cash.Proof.aj ℝ q10 q2904 q2905)
     let q2907 := Cash.Proof.node q2844 q2798
     have q2908 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q2798 q2844) (@Cash.Proof.aj ℝ q10 q2725 q2907)
     let q2909 := Cash.Proof.node q2851 q2789
     let q2910 := Cash.Proof.node q2807 q2892
     have q2911 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q2789 q2851) (@Cash.Proof.aj ℝ q10 q2807 q2892) (@Cash.Proof.aj ℝ q10 q2909 q2910)
     let q2912 := Cash.Proof.node q2725 q2907
     let q2913 := Cash.Proof.node q2909 q2910
     have q2914 := Cash.Proof.both _ _ _ _ _ _ _ q2908 q2911 (@Cash.Proof.aj ℝ q10 q2912 q2913)
     have q2915 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q2904 q2905) (Cash.Proof.node q2912 q2913)
     have q2917 := @Cash.Proof.aLeaf ℝ q10 q512 (⟨0, 31680000, 0⟩) (⟨0, 15360000, 0⟩) (⟨0, 47040000, 0⟩) rfl
     let q2918 := Cash.Proof.leaf ⟨0, 47040000, 0⟩ q512
     have q2919 := Cash.Proof.left0 _ _ _ _ _ q2917 (@Cash.Proof.aj ℝ q10 q2918 q2200)
     let q2920 := Cash.Proof.node q2918 q2200
     have q2921 := Cash.Proof.right0 _ _ _ _ _ q2919 (@Cash.Proof.aj ℝ q10 q2920 q2898)
     let q2922 := Cash.Proof.node q2920 q2898
     let q2923 := Cash.Proof.node q2876 q2677
     have q2924 := Cash.Proof.both _ _ _ _ _ _ _ q2921 (@Cash.Proof.ajs ℝ q10 q2677 q2876) (@Cash.Proof.aj ℝ q10 q2922 q2923)
     let q2925 := Cash.Proof.node q2742 q2486
     have q2926 := @Cash.Proof.aj ℝ q10 q2925 (Cash.Proof.node q2922 q2923)
     have q2927 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q2486 q2742) q2924 q2926
     let q2928 := Cash.Proof.node q2761 q2333
     have q2929 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q2333 q2761) (@Cash.Proof.aj ℝ q10 q1884 q2928)
     let q2930 := Cash.Proof.node q1884 q2928
     have q2931 := Cash.Proof.left0 _ _ _ _ _ q2929 (@Cash.Proof.aj ℝ q10 q2930 q2594)
     let q2932 := Cash.Proof.node q1625 q2544
     have q2933 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q2930 q2594) q2932
     have q2934 := Cash.Proof.both _ _ _ _ _ _ _ q2931 (@Cash.Proof.ajs ℝ q10 q2544 q1625) q2933
     have q2935 := Cash.Proof.both _ _ _ _ _ _ _ q2927 q2934 (@Cash.Proof.aj ℝ _ _ _)
     let q2936 := Cash.Proof.node q2525 q2798
     have q2937 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q2525 q2798) (@Cash.Proof.aj ℝ q10 q2844 q2936)
     let q2938 := Cash.Proof.node q2844 q2936
     have q2939 := Cash.Proof.right1 _ _ _ _ _ q2937 (@Cash.Proof.aj ℝ q10 q2725 q2938)
     have q2940 := @Cash.Proof.aj ℝ q10 q2689 (Cash.Proof.node q2725 q2938)
     have q2941 := @Cash.Proof.cLeaf ℝ q10 q2433 (⟨122880000, 0, 0⟩) (⟨0, 122880000, 0⟩) rfl
     have q2942 := @Cash.Proof.left0 ℝ _ q2501 q2495 q2851 Cash.Proof.z q2495 q2941 (@Cash.Proof.azl ℝ q10 q2495)
     have q2943 := @Cash.Proof.cLeaf ℝ q10 q2530 (⟨614400000000, 0, 0⟩) (⟨0, 614400000000, 0⟩) rfl
     have q2944 := @Cash.Proof.left1 ℝ _ q2526 q2545 q2789 Cash.Proof.z q2526 q2943 (@Cash.Proof.azr ℝ q10 q2526)
     let q2945 := Cash.Proof.node q2495 q2526
     have q2946 := @Cash.Proof.both ℝ _ q2655 q2548 q2851 q2789 q2495 q2526 q2945 q2942 q2944 (@Cash.Proof.aj ℝ q10 q2495 q2526)
     have q2947 := Cash.Proof.left0 _ _ _ _ _ q2946 (@Cash.Proof.aj ℝ q10 q2945 q2704)
     have q2948 := @Cash.Proof.aj ℝ q10 q2696 (Cash.Proof.node q2945 q2704)
     have q2949 := @Cash.Proof.cLeaf ℝ q10 q2386 (⟨0, 384, 0⟩) (⟨384, 0, 0⟩) rfl
     have q2950 := @Cash.Proof.right0 ℝ _ q2726 q2743 q2396 Cash.Proof.z q2743 q2949 (@Cash.Proof.azl ℝ q10 q2743)
     have q2951 := @Cash.Proof.right0 ℝ _ q2806 q2796 q2396 q2743 (Cash.Proof.node q2743 q2796) q2950 (@Cash.Proof.aj ℝ q10 q2743 q2796)
     have q2952 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q2743 q2796) q2892
     have q2953 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q2947 q2948) (Cash.Proof.right0 _ _ _ _ _ q2951 q2952) (@Cash.Proof.aj ℝ _ _ _)
     have q2954 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q2939 q2940) q2953 (@Cash.Proof.aj ℝ _ _ _)
     have q2955 := Cash.Proof.both _ _ _ _ _ _ _ q2935 q2954 (@Cash.Proof.aj ℝ _ _ _)
     have q2957 := @Cash.Proof.aLeaf ℝ q10 q287 (⟨0, 4924800000000, 0⟩) (⟨0, 614400000000, 0⟩) (⟨0, 5539200000000, 0⟩) rfl
     let q2958 := Cash.Proof.leaf ⟨0, 5539200000000, 0⟩ q287
     have q2959 := Cash.Proof.right0 _ _ _ _ _ q2957 (@Cash.Proof.aj ℝ q10 q2958 q2872)
     let q2960 := Cash.Proof.node q2958 q2872
     have q2961 := Cash.Proof.left0 _ _ _ _ _ q2959 (@Cash.Proof.aj ℝ q10 q2960 q1888)
     let q2962 := Cash.Proof.node q2960 q1888
     have q2963 := Cash.Proof.left0 _ _ _ _ _ q2961 (@Cash.Proof.aj ℝ q10 q2962 q1827)
     have q2964 := @Cash.Proof.aLeaf ℝ q10 q512 (⟨0, 491520000, 0⟩) (⟨0, 47040000, 0⟩) (⟨0, 538560000, 0⟩) rfl
     let q2965 := Cash.Proof.leaf ⟨0, 538560000, 0⟩ q512
     have q2966 := Cash.Proof.right0 _ _ _ _ _ q2964 (@Cash.Proof.aj ℝ q10 q2965 q2200)
     let q2967 := Cash.Proof.node q2965 q2200
     let q2968 := Cash.Proof.node q2962 q1827
     have q2969 := Cash.Proof.both _ _ _ _ _ _ _ q2966 q2963 (@Cash.Proof.aj ℝ q10 q2967 q2968)
     let q2970 := Cash.Proof.node q2967 q2968
     have q2971 := Cash.Proof.right0 _ _ _ _ _ q2969 (@Cash.Proof.aj ℝ q10 q2970 q2923)
     let q2972 := Cash.Proof.node q2925 q2026
     have q2973 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q2026 q2925) (@Cash.Proof.aj ℝ q10 q2972 q2055)
     have q2974 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q2972 q2055) (Cash.Proof.node q2970 q2923)
     have q2975 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 47764992000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q2333
     let q2976 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 47764992000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q2333
     have q2977 := Cash.Proof.right1 _ _ _ _ _ q2975 (@Cash.Proof.aj ℝ q10 q2761 q2976)
     let q2978 := Cash.Proof.node q2761 q2976
     have q2979 := Cash.Proof.both _ _ _ _ _ _ _ q1887 q2977 (@Cash.Proof.azl ℝ q10 q2978)
     have q2980 := Cash.Proof.right0 _ _ _ _ _ q2979 (@Cash.Proof.aj ℝ q10 q2978 q2594)
     have q2981 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q2978 q2594) (Cash.Proof.node q2171 q2932)
     have q2982 := Cash.Proof.both _ _ _ _ _ _ _ q2980 (@Cash.Proof.aj ℝ q10 q2171 q2932) q2981
     have q2983 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q2973 q2971 q2974) q2982 (@Cash.Proof.aj ℝ _ _ _)
     have q2984 := @Cash.Proof.cLeaf ℝ q10 q1784 (⟨245760000, 0, 0⟩) (⟨0, 245760000, 0⟩) rfl
     have q2985 := @Cash.Proof.aLeaf ℝ q10 q1216 (⟨60000, 0, 0⟩) (⟨0, 1632, 0⟩) (⟨58368, 0, 0⟩) rfl
     have q2986 := Cash.Proof.both _ _ _ _ _ _ _ q2984 q2985 (@Cash.Proof.azl ℝ _ _)
     let q2987 := Cash.Proof.leaf ⟨58368, 0, 0⟩ q1216
     have q2988 := @Cash.Proof.aj ℝ q10 q2987 (Cash.Proof.leaf ⟨192000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q2989 := @Cash.Proof.cLeaf ℝ q10 q1913 (⟨1920000, 0, 0⟩) (⟨0, 1920000, 0⟩) rfl
     have q2990 := @Cash.Proof.left1 ℝ _ q1891 q1919 q2220 Cash.Proof.z q1891 q2989 (@Cash.Proof.azr ℝ q10 q1891)
     have q2991 := @Cash.Proof.left1 ℝ _ q1878 q1941 q2220 q1891 (Cash.Proof.node q1878 q1891) q2990 (@Cash.Proof.aj ℝ q10 q1878 q1891)
     have q2992 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q2987 (Cash.Proof.leaf ⟨192000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node q1878 q1891)
     have q2993 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q2986 q2988) q2991 q2992
     have q2994 := @Cash.Proof.cLeaf ℝ q10 q2064 (⟨15360000, 0, 0⟩) (⟨0, 15360000, 0⟩) rfl
     have q2995 := @Cash.Proof.left1 ℝ _ q2132 q2070 q2844 Cash.Proof.z q2132 q2994 (@Cash.Proof.azr ℝ q10 q2132)
     have q2996 := @Cash.Proof.cLeaf ℝ q10 q2086 (⟨4800000000, 0, 0⟩) (⟨0, 4800000000, 0⟩) rfl
     have q2997 := @Cash.Proof.cLeaf ℝ q10 q2103 (⟨12288, 0, 0⟩) (⟨0, 12288, 0⟩) rfl
     have q2998 := Cash.Proof.both _ _ _ _ _ _ _ q2996 q2997 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q2999 := Cash.Proof.left1 _ _ _ _ _ q2998 (@Cash.Proof.azr ℝ q10 q2121)
     have q3000 := @Cash.Proof.both ℝ _ q2133 q2124 q2844 q2936 q2132 q2121 (Cash.Proof.node q2132 q2121) q2995 q2999 (@Cash.Proof.aj ℝ q10 q2132 q2121)
     have q3001 := @Cash.Proof.cLeaf ℝ q10 q1981 (⟨768, 0, 0⟩) (⟨0, 768, 0⟩) rfl
     have q3002 := @Cash.Proof.left0 ℝ _ q1987 q1998 q2725 Cash.Proof.z q1998 q3001 (@Cash.Proof.azl ℝ q10 q1998)
     have q3003 := @Cash.Proof.left1 ℝ _ q2003 q2004 q2725 q1998 (Cash.Proof.node q2003 q1998) q3002 (@Cash.Proof.aj ℝ q10 q2003 q1998)
     have q3004 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q2003 q1998) (Cash.Proof.node q2132 q2121)
     have q3005 := Cash.Proof.both _ _ _ _ _ _ _ q2993 (Cash.Proof.both _ _ _ _ _ _ _ q3003 q3000 q3004) (@Cash.Proof.aj ℝ _ _ _)
     have q3006 := @Cash.Proof.cLeaf ℝ q10 q2061 (⟨0, 30720000, 0⟩) (⟨30720000, 0, 0⟩) rfl
     have q3007 := @Cash.Proof.right1 ℝ _ q2465 q2489 q2071 Cash.Proof.z q2465 q3006 (@Cash.Proof.azr ℝ q10 q2465)
     have q3008 := @Cash.Proof.cLeaf ℝ q10 q2029 (⟨0, 2400000000, 0⟩) (⟨2400000000, 0, 0⟩) rfl
     have q3009 := @Cash.Proof.both ℝ _ q2071 q2037 q2495 q2526 q2465 Cash.Proof.z q2465 q3007 q3008 (@Cash.Proof.azr ℝ q10 q2465)
     have q3010 := @Cash.Proof.cLeaf ℝ q10 q1978 (⟨0, 1536, 0⟩) (⟨1536, 0, 0⟩) rfl
     have q3011 := @Cash.Proof.right1 ℝ _ q2572 q2592 q1988 Cash.Proof.z q2572 q3010 (@Cash.Proof.azr ℝ q10 q2572)
     let q3012 := Cash.Proof.node q2572 q2642
     have q3013 := @Cash.Proof.right0 ℝ _ q2701 q2642 q1988 q2572 q3012 q3011 (@Cash.Proof.aj ℝ q10 q2572 q2642)
     have q3014 := Cash.Proof.both _ _ _ _ _ _ _ q3009 q3013 (@Cash.Proof.aj ℝ q10 q2465 q3012)
     have q3015 := @Cash.Proof.cLeaf ℝ q10 q1991 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have q3016 := @Cash.Proof.aLeaf ℝ q10 q16 (⟨0, 14, 0⟩) (⟨13, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q3017 := @Cash.Proof.aLeaf ℝ q10 q1516 (⟨0, 8, 0⟩) (⟨10, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     let q3018 := Cash.Proof.leaf ⟨2, 0, 0⟩ q1516
     have q3019 := Cash.Proof.both _ _ _ _ _ _ _ q3016 q3017 (@Cash.Proof.aj ℝ q10 q17 q3018)
     let q3020 := Cash.Proof.node q17 q3018
     have q3021 := Cash.Proof.both _ _ _ _ _ _ _ q3015 q3019 (@Cash.Proof.azl ℝ q10 q3020)
     have q3022 := @Cash.Proof.aj ℝ q10 q3020 (Cash.Proof.node q2465 q3012)
     have q3023 := @Cash.Proof.cLeaf ℝ q10 q1910 (⟨0, 3840000, 0⟩) (⟨3840000, 0, 0⟩) rfl
     have q3024 := @Cash.Proof.cLeaf ℝ q10 q1950 (⟨0, 614400000000, 0⟩) (⟨614400000000, 0, 0⟩) rfl
     have q3025 := @Cash.Proof.right1 ℝ _ q2795 q2790 q1958 Cash.Proof.z q2795 q3024 (@Cash.Proof.azr ℝ q10 q2795)
     have q3026 := @Cash.Proof.both ℝ _ q1920 q1958 q2743 q2796 Cash.Proof.z q2795 q2795 q3023 q3025 (@Cash.Proof.azl ℝ q10 q2795)
     have q3027 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node q2743 q2796) q2892 q2166 q2795 (Cash.Proof.node q2795 q2892) q3026 (@Cash.Proof.aj ℝ q10 q2795 q2892)
     have q3028 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q3021 q3014 q3022) q3027 (@Cash.Proof.aj ℝ _ _ _)
     have q3029 := Cash.Proof.both _ _ _ _ _ _ _ q3005 q3028 (@Cash.Proof.aj ℝ _ _ _)
     have q3030 := Cash.Proof.both _ _ _ _ _ _ _ q2983 q3029 (@Cash.Proof.aj ℝ _ _ _)
     have q3032 := @Cash.Proof.cLeaf ℝ q10 q243 (⟨7680000, 0, 0⟩) (⟨0, 7680000, 0⟩) rfl
     have q3033 := @Cash.Proof.cLeaf ℝ q10 q261 (⟨30720000, 0, 0⟩) (⟨0, 30720000, 0⟩) rfl
     have q3034 := @Cash.Proof.both ℝ _ q249 q267 q2742 q2486 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3032 q3033 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3035 := @Cash.Proof.cLeaf ℝ q10 q283 (⟨307200000000, 0, 0⟩) (⟨0, 307200000000, 0⟩) rfl
     have q3036 := @Cash.Proof.both ℝ _ q1722 q450 q2925 q2026 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3034 q3035 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3037 := @Cash.Proof.cLeaf ℝ q10 q489 (⟨24000000000000, 0, 0⟩) (⟨0, 24000000000000, 0⟩) rfl
     have q3038 := @Cash.Proof.both ℝ _ (Cash.Proof.node q1722 q450) q495 q2972 q2055 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3036 q3037 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3039 := @Cash.Proof.cLeaf ℝ q10 q512 (⟨538560000, 0, 0⟩) (⟨0, 538560000, 0⟩) rfl
     have q3040 := @Cash.Proof.cLeaf ℝ q10 q613 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q3041 := @Cash.Proof.both ℝ _ q946 q619 q2965 q2200 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3039 q3040 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3042 := @Cash.Proof.cLeaf ℝ q10 q287 (⟨5539200000000, 0, 0⟩) (⟨0, 5539200000000, 0⟩) rfl
     have q3043 := @Cash.Proof.cLeaf ℝ q10 q649 (⟨76800000000, 0, 0⟩) (⟨0, 76800000000, 0⟩) rfl
     have q3044 := @Cash.Proof.both ℝ _ q1728 q655 q2958 q2872 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3042 q3043 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3045 := @Cash.Proof.both ℝ _ q1730 q670 q2960 q1888 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3044 q1895 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3046 := @Cash.Proof.cLeaf ℝ q10 q711 (⟨9600000000, 0, 0⟩) (⟨0, 9600000000, 0⟩) rfl
     have q3047 := @Cash.Proof.both ℝ _ q1732 q717 q2962 q1827 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3045 q3046 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3048 := @Cash.Proof.both ℝ _ q948 q1734 q2967 q2968 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3041 q3047 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3049 := @Cash.Proof.cLeaf ℝ q10 q910 (⟨480000, 0, 0⟩) (⟨0, 480000, 0⟩) rfl
     have q3050 := @Cash.Proof.both ℝ _ q1187 q916 q1202 q2571 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1199 q3049 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3051 := @Cash.Proof.both ℝ _ q823 q1736 q2876 q2677 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2875 q3050 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3052 := @Cash.Proof.both ℝ _ (Cash.Proof.node q948 q1734) (Cash.Proof.node q823 q1736) q2970 q2923 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3048 q3051 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3053 := Cash.Proof.both _ _ _ _ _ _ _ q3038 q3052 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3054 := @Cash.Proof.cLeaf ℝ q10 q800 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q3055 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨47764992000000000000, 0, 17856⟩) (⟨0, 47764992000000000000, 17856⟩) rfl
     have q3056 := @Cash.Proof.cLeaf ℝ q10 q1103 (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
     have q3057 := Cash.Proof.both _ _ _ _ _ _ _ q3055 q3056 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3058 := Cash.Proof.both _ _ _ _ _ _ _ q3054 q3057 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3059 := @Cash.Proof.cLeaf ℝ q10 q1173 (⟨1536, 0, 0⟩) (⟨0, 1536, 0⟩) rfl
     have q3060 := @Cash.Proof.both ℝ _ q1745 q1179 q2978 q2594 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3058 q3059 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3061 := @Cash.Proof.cLeaf ℝ q10 q1470 (⟨24576, 0, 0⟩) (⟨0, 24576, 0⟩) rfl
     have q3062 := @Cash.Proof.left0 ℝ _ q1476 q14 q2117 Cash.Proof.z q14 q3061 (@Cash.Proof.azl ℝ q10 q14)
     have q3063 := @Cash.Proof.cLeaf ℝ q10 q1332 (⟨60000, 0, 0⟩) (⟨0, 60000, 0⟩) rfl
     have q3064 := @Cash.Proof.both ℝ _ q1572 q1513 q2117 q1935 q14 Cash.Proof.z q14 q3062 q3063 (@Cash.Proof.azr ℝ q10 q14)
     have q3065 := @Cash.Proof.cLeaf ℝ q10 q1653 (⟨1228800000000, 0, 0⟩) (⟨0, 1228800000000, 0⟩) rfl
     have q3066 := @Cash.Proof.both ℝ _ q1618 q1659 q1625 q2544 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1630 q3065 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3067 := @Cash.Proof.both ℝ _ (Cash.Proof.node q1572 q1513) (Cash.Proof.node q1618 q1659) q2171 q2932 q14 Cash.Proof.z q14 q3064 q3066 (@Cash.Proof.azr ℝ q10 q14)
     have q3068 := Cash.Proof.both _ _ _ _ _ _ _ q3060 q3067 (@Cash.Proof.azl ℝ q10 q14)
     have q3069 := Cash.Proof.both _ _ _ _ _ _ _ q3053 q3068 (@Cash.Proof.azl ℝ q10 q14)
     have q3070 := @Cash.Proof.cLeaf ℝ q10 q289 (⟨0, 307200000000, 0⟩) (⟨307200000000, 0, 0⟩) rfl
     have q3071 := @Cash.Proof.cLeaf ℝ q10 q1050 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have q3072 := @Cash.Proof.both ℝ _ q453 q1060 q1957 q1967 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3070 q3071 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3073 := @Cash.Proof.both ℝ _ q1761 q924 q2003 q1998 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3072 q820 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3074 := @Cash.Proof.cLeaf ℝ q10 q610 (⟨0, 7, 0⟩) (⟨7, 0, 0⟩) rfl
     have q3075 := @Cash.Proof.cLeaf ℝ q10 q1396 (⟨0, 153600000000, 0⟩) (⟨153600000000, 0, 0⟩) rfl
     have q3076 := @Cash.Proof.cLeaf ℝ q10 q461 (⟨0, 1200000000, 0⟩) (⟨1200000000, 0, 0⟩) rfl
     have q3077 := @Cash.Proof.both ℝ _ q1419 q471 q2027 q2036 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3075 q3076 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3078 := @Cash.Proof.cLeaf ℝ q10 q806 (⟨0, 12000000000000, 0⟩) (⟨12000000000000, 0, 0⟩) rfl
     have q3079 := @Cash.Proof.both ℝ _ q1763 q814 (Cash.Proof.node q2027 q2036) q2056 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3077 q3078 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3080 := Cash.Proof.both _ _ _ _ _ _ _ q3079 q3074 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3081 := @Cash.Proof.both ℝ _ q1767 q1768 (Cash.Proof.node q2003 q1998) (Cash.Proof.node q2132 q2121) Cash.Proof.z Cash.Proof.z Cash.Proof.z q3073 q3080 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3082 := @Cash.Proof.cLeaf ℝ q10 q1650 (⟨0, 2457600000000, 0⟩) (⟨2457600000000, 0, 0⟩) rfl
     have q3083 := @Cash.Proof.both ℝ _ q1660 q189 q1878 q1891 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3082 q183 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3084 := @Cash.Proof.cLeaf ℝ q10 q1216 (⟨0, 58368, 0⟩) (⟨58368, 0, 0⟩) rfl
     have q3085 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 192000000000000, 0⟩) (⟨192000000000000, 0, 0⟩) rfl
     have q3086 := Cash.Proof.both _ _ _ _ _ _ _ q3084 q3085 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3087 := Cash.Proof.both _ _ _ _ _ _ _ q3086 q3083 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3088 := Cash.Proof.both _ _ _ _ _ _ _ q3087 q3081 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3089 := Cash.Proof.right1 _ _ _ _ _ q1962 (@Cash.Proof.azr ℝ q10 q17)
     have q3090 := @Cash.Proof.cLeaf ℝ q10 q907 (⟨0, 960000, 0⟩) (⟨960000, 0, 0⟩) rfl
     have q3091 := @Cash.Proof.cLeaf ℝ q10 q1424 (⟨0, 240000, 0⟩) (⟨240000, 0, 0⟩) rfl
     have q3092 := @Cash.Proof.cLeaf ℝ q10 q1033 (⟨0, 24, 0⟩) (⟨24, 0, 0⟩) rfl
     have q3093 := @Cash.Proof.both ℝ _ q1434 q1042 q2572 q2642 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3091 q3092 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3094 := @Cash.Proof.both ℝ _ q917 q1460 q2465 q3012 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3090 q3093 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3095 := @Cash.Proof.both ℝ _ q1541 q1772 q3020 (Cash.Proof.node q2465 q3012) q17 Cash.Proof.z q17 q3089 q3094 (@Cash.Proof.azr ℝ q10 q17)
     have q3096 := @Cash.Proof.cLeaf ℝ q10 q748 (⟨0, 61440000, 0⟩) (⟨61440000, 0, 0⟩) rfl
     have q3097 := @Cash.Proof.cLeaf ℝ q10 q240 (⟨0, 15360000, 0⟩) (⟨15360000, 0, 0⟩) rfl
     have q3098 := @Cash.Proof.both ℝ _ q796 q250 q2850 q2845 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3096 q3097 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3099 := @Cash.Proof.cLeaf ℝ q10 q1005 (⟨0, 38400000000, 0⟩) (⟨38400000000, 0, 0⟩) rfl
     have q3100 := @Cash.Proof.both ℝ _ q1000 q1013 q2852 q2873 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3098 q3099 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3101 := @Cash.Proof.cLeaf ℝ q10 q1584 (⟨0, 6144, 0⟩) (⟨6144, 0, 0⟩) rfl
     have q3102 := @Cash.Proof.cLeaf ℝ q10 q1546 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q3103 := @Cash.Proof.both ℝ _ q1601 q1557 (Cash.Proof.leaf ⟨6144, 0, 0⟩ q1584) q1547 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3101 q3102 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3104 := Cash.Proof.both _ _ _ _ _ _ _ q3103 q3100 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q3105 := Cash.Proof.both _ _ _ _ _ _ _ q3095 q3104 (@Cash.Proof.azr ℝ q10 q17)
     have q3106 := Cash.Proof.both _ _ _ _ _ _ _ q3088 q3105 (@Cash.Proof.azl ℝ q10 q17)
     have q3107 := Cash.Proof.both _ _ _ _ _ _ _ q3069 q3106 (@Cash.Proof.aj ℝ q10 q14 q17)
     have q3110 := fun (q1 : (¬q5 * q6 ≤ q7 ^ 10 * (Theater.base t * q8) :)) => have q173 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q172 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q180 := (Cash.L.negD _ _ 2 q179 (Cash.L.negD _ _ 1 q177
       (Cash.L.packD _ _ q173)) :); have q192 := (fun (q103 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q104) 6) => have q188 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q10 (⟨2, 0, 0⟩) rfl) q187 q103 :);
       (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q176) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q109) q181 q186 _ _ 1 _ q188 (Cash.L.refute _ _ q159) q180 (@Cash.L.topD ℝ q10 q190)
       (@Eq.refl Bool true) :) :); have q194 := (fun (q97 : Cash.L.D q99 4) => Cash.L.Product.conflict _ _ _ q102 _ _ _ q97 (@Cash.L.topD ℝ _ _) (Cash.L.refute _ _ q192) rfl :); have q202 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q194)
       (Cash.L.refute _ _ q201) :); have q204 := (fun (q18 : Cash.L.D q12 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ q11 _ _ _ _ _ (@Cash.Proof.preL ℝ _ q4 _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ q18
       (Cash.L.refute _ _ q96) q202 rfl :); have q214 := (fun (q9 : Cash.L.D (Cash.Proof.node q14 q17) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q12) (@Cash.L.linkGiven ℝ _ _ q15 _ _
       (@Cash.Proof.normAtom ℝ _ q15) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left1 ℝ _ q12 _ _ _ q12 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q12)) (@Cash.Proof.left1 ℝ _ q14 q17 _ _ q14 (@Cash.Proof.cLeaf ℝ _ q16 _ _ rfl)
       (@Cash.Proof.azr ℝ _ q14)) _ _ 6 _ (Cash.L.refute _ _ q204) (@Cash.L.topD ℝ q10 q64) (Cash.L.negD _ _ 5 q212 (Cash.L.packD _ _ q209)) q9 rfl :); have q219 := (@Cash.L.unpackD ℝ q10 (Cash.Proof.node (Cash.Proof.leaf
       ⟨0, 1, 0⟩ q13) q218) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q217 (Cash.L.refute _ _ q214)) :); have q847 := (fun (q844 : Cash.L.D q845 6) => Cash.L.Product.conflict _ _ _ q102 _ _ _ q202 q844 (Cash.L.refute _ _ q192) rfl :);
       have q873 := (fun (q842 : Cash.L.D q843 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q843) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q845) q860 q865 _ _ 5 7 q842 (Cash.L.refute _ _ q847)
       (Cash.L.packD _ _ q858) (Cash.L.negD _ _ _ q868 (@Cash.L.topD ℝ q10 q871)) (@Eq.refl Bool true) :); have q875 := (fun (q840 : Cash.L.D q841 4) => Cash.L.Product.conflict _ _ _ q853 _ _ _ q840 (@Cash.L.topD ℝ q10 q839)
       (Cash.L.refute _ _ q873) (@Eq.refl Bool true) :); have q876 := (Cash.L.intersect _ _ 5 (Cash.L.refute _ _ q875) (Cash.L.packD _ _ q153) :); have q878 := (fun (q837 : Cash.L.D q839 6) =>
       Cash.L.Product.conflict _ _ _ q853 _ _ _ q876 q837 (Cash.L.refute _ _ q873) (@Eq.refl Bool true) :); have q880 := (fun (q833 : Cash.L.D q830 4) => Cash.L.Product.conflict _ _ _ q836 _ _ _ q833 (@Cash.L.topD ℝ _ _)
       (Cash.L.refute _ _ q878) rfl :); have q883 := (Cash.L.intersect _ _ 5 (Cash.L.refute _ _ q880) (Cash.L.packD _ _ q882) :); have q897 := (fun (q827 : Cash.L.D (Cash.Proof.node q832 (Cash.Proof.leaf ⟨0, 1, 0⟩ q610)) 1) =>
       Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q830) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q61) q893 q895 _ _ 6 _ q883 (@Cash.L.topD ℝ q10 q61) (Cash.L.negD _ _ 5 q891
       (Cash.L.packD _ _ q888)) q827 (@Eq.refl Bool true) :); have q902 := (@Cash.L.unpackD ℝ q10 (Cash.Proof.node q900 q901) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q899 (Cash.L.refute _ _ q897)) :);
       have q920 := (Cash.Proof.hadd _ _ _ _ _ q902 q919 (@Cash.Proof.both ℝ _ q900 q901 q916 q917 _ _ _ (@Cash.Proof.ajs ℝ _ q900 q916) (@Cash.Proof.aj ℝ _ q901 q917) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q930 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q826 q920 (Cash.Proof.both _ _ _ _ _ _ _ q923 q928 q929) :); have q939 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q805 q930
       (Cash.Proof.both _ _ _ _ _ _ _ q935 q937 q938) :); have q968 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q745 q939 q967 :);
       have q1004 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q508 q968 q1003 :); have q1020 := (fun (q1018 : Cash.L.D q135 6) => Cash.L.Product.conflict _ _ _ q137 _ _ _ (Cash.L.refute _ _ q152) q876 q1018 rfl :);
       have q1022 := (fun (q1017 : Cash.L.D q109 6) => Cash.L.Product.conflict _ _ _ q157 _ _ _ (Cash.L.refute _ _ q133) (Cash.L.refute _ _ q1020) q1017 rfl :); have q1024 := (fun (q1016 : Cash.L.D q190 6) =>
       Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q176) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q109) q181 q186 _ _ 1 _ (@Cash.L.posScaleD ℝ _ _ q176 _ 7 (@Cash.Proof.hpos ℝ q10
       (⟨2, 0, 0⟩) rfl) q187 (@Cash.L.topD ℝ _ _)) (Cash.L.refute _ _ q1022) q180 q1016 rfl :); have q1025 := (@Cash.L.unpackD ℝ q10 q190 Cash.Proof.Kind.gt (Cash.L.refute _ _ q1024) :); have q1026 := (Cash.Proof.hadd _ _ _ _ _ q1015 q1025
       (@Cash.Proof.both ℝ _ q1012 q1013 q185 q189 _ _ _ (@Cash.Proof.aj ℝ _ q1012 q185) (@Cash.Proof.ajs ℝ _ q1013 q189) (@Cash.Proof.aj ℝ _ _ _)) :); have q1045 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q1026 q1044
       (@Cash.Proof.both ℝ _ _ _ _ q1042 _ _ _ (@Cash.Proof.left0 ℝ _ q1012 q185 _ _ _ (@Cash.Proof.aj ℝ _ q1012 _) (@Cash.Proof.aj ℝ _ _ q185)) (@Cash.Proof.left1 ℝ _ q189 q1013 q1042 _ _ (@Cash.Proof.ajs ℝ _ q1013 q1042)
       (@Cash.Proof.aj ℝ _ q189 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q1048 := (fun (q1046 : Cash.L.D q871 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q843)
       (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q845) q860 q865 _ _ 5 2 (@Cash.L.topD ℝ q10 q843) (Cash.L.refute _ _ q847) (Cash.L.packD _ _ q858) (@Cash.L.negD ℝ _ q871 _ 1 q868 q1046) rfl :); have q1049 := (@Cash.L.unpackD ℝ q10
       (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q861) q864) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q868 (Cash.L.refute _ _ q1048)) :); have q1063 := (Cash.Proof.hadd _ _ _ _ _ q1049 q1062 (@Cash.Proof.right0 ℝ _ q1059 q1060 _ _ _
       (@Cash.Proof.left1 ℝ _ _ q864 q1059 _ _ (@Cash.Proof.aj ℝ _ q864 q1059) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q1060)) :); have q1094 := (fun (q1079 : Cash.L.D q1084 3) => Cash.L.orClash _ _ _ _ q1088
       (@Cash.L.posScaleD ℝ _ _ q176 _ 3 (@Cash.Proof.hpos ℝ q10 (⟨2, 0, 0⟩) rfl) q187 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (Cash.L.refute _ _ q192))) (Cash.L.negD _ _ _ q1092 q1079) :);
       have q1095 := (@Cash.L.unpackD ℝ q10 q1084 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1094) :); have q1125 := (Cash.Proof.hadd _ _ _ _ _ q1095 (Cash.Proof.heqMul _ _ _ q1114 q1119) (Cash.Proof.left0 _ _ _ _ _ q1123 q1124) :);
       have q1134 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ q1075 q231 q1078) q1125 (Cash.Proof.right0 _ _ _ _ _ q1132 q1133) :);
       have q1144 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q1063 q1134 q1143 :); have q1163 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q1045 q1144 q1162 :);
       have q1198 := (@Cash.L.weaken ℝ _ q839 1 3 rfl (Cash.L.refute _ _ q878) :); have q1205 := (fun (q1183 : Cash.L.D q1190 3) => Cash.L.orClash _ _ _ _ q1197 q1198 (Cash.L.negD _ _ _ q1203 q1183) :);
       have q1206 := (@Cash.L.unpackD ℝ q10 q1190 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1205) :); have q1212 := (Cash.Proof.hadd _ _ _ _ _ q1182 q1206 (Cash.Proof.right1 _ _ _ _ _ q1210 q1211) :);
       have q1450 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1212 q1438 (Cash.Proof.right0 _ _ _ _ _ q1448 q1449) :); have q1466 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q1163 q1450
       (Cash.Proof.both _ _ _ _ _ _ _ q1456 q1464 q1465) :); have q1493 := (@Cash.L.weaken ℝ _ q12 1 3 rfl (Cash.L.refute _ _ q204) :); have q1494 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q10 (⟨2, 0, 0⟩) rfl) q1492 q1493 :);
       have q1496 := (fun (q1480 : Cash.L.D q1484 3) => Cash.L.orClash _ _ _ _ q1491 q1494 (@Cash.L.negD ℝ _ q1484 _ 3 (@Cash.Proof.both ℝ _ _ q1483 _ q1489 _ _ _ (@Cash.Proof.both ℝ _ _ q14 _ _ _ _ _ q369 q215
       (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q1482 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) q1480) :); have q1497 := (@Cash.L.unpackD ℝ q10 q1484 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1496) :);
       have q1498 := (Cash.Proof.hadd _ _ _ _ _ q1479 q1497 (@Cash.Proof.both ℝ _ q1476 q1477 _ q1483 _ _ _ (@Cash.Proof.right1 ℝ _ _ q14 q1476 _ _ (@Cash.Proof.aj ℝ _ q1476 q14) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q1477 q1483)
       (@Cash.Proof.aj ℝ _ _ _)) :); have q1550 := (@Cash.L.weaken ℝ _ q843 1 3 rfl (Cash.L.refute _ _ q873) :); have q1551 := (fun (q1545 : Cash.L.D q1548 3) => Cash.L.orClash _ _ _ _ q1549 q1550 q1545 :);
       have q1552 := (@Cash.L.unpackD ℝ q10 q1548 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1551) :); have q1559 := (Cash.Proof.heqMul _ _ _ q1552 (Cash.Proof.mulL _ _ _ _ _ _ q1556 q1553 q1558) :);
       have q1568 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1544 q1559 q1567 :); have q1581 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1498 q1568 (Cash.Proof.both _ _ _ _ _ _ _ q1575 q1579 q1580) :);
       have q1629 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q10 (⟨2, 0, 0⟩) rfl) q1628 (@Cash.L.weaken ℝ _ q99 1 3 rfl q202) :); have q1635 := (fun (q1616 : Cash.L.D q1620 3) => Cash.L.orClash _ _ _ _ q1627 q1629
       (Cash.L.negD _ _ _ q1633 q1616) :); have q1636 := (@Cash.L.unpackD ℝ q10 q1620 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1635) :); have q1637 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q1615 q1636
       (@Cash.Proof.both ℝ _ _ _ q1618 _ _ _ _ (@Cash.Proof.left1 ℝ _ _ q1613 q1618 _ _ (@Cash.Proof.aj ℝ _ q1613 q1618) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q1649 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q1603 q1637 (Cash.Proof.both _ _ _ _ _ _ _ q1641 q1647 q1648) :); have q1663 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q1649 q1662
       (@Cash.Proof.both ℝ _ _ _ q1659 q1660 _ _ _ (@Cash.Proof.left1 ℝ _ _ q1639 q1659 _ _ (@Cash.Proof.aj ℝ _ q1639 q1659) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left0 ℝ _ q1645 q1646 q1660 _ _ (@Cash.Proof.aj ℝ _ q1645 q1660)
       (@Cash.Proof.aj ℝ _ _ q1646)) (@Cash.Proof.aj ℝ _ _ _)) :); have q1683 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q1581 q1663 q1682 :);
       have q1718 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q1466 q1683 q1717 :); have q1781 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q1004 q1718 q1780 :);
       have q1894 := (@Cash.L.weaken ℝ _ q109 1 3 rfl (Cash.L.refute _ _ q1022) :); have q1900 := (fun (q1882 : Cash.L.D q1885 3) => Cash.L.orClash _ _ _ _ q1893 q1894 (Cash.L.negD _ _ _ q1898 q1882) :);
       have q1901 := (@Cash.L.unpackD ℝ q10 q1885 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1900) :); have q1907 := (Cash.Proof.heqMul _ _ _ q1901 (Cash.Proof.mulL _ _ _ _ _ _ q1905 q1902 q1906) :);
       have q1923 := (Cash.Proof.hadd _ _ _ _ _ q1907 q1922 (@Cash.Proof.left1 ℝ _ _ q1891 _ _ _ (@Cash.Proof.right0 ℝ _ q1919 q1920 q1891 _ _ (@Cash.Proof.aj ℝ _ q1891 q1919) (@Cash.Proof.aj ℝ _ _ q1920)) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q1924 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q1881 q1923 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ q1888 q1889 _ _ _ (@Cash.Proof.aj ℝ _ _ q1888) (@Cash.Proof.ajs ℝ _ _ q1889)
       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.right0 ℝ _ _ q1920 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q1920)) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q1949 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q1854 q1924 q1948 :); have q2177 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q1949 q2157
       (Cash.Proof.both _ _ _ _ _ _ _ q2175 q2170 q2176) :); have q2308 := (fun (q2306 : Cash.L.D q1185 6) => Cash.L.Product.conflict _ _ _ q836 _ _ _ q883 q2306 (Cash.L.refute _ _ q878) rfl :); have q2317 := (fun (q2304 : Cash.L.D
       (Cash.Proof.node q1187 q17) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q1191 q2075 (@Cash.Proof.left1 ℝ _ q1185 _ q64 _ q1185 q2293 (@Cash.Proof.azr ℝ _ q1185)) q2305 _ _ 6 _ (Cash.L.refute _ _ q2308) (@Cash.L.topD ℝ q10 q64)
       (Cash.L.negD _ _ 5 q2315 (Cash.L.packD _ _ q2313)) q2304 rfl :); have q2318 := (Cash.L.negD _ _ _ q2303 (Cash.L.refute _ _ q2317) :); have q2319 := (@Cash.L.unpackD ℝ q10 (Cash.Proof.node q1202 q218) Cash.Proof.Kind.ge q2318 :);
       have q2332 := (Cash.Proof.hadd _ _ _ _ _ q2319 q2327 (Cash.Proof.left1 _ _ _ _ _ q2330 q2331) :); have q2339 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q2302 q2332 q2338 :);
       have q2340 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q2217 q2222) q2339 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q2220 q2221 _ _ _ (@Cash.Proof.aj ℝ _ q2221 _)
       (@Cash.Proof.aj ℝ _ q2220 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q2354 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q2202 q2340 (Cash.Proof.both _ _ _ _ _ _ _ q2351 q2349 q2353) :);
       have q2413 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q2354 q2404 (Cash.Proof.left1 _ _ _ _ _ q2411 q2412) :); have q2710 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q2413 q2675 q2709 :);
       have q2769 := (@Cash.L.weaken ℝ _ q135 1 3 rfl (Cash.L.refute _ _ q1020) :); have q2770 := (fun (q2760 : Cash.L.D q2763 3) => Cash.L.orClash _ _ _ _ q2768 q2769 q2760 :); have q2771 := (@Cash.L.unpackD ℝ q10 q2763 Cash.Proof.Kind.eq
       (Cash.L.refute _ _ q2770) :); have q2772 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2756 q2759) q2771 (@Cash.Proof.right1 ℝ _ q2762 q1547 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q1547 _ _ (@Cash.Proof.aj ℝ _ _ q1547)
       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q2762 _)) :); have q2803 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q2772 q2794 q2802 :); have q2813 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2745 q2803
       (Cash.Proof.both _ _ _ _ _ _ _ q2805 q2811 q2812) :); have q2916 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2813 q2897 (Cash.Proof.both _ _ _ _ _ _ _ q2906 q2914 q2915) :);
       have q2956 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q2710 q2916 q2955 :); have q3031 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q2177 q2956 q3030 :);
       have q3108 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q1781 q3031 q3107 :); have q3109 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q219 q3108 (@Cash.Proof.both ℝ _ _ q218 q14 q17 _ _ _ q1487 q2188
       (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) :); (Cash.Proof.hfalse q3109 :)
     exact Classical.byContradiction q3110))
  refine ⟨⟨I⟩, ⟨Ω, y, x, fun i => ⟨⟨on' i, fun _ => haze _⟩,
    fun u a => by simpa using (fit i).1 u a⟩, fun _ _ =>
    hue.by_eq (fun _ _ e => by cases e; rfl), inj'⟩, ⟨c.trans (cost.trans ?_),?_⟩⟩
  · exact le_of_eq (by ring)
  · change (A.e - t.s^10) * (t.base * Nat.card I) ≤ y.e
    linarith only [less,rate]

lemma CheapSource.nn {r} {P : Source A r} (h : CheapSource P) :
    0 ≤ A.h := by
  (set_option backward.isDefEq.respectTransparency false in
   let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q4 := t.toDial
   let q5 : ℝ := Nat.cast q4.N
   let q6 := Cash.Proof.pre q5 10000 Cash.Proof.eps
   let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   let q25 := Cash.Proof.pre q5 1 Cash.Proof.eps
   let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
   let q28 : ℝ := Nat.cast q4.I.G
   let q29 := Cash.Proof.pre q28 10000 Cash.Proof.eps
   let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
   let q48 := Cash.Proof.pre q28 1 Cash.Proof.eps
   let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ q48
   let q51 := q4.I.L
   let q52 := Cash.Proof.pre q51 32 Cash.Proof.eps
   let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
   let q59 := Cash.Proof.pre q51 1 Cash.Proof.eps
   let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
   have q61 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q63 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
   have q64 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
     (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q61 (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q62 q63
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q66 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
   have q67 := Cash.L.assemble _ _ _ _ _ _ q64 q64 (@Cash.Proof.hpos ℝ q3 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨8, 0, 0⟩) rfl) q65 q66
   have q68 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q70 := Cash.L.assemble _ _ _ _ _ _ q67 q68 (@Cash.Proof.hpos ℝ q3 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨15625, 0, 0⟩) rfl) q69 (@Cash.Proof.aj ℝ _ _ _)
   have q71 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
   have q72 := Cash.Proof.left0 _ _ _ _ _ q71 (@Cash.Proof.azl ℝ q3 q60)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q74 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
   have q75 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q3 (⟨1000000, 0, 0⟩) rfl) q73 q74
   have q76 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
   have q77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 1000000) q76
   have q78 := @Cash.Proof.ajs ℝ q3 q60 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
   have q79 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q51) q77 q78
   have q80 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q79 (And.left (Dial.pay q4))
   have q81 := @Cash.Proof.cLeaf ℝ q3 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q82 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q60 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q59) Cash.Proof.z Cash.Proof.z Cash.Proof.z q71 q81
     (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q83 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ q3 q59) (@Eq.refl Bool true)
   have q85 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q59)
   have q86 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q83 q84 q85) (Cash.L.negD _ _ 5 q82 (Cash.L.packD _ _ q80))
   have q87 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q88 := @Cash.Proof.cLeaf ℝ q3 q59 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
   have q89 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q59) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
     ⟨1, 0, 999999⟩ q59) Cash.Proof.z Cash.Proof.z Cash.Proof.z q87 q88 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q59) rfl
   have q92 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q60
   have q93 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ q59) (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q60 (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q60) q90 q91 q92
   have q94 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q3 (⟨1000000, 0, 0⟩) rfl) q93 (Cash.L.negD _ _ _ q89 q86)
   have q95 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) q95 rfl
   let q97 := Cash.Proof.pre (Cash.L.Lg q60) 1 Cash.Proof.eps
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q97) (@Eq.refl Bool true)
   have q99 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨6, 0, 0⟩) (⟨0, 1, 0⟩) q99 (@Eq.refl Bool true)
   let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ q97
   have q102 := @Cash.Proof.aj ℝ q3 q101 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q103 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q101 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q104 := Cash.Proof.mulL _ _ _ _ _ _ q96 (Cash.Proof.mulL _ _ _ _ _ _ q98 q100 q102) q103
   have q105 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q106 := @Cash.Proof.cLeaf ℝ q3 q97 (⟨0, 1, 5⟩) (⟨1, 0, 5⟩) rfl
   have q107 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
   have q108 := Cash.Proof.both _ _ _ _ _ _ _ q106 q107 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q109 := Cash.Proof.both _ _ _ _ _ _ _ q105 q108 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q110 := @Cash.L.topD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 5⟩ q97) (Cash.Proof.leaf
     ⟨1, 0, 5⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
   have q111 := Cash.L.posScaleD _ _ _ 7 (@Cash.Proof.hpos ℝ q3 (⟨6, 0, 0⟩) rfl) q104 (Cash.L.negD _ _ _ q109 q110)
   have q113 := fun (q58 : Cash.L.D q60 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q60) q70 q72 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
     (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) _ _ _ _ q58 q75 q94 q111 rfl
   have q115 := fun (q57 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q51 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q51 _ _ _ 1 1
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q113) (Cash.L.refute _ _ q113) q57 rfl
   have q117 := fun (q56 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q51 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q51 _ _ _ 2 2
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q115) (Cash.L.refute _ _ q115) q56 rfl
   have q119 := fun (q55 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q51 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q51 _ _ _ 4 4
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q117) (Cash.L.refute _ _ q117) q55 rfl
   have q121 := fun (q54 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q51 16 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q51 _ _ _ 8 8
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q119) (Cash.L.refute _ _ q119) q54 rfl
   have q123 := fun (q50 : Cash.L.D q53 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ q52 _ _ _ (@Cash.Proof.preB ℝ _ q51 _ _ _ 16 16 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q121)
     (Cash.L.refute _ _ q121) q50 rfl
   have q124 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 q51)
   have q125 := Cash.Proof.preB q51 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q125 rfl
   have q127 := Cash.Proof.preB q51 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 rfl
   have q129 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q124 q126) q128
   have q130 := Cash.Proof.preB q51 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q130 rfl
   have q132 := Cash.Proof.preB q51 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q132 rfl
   have q134 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q129 q131) q133
   have q135 := Cash.Proof.preB q51 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q135 rfl
   have q137 := @Cash.Proof.cLeaf ℝ q3 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q138 := @Cash.Proof.normNeg ℝ _ (q51 ^ 32 :) q53 (Cash.Proof.leaf ⟨0, 1, 0⟩ q52) (Cash.Proof.powDouble _ _ _ _ q134 q136) q137
   have q139 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q28) q138 (@Cash.Proof.ajs ℝ _ q49 _)
   have q140 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q139 (And.left (And.right (Dial.pay q4)))
   have q141 := @Cash.Proof.cLeaf ℝ q3 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q142 := @Cash.Proof.cLeaf ℝ q3 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q143 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q52) q49 q53 (Cash.Proof.leaf ⟨0, 1, 0⟩ q48) Cash.Proof.z Cash.Proof.z Cash.Proof.z q141 q142 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q144 := @Cash.Proof.cLeaf ℝ q3 q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q145 := @Cash.Proof.both ℝ _ q53 (Cash.Proof.leaf ⟨0, 1, 0⟩ q48) (Cash.Proof.leaf ⟨0, 1, 0⟩ q52) q49 Cash.Proof.z Cash.Proof.z Cash.Proof.z q137 q144 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q146 := Cash.L.negD _ _ 6 q145 (Cash.L.negD _ _ 5 q143 (Cash.L.packD _ _ q140))
   have q147 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q52) q49 q53 Cash.Proof.z q49 q141 (@Cash.Proof.azl ℝ q3 q49)
   let q148 := Cash.Proof.pre (Cash.L.Lg q53) 1 Cash.Proof.eps
   have q149 := @Cash.Proof.cLeaf ℝ q3 q148 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q150 := Cash.Proof.pre (Cash.L.Lg q49) 1 Cash.Proof.eps
   have q151 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q150)
   have q152 := @Cash.Proof.cLeaf ℝ q3 q148 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q153 := @Cash.Proof.cLeaf ℝ q3 q150 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q154 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q148) (Cash.Proof.leaf ⟨0, 1, 0⟩ q150) (Cash.Proof.leaf ⟨0, 1, 0⟩ q148) (Cash.Proof.leaf ⟨1, 0, 0⟩ q150) Cash.Proof.z Cash.Proof.z Cash.Proof.z q152 q153
     (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q155 := @Cash.L.topD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q148) (Cash.Proof.leaf ⟨0, 1, 0⟩ q150))
   have q157 := fun (q47 : Cash.L.D q49 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q49) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q53) q147 (Cash.Proof.left0 _ _ _ _ _ q149 q151) _ _ 5 7 q47
     (Cash.L.refute _ _ q123) q146 (Cash.L.negD _ _ _ q154 q155) (@Eq.refl Bool true)
   have q159 := fun (q46 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q28 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q28 _ _ _ 1 1
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q157) (Cash.L.refute _ _ q157) q46 rfl
   have q161 := fun (q45 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q28 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q28 _ _ _ 2 2
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q159) (Cash.L.refute _ _ q159) q45 rfl
   have q163 := fun (q44 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q28 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q28 _ _ _ 4 4
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q161) (Cash.L.refute _ _ q161) q44 rfl
   have q165 := fun (q43 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q28 9 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q28 _ _ _ 8 1
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q163) (Cash.L.refute _ _ q157) q43 rfl
   have q167 := fun (q42 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q28 18 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q28 _ _ _ 9 9
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q165) (Cash.L.refute _ _ q165) q42 rfl
   have q169 := fun (q41 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q28 19 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q28 _ _ _ 18 1
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q167) (Cash.L.refute _ _ q157) q41 rfl
   have q171 := fun (q40 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q28 38 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q28 _ _ _ 19 19
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q169) (Cash.L.refute _ _ q169) q40 rfl
   have q173 := fun (q39 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q28 39 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q28 _ _ _ 38 1
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q171) (Cash.L.refute _ _ q157) q39 rfl
   have q175 := fun (q38 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q28 78 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q28 _ _ _ 39 39
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q173) (Cash.L.refute _ _ q173) q38 rfl
   have q177 := fun (q37 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q28 156 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q28 _ _ _ 78 78
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q175) (Cash.L.refute _ _ q175) q37 rfl
   have q179 := fun (q36 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q28 312 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q28 _ _ _ 156 156
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q177) (Cash.L.refute _ _ q177) q36 rfl
   have q181 := fun (q35 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q28 624 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q28 _ _ _ 312 312
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q179) (Cash.L.refute _ _ q179) q35 rfl
   have q183 := fun (q34 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q28 625 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q28 _ _ _ 624 1
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q181) (Cash.L.refute _ _ q157) q34 rfl
   have q185 := fun (q33 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q28 1250 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q28 _ _ _ 625 625
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q183) (Cash.L.refute _ _ q183) q33 rfl
   have q187 := fun (q32 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q28 2500 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q28 _ _ _ 1250 1250
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q185) (Cash.L.refute _ _ q185) q32 rfl
   have q189 := fun (q31 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q28 5000 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q28 _ _ _ 2500 2500
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q187) (Cash.L.refute _ _ q187) q31 rfl
   have q191 := fun (q27 : Cash.L.D q30 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ q29 _ _ _ (@Cash.Proof.preB ℝ _ q28 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q189)
     (Cash.L.refute _ _ q189) q27 rfl
   have q192 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 q28)
   have q193 := Cash.Proof.preB q28 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q193 rfl
   have q195 := Cash.Proof.preB q28 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q195 rfl
   have q197 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q192 q194) q196
   have q198 := Cash.Proof.preB q28 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q198 rfl
   have q200 := Cash.Proof.preB q28 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q201 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q200 rfl
   have q202 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q197 q199) (@Cash.Proof.normAtom ℝ q3 q28) q201
   have q203 := Cash.Proof.preB q28 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q203 rfl
   have q205 := Cash.Proof.preB q28 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q206 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q205 rfl
   have q207 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q202 q204) (@Cash.Proof.normAtom ℝ q3 q28) q206
   have q208 := Cash.Proof.preB q28 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q208 rfl
   have q210 := Cash.Proof.preB q28 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q211 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q210 rfl
   have q212 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q207 q209) (@Cash.Proof.normAtom ℝ q3 q28) q211
   have q213 := Cash.Proof.preB q28 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q213 rfl
   have q215 := Cash.Proof.preB q28 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q216 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q215 rfl
   have q217 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q212 q214) q216
   have q218 := Cash.Proof.preB q28 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q218 rfl
   have q220 := Cash.Proof.preB q28 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q221 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q220 rfl
   have q222 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q217 q219) q221
   have q223 := Cash.Proof.preB q28 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q224 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q223 rfl
   have q225 := Cash.Proof.powSucc _ _ _ _ _ q222 (@Cash.Proof.normAtom ℝ q3 q28) q224
   have q226 := Cash.Proof.preB q28 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q227 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q226 rfl
   have q228 := Cash.Proof.preB q28 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q228 rfl
   have q230 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q225 q227) q229
   have q231 := Cash.Proof.preB q28 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q231 rfl
   have q233 := Cash.Proof.preB q28 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q234 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q233 rfl
   have q235 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q230 q232) q234
   have q236 := @Cash.Proof.cLeaf ℝ q3 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q237 := @Cash.Proof.normNeg ℝ _ (q28 ^ 10000 :) q30 (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) q235 q236
   have q238 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q5) q237 (@Cash.Proof.ajs ℝ _ q26 _)
   have q239 := And.left (And.right (And.right (And.right (Dial.pay q4))))
   have q240 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q238 q239
   have q241 := @Cash.Proof.cLeaf ℝ q3 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q242 := @Cash.Proof.cLeaf ℝ q3 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q243 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) q26 q30 (Cash.Proof.leaf ⟨0, 1, 0⟩ q25) Cash.Proof.z Cash.Proof.z Cash.Proof.z q241 q242 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q244 := @Cash.Proof.cLeaf ℝ q3 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q245 := @Cash.Proof.both ℝ _ q30 (Cash.Proof.leaf ⟨0, 1, 0⟩ q25) (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) q26 Cash.Proof.z Cash.Proof.z Cash.Proof.z q236 q244 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q246 := Cash.L.negD _ _ 6 q245 (Cash.L.negD _ _ 5 q243 (Cash.L.packD _ _ q240))
   have q247 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) q26 q30 Cash.Proof.z q26 q241 (@Cash.Proof.azl ℝ q3 q26)
   let q248 := Cash.Proof.pre (Cash.L.Lg q30) 1 Cash.Proof.eps
   have q249 := @Cash.Proof.cLeaf ℝ q3 q248 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q250 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q26) 1 Cash.Proof.eps)
   have q251 := Cash.Proof.left1 _ _ _ _ _ q249 (@Cash.Proof.azr ℝ q3 q250)
   have q252 := @Cash.L.topD ℝ q3 (Cash.Proof.node q250 (Cash.Proof.leaf ⟨0, 1, 0⟩ q248))
   have q254 := fun (q24 : Cash.L.D q26 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q26) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q30) q247 q251 _ _ 5 _ q24 (Cash.L.refute _ _ q191) q246 q252
     (@Eq.refl Bool true)
   have q256 := fun (q23 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q5 _ _ _ 1 1
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q254) (Cash.L.refute _ _ q254) q23 rfl
   have q258 := fun (q22 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q5 _ _ _ 2 2
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q256) (Cash.L.refute _ _ q256) q22 rfl
   have q260 := fun (q21 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q5 _ _ _ 4 4
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q258) (Cash.L.refute _ _ q258) q21 rfl
   have q262 := fun (q20 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 9 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q5 _ _ _ 8 1
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q260) (Cash.L.refute _ _ q254) q20 rfl
   have q264 := fun (q19 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 18 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q5 _ _ _ 9 9
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q262) (Cash.L.refute _ _ q262) q19 rfl
   have q266 := fun (q18 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 19 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q5 _ _ _ 18 1
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q264) (Cash.L.refute _ _ q254) q18 rfl
   have q268 := fun (q17 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 38 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q5 _ _ _ 19 19
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q266) (Cash.L.refute _ _ q266) q17 rfl
   have q270 := fun (q16 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 39 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q5 _ _ _ 38 1
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q268) (Cash.L.refute _ _ q254) q16 rfl
   have q272 := fun (q15 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 78 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q5 _ _ _ 39 39
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q270) (Cash.L.refute _ _ q270) q15 rfl
   have q274 := fun (q14 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 156 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q5 _ _ _ 78 78
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q272) (Cash.L.refute _ _ q272) q14 rfl
   have q276 := fun (q13 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 312 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q5 _ _ _ 156 156
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q274) (Cash.L.refute _ _ q274) q13 rfl
   have q278 := fun (q12 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 624 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q5 _ _ _ 312 312
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q276) (Cash.L.refute _ _ q276) q12 rfl
   have q280 := fun (q11 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 625 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q5 _ _ _ 624 1
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q278) (Cash.L.refute _ _ q254) q11 rfl
   have q282 := fun (q10 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 1250 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q5 _ _ _ 625 625
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q280) (Cash.L.refute _ _ q280) q10 rfl
   have q284 := fun (q9 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 2500 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q5 _ _ _ 1250 1250
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q282) (Cash.L.refute _ _ q282) q9 rfl
   have q286 := fun (q8 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 5000 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q5 _ _ _ 2500 2500
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q284) (Cash.L.refute _ _ q284) q8 rfl
   have q288 := fun (q2 : Cash.L.D q7 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ q6 _ _ _ (@Cash.Proof.preB ℝ _ q5 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q286)
     (Cash.L.refute _ _ q286) q2 rfl
   let q290 : ℝ := Nat.cast q4.n
   let q291 := Cash.Proof.pre q290 1 Cash.Proof.eps
   let q292 := Cash.Proof.leaf ⟨1, 0, 0⟩ q291
   have q293 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre A.h 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q294 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre A.h 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q295 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 A.h) q294
   have q296 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre A.h 1 Cash.Proof.eps))
   have q297 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q295 q296
   let q300 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre A.h 1 q291)
   let q301 : ℝ := Cash.Proof.pre (Nat.cast (Nat.card r.label)) 1 Cash.Proof.eps
   let q302 := Cash.Proof.pre (Theater.base t) 1 q301
   have q303 := Cash.Proof.preL q290 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q302)
   have q304 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL A.h _ _ _ 1 q303) (@Eq.refl Bool true)
   let q306 := Cash.Proof.leaf ⟨1, 0, 0⟩ q302
   have q307 := Cash.Proof.preL (Theater.base t) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q301)
   have q308 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q307 rfl
   let q310 := Cash.Proof.pre (Theater.base t) 1 Cash.Proof.eps
   let q311 := Cash.Proof.leaf ⟨1, 0, 0⟩ q310
   have q312 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q313 := Cash.Proof.left0 _ _ _ _ _ q312 (@Cash.Proof.azl ℝ q3 q311)
   have q314 := @Cash.Proof.cLeaf ℝ q3 q310 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q315 := Cash.Proof.both _ _ _ _ _ _ _ q87 q314 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q316 := @Cash.Proof.cLeaf ℝ q3 q310 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q317 := Cash.Proof.both _ _ _ _ _ _ _ q312 q316 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q318 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q311 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q87) (@Cash.Proof.ajs ℝ _ q311 _)) (base_ge t)
   have q319 := Cash.L.negD _ _ 6 q315 (Cash.L.negD _ _ 5 q317 (Cash.L.packD _ _ q318))
   have q321 := fun (q309 : Cash.L.D q311 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q311) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q313 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q309 q74 q319
     (@Cash.L.topD ℝ _ _) rfl
   have q323 := @Cash.Proof.normAtom ℝ q3 (Nat.cast (Nat.card r.label))
   have q324 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q325 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q3) (@Cash.Proof.normOne ℝ q3) q324
   have q326 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q325 q87
   have q327 := Cash.Proof.normSub _ _ _ _ _ q323 q326 (@Cash.Proof.ajs ℝ _ _ _)
   have q328 := @Nat.card_pos _ (Shard.nonempty r) (@Finite.of_fintype r.label r.fintype)
   have q329 := @Cash.Proof.sendGap ℝ q3 ℕ (Cash.embeddingNat ℝ) 0 (Nat.card r.label) rfl q328
   have q330 := Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ q327 q329)
   have q331 := @Cash.Proof.cLeaf ℝ q3 q301 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q332 := Cash.Proof.both _ _ _ _ _ _ _ q312 q331 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q333 := @Cash.Proof.cLeaf ℝ q3 q301 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q334 := Cash.Proof.both _ _ _ _ _ _ _ q87 q333 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q335 := Cash.L.negD _ _ 6 q334 (Cash.L.negD _ _ 5 q332 q330)
   have q337 := fun (q322 : Cash.L.D (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 : Cash.Proof.Q } q301) (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _)
     (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q312 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q322 q74 q335 (@Cash.L.topD ℝ _ _) rfl
   have q339 := fun (q305 : Cash.L.D q306 6) => Cash.L.Product.conflict _ _ _ q308 _ _ _ (Cash.L.refute _ _ q321) (Cash.L.refute _ _ q337) q305 rfl
   let q341 := Cash.Proof.pre A.h 1 (Cash.Proof.pre q290 1 q302)
   let q342 := Cash.Proof.leaf ⟨1, 0, 0⟩ q341
   have q343 := @Desk.ht_nonneg _ _ (Theater.num t) _ _ P.Ω (@laws t.scene _ _ (Theater.num t) t.C t.kit) P.desk
   have q344 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) q343
   have q345 := Cash.Proof.preL A.h _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q291)
   have q346 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q345 rfl
   have q347 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 A.h) (@Cash.Proof.normAtom ℝ q3 q290) q346
   have q348 := Cash.Proof.normMul _ _ _ _ _ q347 (@Cash.Proof.normMul ℝ _ _ _ q311 _ q306 (@Cash.Proof.normAtom ℝ _ _) q323 q308) q304
   have q349 := Theater.num t
   let q350 := Cash.Proof.pre (Desk.ht P.desk) 1 Cash.Proof.eps
   have q351 := @Cash.Proof.cLeaf ℝ q3 q350 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q352 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Desk.ht P.desk)) q351
   have q353 := @Cash.Proof.ajs ℝ q3 q342 (Cash.Proof.leaf ⟨0, 1, 0⟩ q350)
   have q354 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q348 q352 q353) (cost h)
   have q355 := @Cash.Proof.cLeaf ℝ q3 q350 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q356 := @Cash.Proof.cLeaf ℝ q3 q341 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q357 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q350) q342 (Cash.Proof.leaf ⟨1, 0, 0⟩ q350) (Cash.Proof.leaf ⟨0, 1, 0⟩ q341) Cash.Proof.z Cash.Proof.z Cash.Proof.z q355 q356 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q358 := @Cash.Proof.cLeaf ℝ q3 q341 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q359 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q350) (Cash.Proof.leaf ⟨0, 1, 0⟩ q341) (Cash.Proof.leaf ⟨0, 1, 0⟩ q350) q342 Cash.Proof.z Cash.Proof.z Cash.Proof.z q351 q358 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q360 := Cash.L.negD _ _ 6 q359 (Cash.L.negD _ _ 5 q357 (Cash.L.packD _ _ q354))
   have q361 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ q350)
   have q362 := Cash.Proof.left0 _ _ _ _ _ q355 (@Cash.Proof.azl ℝ q3 q342)
   let q363 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q350)) 1 Cash.Proof.eps
   have q364 := @Cash.Proof.cLeaf ℝ q3 q363 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q365 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q342) 1 Cash.Proof.eps)
   have q366 := Cash.Proof.left1 _ _ _ _ _ q364 (@Cash.Proof.azr ℝ q3 q365)
   have q367 := @Cash.L.topD ℝ q3 (Cash.Proof.node q365 (Cash.Proof.leaf ⟨0, 1, 0⟩ q363))
   have q369 := fun (q340 : Cash.L.D q342 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q342) q361 q362 q366 _ 5 5 _ q340 (Cash.L.packD _ _ q344) q360 q367 (@Eq.refl Bool true)
   have q372 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q373 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q290) q372 (@Cash.Proof.azr ℝ q3 q292)
   have q374 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q373 (@Cash.Rules.natNonneg ℝ q3 q4.n)
   have q378 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ q323 q372 (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q3 (Nat.card r.label))
   have q380 := fun (q377 : Cash.L.D q306 2) => Cash.L.Product.conflict _ _ _ q308 _ 5 _ (Cash.L.refute _ _ q321) (Cash.L.packD _ _ q378) q377 rfl
   have q388 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 q5)
   have q389 := Cash.Proof.preB q5 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q390 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q389 rfl
   have q391 := Cash.Proof.preB q5 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q392 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q391 rfl
   have q393 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q388 q390) q392
   have q394 := Cash.Proof.preB q5 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q395 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q394 rfl
   have q396 := Cash.Proof.preB q5 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q397 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q396 rfl
   have q398 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q393 q395) (@Cash.Proof.normAtom ℝ q3 q5) q397
   have q399 := Cash.Proof.preB q5 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q400 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q399 rfl
   have q401 := Cash.Proof.preB q5 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q402 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q401 rfl
   have q403 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q398 q400) (@Cash.Proof.normAtom ℝ q3 q5) q402
   have q404 := Cash.Proof.preB q5 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q405 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q404 rfl
   have q406 := Cash.Proof.preB q5 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q407 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q406 rfl
   have q408 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q403 q405) (@Cash.Proof.normAtom ℝ q3 q5) q407
   have q409 := Cash.Proof.preB q5 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q410 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q409 rfl
   have q411 := Cash.Proof.preB q5 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q412 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q411 rfl
   have q413 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q408 q410) q412
   have q414 := Cash.Proof.preB q5 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q415 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q414 rfl
   have q416 := Cash.Proof.preB q5 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q417 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q416 rfl
   have q418 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q413 q415) q417
   have q419 := Cash.Proof.preB q5 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q420 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q419 rfl
   have q421 := Cash.Proof.powSucc _ _ _ _ _ q418 (@Cash.Proof.normAtom ℝ q3 q5) q420
   have q422 := Cash.Proof.preB q5 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q423 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q422 rfl
   have q424 := Cash.Proof.preB q5 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q425 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q424 rfl
   have q426 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q421 q423) q425
   have q427 := Cash.Proof.preB q5 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q428 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q427 rfl
   have q429 := Cash.Proof.preB q5 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q430 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q429 rfl
   have q431 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q426 q428) q430
   have q432 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q433 := @Cash.Proof.normNeg ℝ _ (q5 ^ 10000 :) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) q431 q432
   have q434 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q290) q433 (@Cash.Proof.ajs ℝ _ q292 _)
   have q435 := And.right (And.right (And.right (And.right (Dial.pay q4))))
   have q436 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q434 (And.left q435)
   have q437 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q438 := @Cash.Proof.cLeaf ℝ q3 q291 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q439 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) q292 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q291) Cash.Proof.z Cash.Proof.z Cash.Proof.z q437 q438 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q440 := @Cash.Proof.cLeaf ℝ q3 q291 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q441 := @Cash.Proof.left1 ℝ _ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q291) q292 Cash.Proof.z q7 q440 (@Cash.Proof.azr ℝ q3 q7)
   let q442 := Cash.Proof.pre (Cash.L.Lg q292) 1 Cash.Proof.eps
   have q443 := @Cash.Proof.cLeaf ℝ q3 q442 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q444 := Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps
   have q445 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q444)
   have q446 := @Cash.Proof.cLeaf ℝ q3 q442 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q447 := @Cash.Proof.cLeaf ℝ q3 q444 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q448 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q442) (Cash.Proof.leaf ⟨0, 1, 0⟩ q444) (Cash.Proof.leaf ⟨0, 1, 0⟩ q442) (Cash.Proof.leaf ⟨1, 0, 0⟩ q444) Cash.Proof.z Cash.Proof.z Cash.Proof.z q446 q447
     (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q449 := @Cash.L.topD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q442) (Cash.Proof.leaf ⟨0, 1, 0⟩ q444))
   have q451 := fun (q1 : ¬0 ≤ A.h) => have q298 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q297 (Cash.Proof.negLE _ _ _ q1) :); have q376 := (fun (q371 : Cash.L.D q300 1) => Cash.L.Product.conflict _ _ _ q346 2 5 _
     (Cash.L.negD _ _ 1 q293 (Cash.L.packD _ _ q298)) (@Cash.L.packD ℝ _ q292 Cash.Proof.Kind.ge q374) q371 rfl :); have q382 := (fun (q370 : Cash.L.D q342 1) => Cash.L.Product.conflict _ _ _ q304 _ _ _ (Cash.L.refute _ _ q376)
     (Cash.L.refute _ _ q380) q370 rfl :); have q383 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q369) (Cash.L.refute _ _ q382) :); have q385 := (fun (q299 : Cash.L.D q300 3) => Cash.L.Product.conflict _ _ _ q304 _ _ _ q299
     (Cash.L.refute _ _ q339) q383 rfl :); have q387 := (fun (q289 : Cash.L.D q292 3) => Cash.L.Product.conflict _ _ _ q346 2 _ _ (Cash.L.negD _ _ 1 q293 (Cash.L.packD _ _ q298)) q289 (Cash.L.refute _ _ q385) (@Eq.refl Bool true) :);
     (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q7) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q292) q441 (Cash.Proof.left0 _ _ _ _ _ q443 q445) _ _ 6 7 (Cash.L.refute _ _ q288)
        (Cash.L.refute _ _ q387) (Cash.L.negD _ _ 5 q439 (Cash.L.packD _ _ q436)) (Cash.L.negD _ _ _ q448 q449) (@Eq.refl Bool true) :)
   exact Classical.byContradiction q451)

end Mask
end OAI.NumberTheory.EllipticRank.ANG
