-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Gate.Dial
public import OAI.NumberTheory.EllipticRank.Housing.Bounds

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Housing

namespace Dial

variable (d : Dial)

/-- Translator share. -/
def v := d.eps ^ 2

theorem M_H : (d.I.M : ℝ)^100000 ≤ d.I.H := by
  apply pow_le_pow_right₀
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 : ℝ := Nat.cast d.I.M
     let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q5 : ℝ := Nat.cast d.I.G
     let q6 := RankCircuits.Cash.Proof.pre q5 64 RankCircuits.Cash.Proof.eps
     let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
     have q8 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
     have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 32 32 q8) rfl
     have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 16 16 q8) rfl
     have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 8 8 q8) rfl
     have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 4 4 q8) rfl
     have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q8) rfl
     have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q8) rfl
     let q21 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
     let q22 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21
     have q23 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q22
     let q25 := d.I.L
     let q26 := RankCircuits.Cash.Proof.pre q25 32 RankCircuits.Cash.Proof.eps
     let q27 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26
     have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 16 16 q8) rfl
     have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 8 8 q8) rfl
     have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 4 4 q8) rfl
     have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 2 2 q8) rfl
     have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 1 1 q8) rfl
     let q38 := RankCircuits.Cash.Proof.pre q25 1 RankCircuits.Cash.Proof.eps
     let q39 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q38
     have q40 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q39
     let q42 : ℝ := Nat.cast d.I.l
     let q43 := RankCircuits.Cash.Proof.pre q42 32 RankCircuits.Cash.Proof.eps
     let q44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43
     have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q42 _ _ _ 16 16 q8) rfl
     have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q42 _ _ _ 8 8 q8) rfl
     have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q42 _ _ _ 4 4 q8) rfl
     have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q42 _ _ _ 2 2 q8) rfl
     have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q42 _ _ _ 1 1 q8) rfl
     let q55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q42 1 RankCircuits.Cash.Proof.eps)
     have q56 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q55
     let q58 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast d.I.J) 1 RankCircuits.Cash.Proof.eps
     let q59 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q58
     have q60 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q59
     have q61 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl
     have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q8 rfl
     have q63 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
       (⟨6, 0, 0⟩) rfl
     have q64 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q65 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
     have q66 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
     have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q8 rfl
     have q68 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
       (⟨3, 0, 0⟩) rfl
     have q69 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl)
       (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q8 rfl) (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q64 q65 q66 q67 q68
     have q70 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q69 q69 q61 q61 q62 q63
     have q71 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨125, 0, 0⟩) rfl
     have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨125, 0, 0⟩) (⟨125, 0, 0⟩) (⟨15625, 0, 0⟩) q8 rfl
     have q73 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
       (⟨6, 0, 0⟩) rfl
     have q74 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q75 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨25, 0, 0⟩) rfl
     have q76 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl
     have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨5, 0, 0⟩) (⟨125, 0, 0⟩) q8 rfl
     have q78 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
       (⟨3, 0, 0⟩) rfl
     have q79 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl)
       (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q8 rfl) (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q74 q75 q76 q77 q78
     have q80 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q79 q79 q71 q71 q72 q73
     have q81 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨64, 0, 0⟩) rfl
     have q82 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨15625, 0, 0⟩) rfl
     have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q8 rfl
     have q84 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q70 q80 q81 q82 q83 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have q86 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q85 (@RankCircuits.Cash.Proof.azl ℝ q4 q59)
     have q87 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
     have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) q8 rfl
     have q89 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
     have q90 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q87 q88 (RankCircuits.Cash.L.packD _ _ q89)
     have q91 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999⟩) rfl
     have q92 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast d.I.J)
     have q93 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 10)
     have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q8 rfl
     have q95 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q93 q94
     have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q8 rfl
     have q97 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q95 (@RankCircuits.Cash.Proof.normNat ℝ q4 10) q96
     have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q8 rfl
     have q99 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q97 q98
     have q100 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 10 6) q99
     have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
     have q102 := @RankCircuits.Cash.Proof.ajs ℝ q4 q59 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps)
     have q103 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q92 (RankCircuits.Cash.Proof.normNeg _ _ _ q100 q101) q102
     have q104 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (10 ^ 6 :) d.I.J (Inv.Scale.large d.I)
     have q105 := RankCircuits.Cash.Proof.certify _ _ _ _ q103 q104
     have q106 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q107 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
     have q108 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q85 q106 q107
     have q109 := RankCircuits.Cash.L.negD _ _ 5 q108 (RankCircuits.Cash.L.packD _ _ q105)
     have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q8 rfl
     have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q58) rfl
     have q112 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q110 q111 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q113 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q91 q112 q109
     have q114 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q58 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
     have q116 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q114 q115 q107
     have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) q8 rfl
     have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q58) rfl
     have q119 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) q59
     have q120 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q117 q118 q119
     have q121 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q87 q120 (RankCircuits.Cash.L.negD _ _ _ q116 q113)
     have q122 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨6, 0, 0⟩) rfl
     have q123 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) q123 rfl
     have q125 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) q125 rfl
     let q127 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q59) 1 RankCircuits.Cash.Proof.eps
     have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q127) (@Eq.refl Bool true)
     let q129 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q127
     have q130 := @RankCircuits.Cash.Proof.aj ℝ q4 q129 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q131 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q128 q126 q130
     have q132 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q129 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
     have q133 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q124 q131 q132
     have q134 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q135 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q127 (⟨0, 1, 5⟩) (⟨1, 0, 5⟩) rfl
     have q136 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q137 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q127) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q127) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
       (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q135 q136 q107
     have q138 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q134 q137 q107
     have q139 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q127) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))))
     have q140 := RankCircuits.Cash.L.posScaleD _ _ _ 7 q122 q133 (RankCircuits.Cash.L.negD _ _ _ q138 q139)
     have q142 := fun (q57 : RankCircuits.Cash.L.D q59 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q60 q84 q86 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
       (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) _ _ _ _ q57 q90 q121 q140 rfl
     have q143 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge d.I.J d.I.l (Inv.Scale.J_le d.I)
     have q144 := RankCircuits.Cash.Proof.certify _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q42 _ q55 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q42) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q59 _ q92 q106)
       (@RankCircuits.Cash.Proof.aj ℝ _ q55 _)) q143
     have q145 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q146 := @RankCircuits.Cash.Proof.left1 ℝ _ q55 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q58) q59 RankCircuits.Cash.Proof.z q55 q145 (@RankCircuits.Cash.Proof.azr ℝ q4 q55)
     have q147 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q127 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q148 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q55) 1 RankCircuits.Cash.Proof.eps)
     have q149 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q147 (@RankCircuits.Cash.Proof.azr ℝ q4 q148)
     have q150 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node q148 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q127))
     have q152 := fun (q54 : RankCircuits.Cash.L.D q55 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q56 q60 q146 q149 _ _ 5 _ q54 (RankCircuits.Cash.L.refute _ _ q142) (RankCircuits.Cash.L.packD _ _ q144) q150
       (@Eq.refl Bool true)
     have q154 := fun (q52 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q42 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q53 _ _ _
       (RankCircuits.Cash.L.refute _ _ q152) (RankCircuits.Cash.L.refute _ _ q152) q52 rfl
     have q156 := fun (q50 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q42 4 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q51 _ _ _
       (RankCircuits.Cash.L.refute _ _ q154) (RankCircuits.Cash.L.refute _ _ q154) q50 rfl
     have q158 := fun (q48 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q42 8 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q49 _ _ _
       (RankCircuits.Cash.L.refute _ _ q156) (RankCircuits.Cash.L.refute _ _ q156) q48 rfl
     have q160 := fun (q46 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q42 16 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q47 _ _ _
       (RankCircuits.Cash.L.refute _ _ q158) (RankCircuits.Cash.L.refute _ _ q158) q46 rfl
     have q162 := fun (q41 : RankCircuits.Cash.L.D q44 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q45 _ _ _ (RankCircuits.Cash.L.refute _ _ q160) (RankCircuits.Cash.L.refute _ _ q160) q41 rfl
     have q163 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q42 1 q55 _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q42 q55 (@RankCircuits.Cash.Proof.normAtom ℝ _ q42)) q53) q51
     have q164 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q163 q49
     have q165 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q164 q47
     have q166 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q165 q45
     have q167 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q168 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q25) (RankCircuits.Cash.Proof.normNeg _ _ _ q166 q167) (@RankCircuits.Cash.Proof.ajs ℝ _ q39 _)
     have q169 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q168 (Inv.Scale.l_le d.I)
     have q170 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q171 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q172 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q170 q171 q107
     have q173 := RankCircuits.Cash.L.negD _ _ 5 q172 (RankCircuits.Cash.L.packD _ _ q169)
     have q174 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q175 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q167 q174 q107
     have q176 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q44
     have q177 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43) q39 q44 RankCircuits.Cash.Proof.z q39 q170 (@RankCircuits.Cash.Proof.azl ℝ q4 q39)
     let q178 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q44) 1 RankCircuits.Cash.Proof.eps
     have q179 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q178 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q180 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q39) 1 RankCircuits.Cash.Proof.eps
     have q181 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q180)
     have q182 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q179 q181
     have q183 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q178 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q184 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q180 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q185 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q178) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q180) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q178) (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ q180) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q183 q184 q107
     have q186 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q178) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q180))
     have q188 := fun (q37 : RankCircuits.Cash.L.D q39 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q40 q176 q177 q182 _ _ 5 7 q37 (RankCircuits.Cash.L.refute _ _ q162) (RankCircuits.Cash.L.negD _ _ 6 q175 q173)
       (RankCircuits.Cash.L.negD _ _ _ q185 q186) (@Eq.refl Bool true)
     have q190 := fun (q35 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q36 _ _ _
       (RankCircuits.Cash.L.refute _ _ q188) (RankCircuits.Cash.L.refute _ _ q188) q35 rfl
     have q192 := fun (q33 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 4 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ _ _
       (RankCircuits.Cash.L.refute _ _ q190) (RankCircuits.Cash.L.refute _ _ q190) q33 rfl
     have q194 := fun (q31 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 8 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _
       (RankCircuits.Cash.L.refute _ _ q192) (RankCircuits.Cash.L.refute _ _ q192) q31 rfl
     have q196 := fun (q29 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 16 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ _ _
       (RankCircuits.Cash.L.refute _ _ q194) (RankCircuits.Cash.L.refute _ _ q194) q29 rfl
     have q198 := fun (q24 : RankCircuits.Cash.L.D q27 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ (RankCircuits.Cash.L.refute _ _ q196) (RankCircuits.Cash.L.refute _ _ q196) q24 rfl
     have q199 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q25 2 _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q25 1 q39 _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q25 q39
       (@RankCircuits.Cash.Proof.normAtom ℝ q4 q25)) q36) q34) q32
     have q200 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q199 q30
     have q201 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q200 q28
     have q202 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q203 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q201 q202) (@RankCircuits.Cash.Proof.ajs ℝ _ q22 _)
     have q204 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q203 (Inv.Scale.L_le d.I)
     have q205 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q206 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q207 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q205 q206 q107
     have q208 := RankCircuits.Cash.L.negD _ _ 5 q207 (RankCircuits.Cash.L.packD _ _ q204)
     have q209 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q210 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q202 q209 q107
     have q211 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q27
     have q212 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26) q22 q27 RankCircuits.Cash.Proof.z q22 q205 (@RankCircuits.Cash.Proof.azl ℝ q4 q22)
     let q213 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q27) 1 RankCircuits.Cash.Proof.eps
     have q214 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q213 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q215 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q22) 1 RankCircuits.Cash.Proof.eps
     have q216 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q215)
     have q217 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q214 q216
     have q218 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q213 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q219 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q215 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q220 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q213) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q215) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q213) (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ q215) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q218 q219 q107
     have q221 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q213) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q215))
     have q223 := fun (q20 : RankCircuits.Cash.L.D q22 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q23 q211 q212 q217 _ _ 5 7 q20 (RankCircuits.Cash.L.refute _ _ q198) (RankCircuits.Cash.L.negD _ _ 6 q210 q208)
       (RankCircuits.Cash.L.negD _ _ _ q220 q221) (@Eq.refl Bool true)
     have q225 := fun (q18 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ _ _
       (RankCircuits.Cash.L.refute _ _ q223) (RankCircuits.Cash.L.refute _ _ q223) q18 rfl
     have q227 := fun (q16 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 4 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _
       (RankCircuits.Cash.L.refute _ _ q225) (RankCircuits.Cash.L.refute _ _ q225) q16 rfl
     have q229 := fun (q14 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 8 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q15 _ _ _
       (RankCircuits.Cash.L.refute _ _ q227) (RankCircuits.Cash.L.refute _ _ q227) q14 rfl
     have q231 := fun (q12 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 16 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q13 _ _ _
       (RankCircuits.Cash.L.refute _ _ q229) (RankCircuits.Cash.L.refute _ _ q229) q12 rfl
     have q233 := fun (q10 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 32 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q11 _ _ _
       (RankCircuits.Cash.L.refute _ _ q231) (RankCircuits.Cash.L.refute _ _ q231) q10 rfl
     have q235 := fun (q3 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q9 _ _ _ (RankCircuits.Cash.L.refute _ _ q233) (RankCircuits.Cash.L.refute _ _ q233) q3 rfl
     let q237 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
     let q238 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q237
     have q240 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q237 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q241 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q240
     have q242 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q237)
     have q243 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q241 q242
     have q250 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q237 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q251 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q114 q250 q107
     have q257 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q5 2 _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q5 1 q22 _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q5 q22
       (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5)) q19) q17) q15
     have q258 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q257 q13
     have q259 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q258 q11
     have q260 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q259 q9
     have q261 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q262 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q260 q261) (@RankCircuits.Cash.Proof.ajs ℝ _ q238 _)
     have q263 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q262 (Inv.Scale.G_le d.I)
     have q264 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q265 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q264 q240 q107
     have q266 := RankCircuits.Cash.L.negD _ _ 5 q265 (RankCircuits.Cash.L.packD _ _ q263)
     have q267 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q7
     have q268 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q238
     have q269 := @RankCircuits.Cash.Proof.left1 ℝ _ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q237) q238 RankCircuits.Cash.Proof.z q7 q250 (@RankCircuits.Cash.Proof.azr ℝ q4 q7)
     let q270 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q238) 1 RankCircuits.Cash.Proof.eps
     have q271 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q270 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q272 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps)
     have q273 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q271 (@RankCircuits.Cash.Proof.azr ℝ q4 q272)
     have q274 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node q272 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q270))
     have q276 := fun (q1 : ¬1 ≤ q2) => have q249 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q2 _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) q241
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q252 := (RankCircuits.Cash.L.negD _ _ 1 q251 (RankCircuits.Cash.L.packD _ _ q249) :); have q254 := (fun (q247 : 1 ≤ q2) =>
       have q248 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ q238 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
       (@RankCircuits.Cash.Proof.normOne ℝ _) q114) (@RankCircuits.Cash.Proof.ajs ℝ _ q238 _)) q247 :); have q253 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q248) q252 :); (RankCircuits.Cash.L.botD _ q253 :) :);
       have q256 := (fun (q236 : RankCircuits.Cash.L.D q238 3) => have q246 := (fun (q239 : q2 = 0) => have q244 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q243 q239 :);
       have q245 := (RankCircuits.Cash.L.intersect _ 4 3 (RankCircuits.Cash.L.packD _ _ q244) (@RankCircuits.Cash.L.negD ℝ _ q238 _ 3 q240 q236) :); (RankCircuits.Cash.L.botD _ q245 :) :); (Or.elim
       (RankCircuits.Cash.L.Rules.natGap d.I.M) q246 q254 :) :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q267 q268 q269 q273 _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q235) (RankCircuits.Cash.L.refute _ _ q256) q266 q274
                                                                    (@Eq.refl Bool true) :)
     exact Classical.byContradiction q276)
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := d.I.J ^ 4
     let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q5 : ℝ := Nat.cast d.I.J
     let q6 := RankCircuits.Cash.Proof.pre q5 4 RankCircuits.Cash.Proof.eps
     let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
     let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
     let q9 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
       (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 4⟩ q8) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
     have q10 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q7
     have q11 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
     have q12 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
     have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q12 rfl
     have q14 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩)
       (⟨4, 0, 0⟩) rfl
     have q15 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl)
       (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.epsL ℝ _ _) rfl) (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _
       (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.epsL ℝ _ _) rfl) (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q11 q11 q13 q14
     have q16 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q17 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨16, 0, 0⟩) rfl
     have q18 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
     have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q12 rfl
     have q20 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩)
       (⟨5, 0, 0⟩) rfl
     have q21 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q15 q16 q17 q18 q19 q20
     have q22 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q23 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨625, 0, 0⟩) rfl
     have q24 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl
     have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨625, 0, 0⟩) (⟨5, 0, 0⟩) (⟨3125, 0, 0⟩) q12 rfl
     have q26 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩)
       (⟨5, 0, 0⟩) rfl
     have q27 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨25, 0, 0⟩) rfl
     have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨25, 0, 0⟩) (⟨625, 0, 0⟩) q12 rfl
     have q29 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩)
       (⟨4, 0, 0⟩) rfl
     have q30 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q22 q22 q24 q24 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q12 rfl) (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl))
       (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q22 q22 q24 q24 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q12 rfl) (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q27 q27 q28 q29
     have q31 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q30 q22 q23 q24 q25 q26
     have q32 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨32, 0, 0⟩) rfl
     have q33 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨3125, 0, 0⟩) rfl
     have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨3125, 0, 0⟩) (⟨100000, 0, 0⟩) q12 rfl
     have q35 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q21 q31 q32 q33 q34 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 100000, 0⟩) (⟨100000, 0, 0⟩) rfl
     have q37 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q36 (@RankCircuits.Cash.Proof.azl ℝ q4 q7)
     have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q12) rfl
     let q41 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 2 RankCircuits.Cash.Proof.eps)
     have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q12) rfl
     let q44 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
     let q45 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44
     have q46 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q45
     have q47 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl
     have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q12 rfl
     have q49 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
       (⟨6, 0, 0⟩) rfl
     have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q12 rfl
     have q51 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
       (⟨3, 0, 0⟩) rfl
     have q52 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q16 q16 q18 q18 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q12 rfl)
       (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q16 q11 q18 q50 q51
     have q53 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q52 q52 q47 q47 q48 q49
     have q54 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨125, 0, 0⟩) rfl
     have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨125, 0, 0⟩) (⟨125, 0, 0⟩) (⟨15625, 0, 0⟩) q12 rfl
     have q56 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
       (⟨6, 0, 0⟩) rfl
     have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨5, 0, 0⟩) (⟨125, 0, 0⟩) q12 rfl
     have q58 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
       (⟨3, 0, 0⟩) rfl
     have q59 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q22 q22 q24 q24 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q12 rfl)
       (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q22 q27 q24 q57 q58
     have q60 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q59 q59 q54 q54 q55 q56
     have q61 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨64, 0, 0⟩) rfl
     have q62 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨15625, 0, 0⟩) rfl
     have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q12 rfl
     have q64 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q53 q60 q61 q62 q63 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have q66 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q65 (@RankCircuits.Cash.Proof.azl ℝ q4 q45)
     have q67 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
     have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) q12 rfl
     have q69 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
     have q70 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q67 q68 (RankCircuits.Cash.L.packD _ _ q69)
     have q71 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999⟩) rfl
     have q72 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 10)
     have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q12 rfl
     have q74 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q72 q73
     have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q12 rfl
     have q76 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q74 (@RankCircuits.Cash.Proof.normNat ℝ q4 10) q75
     have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q12 rfl
     have q78 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q76 q77
     have q79 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 10 6) q78
     have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
     have q81 := @RankCircuits.Cash.Proof.ajs ℝ q4 q45 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps)
     have q82 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q79 q80) q81
     have q83 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (10 ^ 6 :) d.I.J (Inv.Scale.large d.I)
     have q84 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q82 q83)
     have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q86 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
     have q87 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q65 q85 q86
     have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q12 rfl
     have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q44) rfl
     have q90 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q88 q89 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q91 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q71 q90 (RankCircuits.Cash.L.negD _ _ 5 q87 q84)
     have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q93 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q44 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
     have q94 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q92 q93 q86
     have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) q12 rfl
     have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q44) rfl
     have q97 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) q45
     have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q95 q96 q97
     have q99 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q67 q98 (RankCircuits.Cash.L.negD _ _ _ q94 q91)
     have q100 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨6, 0, 0⟩) rfl
     have q101 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) q101 rfl
     have q103 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) q103 rfl
     have q105 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q102 q104 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q106 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q45) 1 RankCircuits.Cash.Proof.eps
     have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q106) (@Eq.refl Bool true)
     let q108 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q106
     have q109 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q108
     have q110 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q105 q107 q109
     have q111 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q106 (⟨0, 1, 5⟩) (⟨1, 0, 5⟩) rfl
     have q112 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q114 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q112 q113 q86
     have q115 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q114 q111 q86
     let q116 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q106)
     have q117 := RankCircuits.Cash.L.negD _ _ _ q115 (@RankCircuits.Cash.L.topD ℝ q4 q116)
     have q118 := RankCircuits.Cash.L.posScaleD _ _ _ 7 q100 q110 q117
     have q120 := fun (q43 : RankCircuits.Cash.L.D q45 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q46 q64 q66 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) _ _ _ _ q43 q70 q99 q118 rfl
     have q122 := fun (q40 : RankCircuits.Cash.L.D q41 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q42 _ _ _ (RankCircuits.Cash.L.refute _ _ q120) (RankCircuits.Cash.L.refute _ _ q120) q40 rfl
     have q124 := fun (q38 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q39 _ _ _ (RankCircuits.Cash.L.refute _ _ q122) (RankCircuits.Cash.L.refute _ _ q122) q38 rfl
     have q125 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000, 0, 0⟩) rfl
     have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) q12 rfl
     have q127 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q128 := RankCircuits.Cash.L.posScaleD _ _ _ _ q125 q126 q127
     have q130 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
     have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 99999⟩) (⟨100000, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q6) rfl
     have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q126 q131 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q134 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨99999, 0, 0⟩) rfl
     have q135 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 99998⟩) rfl
     have q136 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5)
     have q137 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q136 q42
     have q138 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q137 q39
     have q139 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 d.I.J 4) q138
     have q140 := @RankCircuits.Cash.Proof.ajs ℝ q4 q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q141 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q139 (@RankCircuits.Cash.Proof.normOne ℝ q4) q140
     have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q143 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q92 q142 q86
     have q144 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q2) RankCircuits.Cash.Proof.eps) _ _ q141 q143
     have q145 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨100000, 0, 0⟩) (⟨0, 1, 0⟩) (⟨99999, 0, 0⟩) rfl
     let q146 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6
     have q147 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨99999, 0, 0⟩ RankCircuits.Cash.Proof.eps) q146
     have q148 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q145 q147
     have q149 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 100000) q144 q148
     have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨99999, 0, 0⟩) (⟨1, 0, 99998⟩) (⟨1, 0, 0⟩) q12 rfl
     have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 99998⟩) (⟨0, 1, 99998⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q6) rfl
     have q154 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q152 q153 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99999, 0, 0⟩) (⟨99999, 0, 0⟩) q12 rfl
     have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 99998⟩) (⟨99999, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q6) rfl
     have q158 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q156 q157 q147
     let q160 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨100000, 0, 0⟩ RankCircuits.Cash.Proof.eps) q146
     have q161 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q160
     have q162 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨99999, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) rfl
     have q163 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨100000, 0, 0⟩ RankCircuits.Cash.Proof.eps) q146
     have q164 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨99999, 0, 0⟩ RankCircuits.Cash.Proof.eps) q146 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨100000, 0, 0⟩ RankCircuits.Cash.Proof.eps) q160 q162 q163
     let q165 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q160) 1 RankCircuits.Cash.Proof.eps)
     have q168 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 99999⟩) (⟨1, 0, 99999⟩) rfl
     have q169 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q92 q168 q86
     have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000, 0, 0⟩) (⟨0, 100000, 0⟩) q12 rfl
     have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 99999⟩) (⟨100000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q6) rfl
     have q173 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 100000, 0⟩ RankCircuits.Cash.Proof.eps) q7
     have q174 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q171 q172 q173
     have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) q101 rfl
     have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4⟩) (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) (@Eq.refl Bool true)
     have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) q103 rfl
     let q179 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
     have q180 := @RankCircuits.Cash.Proof.aj ℝ q4 q179 (RankCircuits.Cash.Proof.leaf ⟨0, 5, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q181 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q177 q178 q180
     have q182 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 5, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q179 (RankCircuits.Cash.Proof.leaf ⟨0, 5, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
     have q183 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q176 q181 q182
     have q184 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
     let q185 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 4⟩ q8
     have q186 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 4⟩ q8) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q185 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q184 q113 q86
     have q187 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q112 q186 q86
     have q192 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
     have q193 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q194 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
     have q195 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q193 q194
     have q196 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q16 q195)
     have q197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q12 rfl
     have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q103 rfl
     have q199 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q197 q198 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q200 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q192 q199 q196
     have q201 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q200
     have q202 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨6317589667405172060487, 0, 10416624999999⟩) rfl
     have q203 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6317589667405172060487, 0, 10416624999999⟩) (⟨6317589667405172060487, 0, 10416624999999⟩) q12 rfl
     have q204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨6317589667405172060487, 0, 10416624999999⟩) (⟨0, 364574206376292, 416664⟩) q103 rfl
     have q205 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q203 q204 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q206 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q201 q202 q205
     have q207 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 83332⟩) rfl
     have q208 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) q208 rfl
     have q210 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q210 rfl
     have q212 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 193493, 0⟩)
       (⟨193493, 0, 0⟩) rfl
     have q213 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨83333, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q214 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q212 q213
     have q215 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q16 q22 q18 q24 q209 q211 q214 (@Eq.refl Bool true)
     have q216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 83332⟩) (⟨1, 0, 0⟩) q101 rfl
     have q217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 193493, 0⟩) (⟨1, 0, 83332⟩) (⟨0, 193493, 83332⟩) q103 rfl
     have q218 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q216 q217 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q219 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q207 q218 (RankCircuits.Cash.L.packD _ _ q215)
     have q220 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 193493, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q219
     have q221 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨19, 0, 4⟩) rfl
     have q222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨19, 0, 4⟩) (⟨19, 0, 4⟩) q101 rfl
     have q223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 193493, 83332⟩) (⟨19, 0, 4⟩) (⟨0, 3676367, 416664⟩) q103 rfl
     have q224 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q222 q223 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q225 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q220 q221 q224
     have q226 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 364574206376292, 416664⟩)
       (⟨0, 3676367, 416664⟩) (⟨0, 364574210052659, 416664⟩) rfl
     have q227 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨6317589667405172060487, 0, 10416624999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨19, 0, 4⟩ (RankCircuits.Cash.Proof.pre
       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q228 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨6317589667405172060487, 0, 10416624999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨19, 0, 4⟩
       (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 364574210052659, 416664⟩
       (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q229 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q227 q226 q228
     have q230 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q206 q225 q229
     have q231 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q41
     let q232 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q41) 1 RankCircuits.Cash.Proof.eps
     have q233 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q232 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q234 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q232 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q235 := @RankCircuits.Cash.Proof.left1 ℝ _ q179 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q232) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q232) RankCircuits.Cash.Proof.z q179 q234 (@RankCircuits.Cash.Proof.azr ℝ q4 q179)
     have q236 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q231 q10 q39 q233 q235
     have q237 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q236)
     have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
     have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 4⟩) (⟨0, 2, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q232) (@Eq.refl Bool true)
     let q240 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 4⟩ q232
     have q241 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q238 q239 (@RankCircuits.Cash.Proof.aj ℝ q4 q185 q240)
     have q242 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
     have q243 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
     have q244 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q245 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q243 q244
     have q246 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q16 q245)
     have q247 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q243 q113 q86
     have q248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q12 rfl
     have q249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q103 rfl
     have q250 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q248 q249 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q251 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q242 q250 (RankCircuits.Cash.L.negD _ _ 1 q247 q246)
     have q252 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
       (⟨50000000, 0, 34657358⟩) rfl
     have q253 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q92 q252 q86
     have q254 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q253 q251)
     have q255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6317589667405172060487, 0, 10416624999999⟩) (⟨0, 6317589667405172060487, 10416624999999⟩) q12 rfl
     have q256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨6317589667405172060487, 0, 10416624999999⟩) (⟨364574211635986, 0, 416664⟩) q103 rfl
     have q257 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q255 q256 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q258 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q254 q202 q257
     have q259 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q237 q241) q258 (@RankCircuits.Cash.Proof.left0 ℝ _ q185 q240 _ _ _
       (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q185 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q185 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q240))
     have q260 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨6317589667405172060487, 0, 10416624999999⟩) (⟨0, 6317589667405172060487, 10416624999999⟩) rfl
     have q261 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨19, 0, 4⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q262 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q260 q261
     have q263 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 364574210052659, 416664⟩)
       (⟨364574211635986, 0, 416664⟩) (⟨19, 0, 4⟩) rfl
     have q264 := @RankCircuits.Cash.Proof.aj ℝ q4 q185 (RankCircuits.Cash.Proof.leaf ⟨19, 0, 4⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q265 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q263 q264
     let q266 := RankCircuits.Cash.Proof.node q185 (RankCircuits.Cash.Proof.leaf ⟨19, 0, 4⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q267 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨19, 0, 4⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q266
     have q268 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q262 q265 q267
     have q269 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨19, 0, 4⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q266) q240
     have q270 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q268 q269
     have q271 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q230 q259 q270
     have q273 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
     have q274 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
     have q275 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q273 q274 q86
     have q276 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q275 (@RankCircuits.Cash.Proof.azl ℝ q4 q108)
     have q279 := fun (q272 : RankCircuits.Cash.L.D q116 1) => have q277 := (RankCircuits.Cash.L.posScaleD _ _ _ 2 q100 q110 (@RankCircuits.Cash.L.negD ℝ _ q116 _ 1 q115 q272) :);
       (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q46 q64 q66 q276 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q4 q45) q70 q99 q277 (@Eq.refl Bool true) :)
     have q280 := RankCircuits.Cash.L.negD _ _ _ q115 (RankCircuits.Cash.L.refute _ _ q279)
     have q281 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q106)) RankCircuits.Cash.Proof.Kind.ge q280
     have q282 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨24, 0, 4⟩) rfl
     have q283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨24, 0, 4⟩) (⟨4, 0, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q106) rfl
     have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨24, 0, 4⟩) (⟨0, 24, 4⟩) q101 rfl
     have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨24, 0, 4⟩) (⟨0, 24, 4⟩) q103 rfl
     have q286 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q284 q285 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q287 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24, 4⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 24, 4⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 4⟩ q106)
     have q288 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q286 q283 q287
     have q289 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q281 q282 q288
     have q290 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
     have q291 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q106 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q292 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q106 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q293 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q232)
     have q294 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q292 q293
     have q295 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q46 q231 q42 q291 q294
     have q296 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q232 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q297 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q106) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q232) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q106) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q232) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q292 q296 q86
     have q298 := RankCircuits.Cash.L.negD _ _ 4 q297 (RankCircuits.Cash.L.packD _ _ q295)
     have q299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q106) rfl
     have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q232) rfl
     let q301 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q232
     have q302 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q299 q300 (@RankCircuits.Cash.Proof.aj ℝ q4 q108 q301)
     have q303 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q290 q302 q298
     have q304 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q108 q301) RankCircuits.Cash.Proof.Kind.eq q303
     have q305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 4⟩) (⟨0, 4, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q106) rfl
     have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 4⟩) (⟨2, 0, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q232) rfl
     have q307 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 4⟩ q106) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 4⟩ q232)
     have q308 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q305 q306 q307
     have q309 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q289 (RankCircuits.Cash.Proof.heqMul _ _ _ q304 q308) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q106 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q310 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q232 (⟨0, 2, 4⟩) (⟨2, 0, 4⟩) rfl
     have q311 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨19, 0, 4⟩) (⟨0, 24, 4⟩)
       (⟨0, 1, 0⟩) rfl
     have q312 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨19, 0, 4⟩) (⟨0, 24, 4⟩)
       (⟨0, 1, 0⟩) rfl
     have q313 := @RankCircuits.Cash.Proof.aj ℝ q4 q185 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q314 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q312 q313
     let q315 := RankCircuits.Cash.Proof.node q185 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q316 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q315
     have q317 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q311 q314 q316
     have q318 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q315)
     have q319 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q317 q310 q318
     have q320 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q271 q309 q319
     have q322 := fun (q1 : ¬100000 ≤ q2) => have q150 := (@RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) q2 100000 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
       have q151 := (RankCircuits.Cash.Proof.certify _ _ _ _ q149 q150 :); have q155 := (RankCircuits.Cash.L.posScaleD _ _ _ 5 q135 q154 (RankCircuits.Cash.L.packD _ _ q151) :);
       have q159 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q134 q158 q155 :); have q167 := (fun (q129 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 99999⟩ q6)) 6) => have q133 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q125 q132 q129 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q161 q130 q164
       (@RankCircuits.Cash.Proof.azr ℝ q4 q165) _ 1 _ _ q133 (RankCircuits.Cash.L.packD _ _ q69) q159 (@RankCircuits.Cash.L.topD ℝ q4 q165) (@Eq.refl Bool true) :) :); have q170 := (RankCircuits.Cash.L.negD _ _ _ q169
       (RankCircuits.Cash.L.refute _ _ q167) :); have q175 := (RankCircuits.Cash.L.posScaleD _ _ _ 2 q125 q174 q170 :); have q190 := (fun (q3 : RankCircuits.Cash.L.D q9 6) => have q188 := (RankCircuits.Cash.L.posScaleD _ _ _ 5 q24 q183
       (RankCircuits.Cash.L.negD _ _ _ q187 q3) :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q10 q35 q37 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
       (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) _ _ _ _
       (RankCircuits.Cash.L.refute _ _ q124) q128 q175 q188 rfl :) :); have q191 := (@RankCircuits.Cash.L.unpackD ℝ q4 q9 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q190) :);
       have q321 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q191 q320 q187 :); (RankCircuits.Cash.Proof.hfalse q321 :)
     exact Classical.byContradiction q322)

set_option maxHeartbeats 4000000 in
theorem geo :
    1000000 ≤ (d.d:ℝ) ∧
    0 < d.s ∧
    (d.d:ℝ)^100000 ≤ d.s⁻¹ ∧
    d.s⁻¹ ^ 1000 ≤ d.zmin ∧
    d.zmin ≤ d.M ∧
    d.M ^ 10000 ≤ d.eps⁻¹ ∧
    0 < d.eps :=
  ⟨d.d_large,d.s_pos,by (set_option backward.isDefEq.respectTransparency false in
                         let q2 : ℝ := Nat.cast d.d
                         let q3 := d.s⁻¹
                         let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                         let q6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 100000 RankCircuits.Cash.Proof.eps)
                         let q7 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q6) 1 RankCircuits.Cash.Proof.eps
                         let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                         let q9 := RankCircuits.Cash.Proof.pre (Real.log q3) 1 RankCircuits.Cash.Proof.eps
                         let q10 := RankCircuits.Cash.Proof.node q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                         have q11 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q6
                         let q13 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                         let q15 := Inv.Scale.H d.I
                         let q16 := RankCircuits.Cash.Proof.pre q15 10000 RankCircuits.Cash.Proof.eps
                         let q17 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16
                         have q18 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                         have q19 := RankCircuits.Cash.Proof.preB q15 _ _ _ 5000 5000 q18
                         have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                         let q22 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 5000 RankCircuits.Cash.Proof.eps)
                         have q23 := RankCircuits.Cash.Proof.preB q15 _ _ _ 2500 2500 q18
                         have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                         let q26 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 2500 RankCircuits.Cash.Proof.eps)
                         have q27 := RankCircuits.Cash.Proof.preB q15 _ _ _ 1250 1250 q18
                         have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                         let q30 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 1250 RankCircuits.Cash.Proof.eps)
                         have q31 := RankCircuits.Cash.Proof.preB q15 _ _ _ 625 625 q18
                         have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                         let q34 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 625 RankCircuits.Cash.Proof.eps)
                         have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 624 1 q18) rfl
                         let q37 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 624 RankCircuits.Cash.Proof.eps)
                         have q38 := RankCircuits.Cash.Proof.preB q15 _ _ _ 312 312 q18
                         have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                         let q41 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 312 RankCircuits.Cash.Proof.eps)
                         have q42 := RankCircuits.Cash.Proof.preB q15 _ _ _ 156 156 q18
                         have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                         let q45 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 156 RankCircuits.Cash.Proof.eps)
                         have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 78 78 q18) rfl
                         let q48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 78 RankCircuits.Cash.Proof.eps)
                         have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 39 39 q18) rfl
                         let q51 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 39 RankCircuits.Cash.Proof.eps)
                         have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 38 1 q18) rfl
                         let q54 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 38 RankCircuits.Cash.Proof.eps)
                         have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 19 19 q18) rfl
                         let q57 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 19 RankCircuits.Cash.Proof.eps)
                         have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 18 1 q18) rfl
                         let q60 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 18 RankCircuits.Cash.Proof.eps)
                         have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 9 9 q18) rfl
                         let q63 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 9 RankCircuits.Cash.Proof.eps)
                         have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 8 1 q18) rfl
                         let q66 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 8 RankCircuits.Cash.Proof.eps)
                         have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 4 4 q18) rfl
                         let q69 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 4 RankCircuits.Cash.Proof.eps)
                         have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 2 2 q18) rfl
                         let q72 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 2 RankCircuits.Cash.Proof.eps)
                         have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 1 1 q18) rfl
                         let q75 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 1 RankCircuits.Cash.Proof.eps)
                         have q76 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q75
                         let q78 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast d.n) 1 RankCircuits.Cash.Proof.eps
                         let q79 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q78
                         have q80 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q79
                         let q82 : ℝ := Nat.cast d.N
                         let q83 := RankCircuits.Cash.Proof.pre q82 10000 RankCircuits.Cash.Proof.eps
                         let q84 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q83
                         have q85 := RankCircuits.Cash.Proof.preB q82 _ _ _ 5000 5000 q18
                         have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
                         let q88 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q82 5000 RankCircuits.Cash.Proof.eps)
                         have q89 := RankCircuits.Cash.Proof.preB q82 _ _ _ 2500 2500 q18
                         have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 rfl
                         let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q82 2500 RankCircuits.Cash.Proof.eps)
                         have q93 := RankCircuits.Cash.Proof.preB q82 _ _ _ 1250 1250 q18
                         have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 rfl
                         let q96 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q82 1250 RankCircuits.Cash.Proof.eps)
                         have q97 := RankCircuits.Cash.Proof.preB q82 _ _ _ 625 625 q18
                         have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
                         let q100 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q82 625 RankCircuits.Cash.Proof.eps)
                         have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q82 _ _ _ 624 1 q18) rfl
                         let q103 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q82 624 RankCircuits.Cash.Proof.eps)
                         have q104 := RankCircuits.Cash.Proof.preB q82 _ _ _ 312 312 q18
                         have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
                         let q107 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q82 312 RankCircuits.Cash.Proof.eps)
                         have q108 := RankCircuits.Cash.Proof.preB q82 _ _ _ 156 156 q18
                         have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q108 rfl
                         let q111 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q82 156 RankCircuits.Cash.Proof.eps)
                         have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q82 _ _ _ 78 78 q18) rfl
                         let q114 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q82 78 RankCircuits.Cash.Proof.eps)
                         have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q82 _ _ _ 39 39 q18) rfl
                         let q117 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q82 39 RankCircuits.Cash.Proof.eps)
                         have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q82 _ _ _ 38 1 q18) rfl
                         let q120 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q82 38 RankCircuits.Cash.Proof.eps)
                         have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q82 _ _ _ 19 19 q18) rfl
                         let q123 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q82 19 RankCircuits.Cash.Proof.eps)
                         have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q82 _ _ _ 18 1 q18) rfl
                         let q126 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q82 18 RankCircuits.Cash.Proof.eps)
                         have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q82 _ _ _ 9 9 q18) rfl
                         let q129 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q82 9 RankCircuits.Cash.Proof.eps)
                         have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q82 _ _ _ 8 1 q18) rfl
                         let q132 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q82 8 RankCircuits.Cash.Proof.eps)
                         have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q82 _ _ _ 4 4 q18) rfl
                         let q135 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q82 4 RankCircuits.Cash.Proof.eps)
                         have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q82 _ _ _ 2 2 q18) rfl
                         let q138 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q82 2 RankCircuits.Cash.Proof.eps)
                         have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q82 _ _ _ 1 1 q18) rfl
                         let q141 := RankCircuits.Cash.Proof.pre q82 1 RankCircuits.Cash.Proof.eps
                         let q142 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q141
                         have q143 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q142
                         let q145 := RankCircuits.Cash.Proof.pre q2 10000 RankCircuits.Cash.Proof.eps
                         let q146 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q145
                         have q147 := RankCircuits.Cash.Proof.preB q2 _ _ _ 5000 5000 q18
                         have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q147 rfl
                         let q150 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 5000 RankCircuits.Cash.Proof.eps)
                         have q151 := RankCircuits.Cash.Proof.preB q2 _ _ _ 2500 2500 q18
                         have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q151 rfl
                         let q154 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2500 RankCircuits.Cash.Proof.eps)
                         have q155 := RankCircuits.Cash.Proof.preB q2 _ _ _ 1250 1250 q18
                         have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q155 rfl
                         let q158 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1250 RankCircuits.Cash.Proof.eps)
                         have q159 := RankCircuits.Cash.Proof.preB q2 _ _ _ 625 625 q18
                         have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q159 rfl
                         let q162 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 625 RankCircuits.Cash.Proof.eps)
                         have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 624 1 q18) rfl
                         let q165 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 624 RankCircuits.Cash.Proof.eps)
                         have q166 := RankCircuits.Cash.Proof.preB q2 _ _ _ 312 312 q18
                         have q167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q166 rfl
                         let q169 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 312 RankCircuits.Cash.Proof.eps)
                         have q170 := RankCircuits.Cash.Proof.preB q2 _ _ _ 156 156 q18
                         have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q170 rfl
                         let q173 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 156 RankCircuits.Cash.Proof.eps)
                         have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 78 78 q18) rfl
                         let q176 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 78 RankCircuits.Cash.Proof.eps)
                         have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 39 39 q18) rfl
                         let q179 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 39 RankCircuits.Cash.Proof.eps)
                         have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 38 1 q18) rfl
                         let q182 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 38 RankCircuits.Cash.Proof.eps)
                         have q183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 19 19 q18) rfl
                         let q185 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 19 RankCircuits.Cash.Proof.eps)
                         have q186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 18 1 q18) rfl
                         let q188 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 18 RankCircuits.Cash.Proof.eps)
                         have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 9 9 q18) rfl
                         let q191 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 9 RankCircuits.Cash.Proof.eps)
                         have q192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 8 1 q18) rfl
                         let q194 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 8 RankCircuits.Cash.Proof.eps)
                         have q195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 4 q18) rfl
                         let q197 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 4 RankCircuits.Cash.Proof.eps)
                         have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q18) rfl
                         let q200 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps)
                         have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q18) rfl
                         let q203 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                         let q204 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q203
                         have q205 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q204
                         have q206 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl
                         have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q18 rfl
                         have q208 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩)
                           (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                         have q209 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                         have q210 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl
                         have q211 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
                         have q212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q18 rfl
                         have q213 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩)
                           (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                         have q214 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.L.linkAtom ℝ _ _ _)
                           (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q18 rfl)
                           (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q209 q210 q211 q212 q213
                         have q215 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q214 q214 q206 q206 q207 q208
                         have q216 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                         have q217 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨64, 0, 0⟩) rfl
                         have q218 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨15625, 0, 0⟩) rfl
                         have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q18 rfl
                         have q220 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q215 q216 q217 q218 q219 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                         have q221 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                         have q222 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q221 (@RankCircuits.Cash.Proof.azl ℝ q5 q204)
                         have q223 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000, 0, 0⟩) rfl
                         have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) q18 rfl
                         have q225 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
                         have q226 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q223 q224 (RankCircuits.Cash.L.packD _ _ q225)
                         have q227 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999⟩) rfl
                         have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                         have q229 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 1000000) q228
                         have q230 := @RankCircuits.Cash.Proof.ajs ℝ q5 q204 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps)
                         have q231 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q229 q230
                         have q232 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q231 (d_large d)
                         have q233 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q203 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q234 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                         have q235 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q221 q233 q234
                         have q236 := RankCircuits.Cash.L.negD _ _ 5 q235 (RankCircuits.Cash.L.packD _ _ q232)
                         have q237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q18 rfl
                         have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q203) rfl
                         have q239 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q237 q238 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q240 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q227 q239 q236
                         have q241 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q242 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q203 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                         have q243 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q241 q242 q234
                         have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) q18 rfl
                         have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q203) rfl
                         have q246 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) q204
                         have q247 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q244 q245 q246
                         have q248 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q223 q247 (RankCircuits.Cash.L.negD _ _ _ q243 q240)
                         have q249 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                           (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q250 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨6, 0, 0⟩)
                           (⟨0, 6, 0⟩) rfl
                         let q251 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q204) 1 RankCircuits.Cash.Proof.eps
                         have q252 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q251 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q253 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q252 q250 q234
                         have q254 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q249 q253 q234
                         let q255 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q251
                         let q256 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q255 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                           (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                         have q257 := RankCircuits.Cash.L.negD _ _ _ q254 (@RankCircuits.Cash.L.topD ℝ q5 q256)
                         have q259 := fun (q202 : RankCircuits.Cash.L.D q204 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q205 q220 q222 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                           (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                           (@RankCircuits.Cash.Proof.azl ℝ _ _)) _ _ _ 7 q202 q226 q248 q257 rfl
                         have q261 := fun (q199 : RankCircuits.Cash.L.D q200 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q201 _ _ _ (RankCircuits.Cash.L.refute _ _ q259) (RankCircuits.Cash.L.refute _ _ q259) q199 rfl
                         have q263 := fun (q196 : RankCircuits.Cash.L.D q197 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q198 _ _ _ (RankCircuits.Cash.L.refute _ _ q261) (RankCircuits.Cash.L.refute _ _ q261) q196 rfl
                         have q265 := fun (q193 : RankCircuits.Cash.L.D q194 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q195 _ _ _ (RankCircuits.Cash.L.refute _ _ q263) (RankCircuits.Cash.L.refute _ _ q263) q193 rfl
                         have q267 := fun (q190 : RankCircuits.Cash.L.D q191 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q192 _ _ _ (RankCircuits.Cash.L.refute _ _ q265) (RankCircuits.Cash.L.refute _ _ q259) q190 rfl
                         have q269 := fun (q187 : RankCircuits.Cash.L.D q188 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q189 _ _ _ (RankCircuits.Cash.L.refute _ _ q267) (RankCircuits.Cash.L.refute _ _ q267) q187 rfl
                         have q271 := fun (q184 : RankCircuits.Cash.L.D q185 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q186 _ _ _ (RankCircuits.Cash.L.refute _ _ q269) (RankCircuits.Cash.L.refute _ _ q259) q184 rfl
                         have q273 := fun (q181 : RankCircuits.Cash.L.D q182 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q183 _ _ _ (RankCircuits.Cash.L.refute _ _ q271) (RankCircuits.Cash.L.refute _ _ q271) q181 rfl
                         have q275 := fun (q178 : RankCircuits.Cash.L.D q179 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q180 _ _ _ (RankCircuits.Cash.L.refute _ _ q273) (RankCircuits.Cash.L.refute _ _ q259) q178 rfl
                         have q277 := fun (q175 : RankCircuits.Cash.L.D q176 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q177 _ _ _ (RankCircuits.Cash.L.refute _ _ q275) (RankCircuits.Cash.L.refute _ _ q275) q175 rfl
                         have q279 := fun (q172 : RankCircuits.Cash.L.D q173 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q174 _ _ _ (RankCircuits.Cash.L.refute _ _ q277) (RankCircuits.Cash.L.refute _ _ q277) q172 rfl
                         have q281 := fun (q168 : RankCircuits.Cash.L.D q169 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q171 _ _ _ (RankCircuits.Cash.L.refute _ _ q279) (RankCircuits.Cash.L.refute _ _ q279) q168 rfl
                         have q283 := fun (q164 : RankCircuits.Cash.L.D q165 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q167 _ _ _ (RankCircuits.Cash.L.refute _ _ q281) (RankCircuits.Cash.L.refute _ _ q281) q164 rfl
                         have q285 := fun (q161 : RankCircuits.Cash.L.D q162 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q163 _ _ _ (RankCircuits.Cash.L.refute _ _ q283) (RankCircuits.Cash.L.refute _ _ q259) q161 rfl
                         have q287 := fun (q157 : RankCircuits.Cash.L.D q158 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q160 _ _ _ (RankCircuits.Cash.L.refute _ _ q285) (RankCircuits.Cash.L.refute _ _ q285) q157 rfl
                         have q289 := fun (q153 : RankCircuits.Cash.L.D q154 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q156 _ _ _ (RankCircuits.Cash.L.refute _ _ q287) (RankCircuits.Cash.L.refute _ _ q287) q153 rfl
                         have q291 := fun (q149 : RankCircuits.Cash.L.D q150 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q152 _ _ _ (RankCircuits.Cash.L.refute _ _ q289) (RankCircuits.Cash.L.refute _ _ q289) q149 rfl
                         have q293 := fun (q144 : RankCircuits.Cash.L.D q146 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q148 _ _ _ (RankCircuits.Cash.L.refute _ _ q291) (RankCircuits.Cash.L.refute _ _ q291) q144 rfl
                         have q294 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2)
                         have q295 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q294 q201
                         have q296 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q295 q198
                         have q297 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q296 q195
                         have q298 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q297 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q192
                         have q299 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q298 q189
                         have q300 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q299 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q186
                         have q301 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q300 q183
                         have q302 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q301 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q180
                         have q303 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q302 q177
                         have q304 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q303 q174
                         have q305 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q304 q171
                         have q306 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q305 q167
                         have q307 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q306 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q163
                         have q308 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q307 q160
                         have q309 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q308 q156
                         have q310 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q309 q152
                         have q311 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q310 q148
                         have q312 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q145 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q313 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q82) (RankCircuits.Cash.Proof.normNeg _ _ _ q311 q312) (@RankCircuits.Cash.Proof.ajs ℝ _ q142 _)
                         have q314 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q313 (d_N d)
                         have q315 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q145 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q316 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q141 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q317 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q315 q316 q234
                         have q318 := RankCircuits.Cash.L.negD _ _ 5 q317 (RankCircuits.Cash.L.packD _ _ q314)
                         have q319 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q141 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q320 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q312 q319 q234
                         have q321 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q146
                         have q322 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q145) q142 q146 RankCircuits.Cash.Proof.z q142 q315 (@RankCircuits.Cash.Proof.azl ℝ q5 q142)
                         let q323 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q146) 1 RankCircuits.Cash.Proof.eps
                         have q324 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q323 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         let q325 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q142) 1 RankCircuits.Cash.Proof.eps
                         let q326 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q325
                         have q327 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q324 (@RankCircuits.Cash.Proof.azr ℝ q5 q326)
                         let q328 := RankCircuits.Cash.Proof.node q326 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q323)
                         have q330 := fun (q140 : RankCircuits.Cash.L.D q142 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q143 q321 q322 q327 _ _ 5 _ q140 (RankCircuits.Cash.L.refute _ _ q293)
                           (RankCircuits.Cash.L.negD _ _ 6 q320 q318) (@RankCircuits.Cash.L.topD ℝ q5 q328) (@Eq.refl Bool true)
                         have q332 := fun (q137 : RankCircuits.Cash.L.D q138 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q139 _ _ _ (RankCircuits.Cash.L.refute _ _ q330) (RankCircuits.Cash.L.refute _ _ q330) q137 rfl
                         have q334 := fun (q134 : RankCircuits.Cash.L.D q135 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q136 _ _ _ (RankCircuits.Cash.L.refute _ _ q332) (RankCircuits.Cash.L.refute _ _ q332) q134 rfl
                         have q336 := fun (q131 : RankCircuits.Cash.L.D q132 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q133 _ _ _ (RankCircuits.Cash.L.refute _ _ q334) (RankCircuits.Cash.L.refute _ _ q334) q131 rfl
                         have q338 := fun (q128 : RankCircuits.Cash.L.D q129 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q130 _ _ _ (RankCircuits.Cash.L.refute _ _ q336) (RankCircuits.Cash.L.refute _ _ q330) q128 rfl
                         have q340 := fun (q125 : RankCircuits.Cash.L.D q126 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q127 _ _ _ (RankCircuits.Cash.L.refute _ _ q338) (RankCircuits.Cash.L.refute _ _ q338) q125 rfl
                         have q342 := fun (q122 : RankCircuits.Cash.L.D q123 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q124 _ _ _ (RankCircuits.Cash.L.refute _ _ q340) (RankCircuits.Cash.L.refute _ _ q330) q122 rfl
                         have q344 := fun (q119 : RankCircuits.Cash.L.D q120 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q121 _ _ _ (RankCircuits.Cash.L.refute _ _ q342) (RankCircuits.Cash.L.refute _ _ q342) q119 rfl
                         have q346 := fun (q116 : RankCircuits.Cash.L.D q117 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q118 _ _ _ (RankCircuits.Cash.L.refute _ _ q344) (RankCircuits.Cash.L.refute _ _ q330) q116 rfl
                         have q348 := fun (q113 : RankCircuits.Cash.L.D q114 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q115 _ _ _ (RankCircuits.Cash.L.refute _ _ q346) (RankCircuits.Cash.L.refute _ _ q346) q113 rfl
                         have q350 := fun (q110 : RankCircuits.Cash.L.D q111 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q112 _ _ _ (RankCircuits.Cash.L.refute _ _ q348) (RankCircuits.Cash.L.refute _ _ q348) q110 rfl
                         have q352 := fun (q106 : RankCircuits.Cash.L.D q107 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q109 _ _ _ (RankCircuits.Cash.L.refute _ _ q350) (RankCircuits.Cash.L.refute _ _ q350) q106 rfl
                         have q354 := fun (q102 : RankCircuits.Cash.L.D q103 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q105 _ _ _ (RankCircuits.Cash.L.refute _ _ q352) (RankCircuits.Cash.L.refute _ _ q352) q102 rfl
                         have q356 := fun (q99 : RankCircuits.Cash.L.D q100 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q101 _ _ _ (RankCircuits.Cash.L.refute _ _ q354) (RankCircuits.Cash.L.refute _ _ q330) q99 rfl
                         have q358 := fun (q95 : RankCircuits.Cash.L.D q96 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q98 _ _ _ (RankCircuits.Cash.L.refute _ _ q356) (RankCircuits.Cash.L.refute _ _ q356) q95 rfl
                         have q360 := fun (q91 : RankCircuits.Cash.L.D q92 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q94 _ _ _ (RankCircuits.Cash.L.refute _ _ q358) (RankCircuits.Cash.L.refute _ _ q358) q91 rfl
                         have q362 := fun (q87 : RankCircuits.Cash.L.D q88 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q90 _ _ _ (RankCircuits.Cash.L.refute _ _ q360) (RankCircuits.Cash.L.refute _ _ q360) q87 rfl
                         have q364 := fun (q81 : RankCircuits.Cash.L.D q84 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q86 _ _ _ (RankCircuits.Cash.L.refute _ _ q362) (RankCircuits.Cash.L.refute _ _ q362) q81 rfl
                         have q365 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast d.n)
                         have q366 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q82)
                         have q367 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q366 q139
                         have q368 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q367 q136
                         have q369 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q368 q133
                         have q370 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q369 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q82) q130
                         have q371 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q370 q127
                         have q372 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q371 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q82) q124
                         have q373 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q372 q121
                         have q374 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q373 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q82) q118
                         have q375 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q374 q115
                         have q376 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q375 q112
                         have q377 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q376 q109
                         have q378 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q377 q105
                         have q379 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q378 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q82) q101
                         have q380 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q379 q98
                         have q381 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q380 q94
                         have q382 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q381 q90
                         have q383 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q382 q86
                         have q384 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q385 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q365 (RankCircuits.Cash.Proof.normNeg _ _ _ q383 q384) (@RankCircuits.Cash.Proof.ajs ℝ _ q79 _)
                         have q386 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q385 (N_n d)
                         have q387 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q83 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q388 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q389 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q387 q388 q234
                         have q390 := RankCircuits.Cash.L.negD _ _ 5 q389 (RankCircuits.Cash.L.packD _ _ q386)
                         have q391 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q392 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q384 q391 q234
                         have q393 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q84
                         have q394 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q83) q79 q84 RankCircuits.Cash.Proof.z q79 q387 (@RankCircuits.Cash.Proof.azl ℝ q5 q79)
                         let q395 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q84) 1 RankCircuits.Cash.Proof.eps
                         have q396 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q395 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         let q397 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q79) 1 RankCircuits.Cash.Proof.eps
                         let q398 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q397
                         have q399 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q396 (@RankCircuits.Cash.Proof.azl ℝ q5 q398)
                         have q400 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q395 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q401 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q397 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q402 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q400 q401 q234
                         let q403 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q395
                         let q404 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q397
                         let q405 := RankCircuits.Cash.Proof.node q403 q404
                         have q406 := RankCircuits.Cash.L.negD _ _ _ q402 (@RankCircuits.Cash.L.topD ℝ q5 q405)
                         have q408 := fun (q77 : RankCircuits.Cash.L.D q79 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q80 q393 q394 q399 _ _ 5 7 q77 (RankCircuits.Cash.L.refute _ _ q364)
                           (RankCircuits.Cash.L.negD _ _ 6 q392 q390) q406 (@Eq.refl Bool true)
                         have q409 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q15 _ q75 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q15)
                           (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q79 _ q365 q388) (@RankCircuits.Cash.Proof.aj ℝ _ q75 _)) (n_H d)
                         have q410 := @RankCircuits.Cash.Proof.left1 ℝ _ q75 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q78) q79 RankCircuits.Cash.Proof.z q75 q391 (@RankCircuits.Cash.Proof.azr ℝ q5 q75)
                         let q411 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q75) 1 RankCircuits.Cash.Proof.eps
                         let q412 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q411
                         have q413 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q401 (@RankCircuits.Cash.Proof.azr ℝ q5 q412)
                         let q414 := RankCircuits.Cash.Proof.node q412 q404
                         have q416 := fun (q74 : RankCircuits.Cash.L.D q75 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q76 q80 q410 q413 _ _ 5 _ q74 (RankCircuits.Cash.L.refute _ _ q408) (RankCircuits.Cash.L.packD _ _ q409)
                           (@RankCircuits.Cash.L.topD ℝ q5 q414) (@Eq.refl Bool true)
                         have q418 := fun (q71 : RankCircuits.Cash.L.D q72 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q73 _ _ _ (RankCircuits.Cash.L.refute _ _ q416) (RankCircuits.Cash.L.refute _ _ q416) q71 rfl
                         have q420 := fun (q68 : RankCircuits.Cash.L.D q69 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q70 _ _ _ (RankCircuits.Cash.L.refute _ _ q418) (RankCircuits.Cash.L.refute _ _ q418) q68 rfl
                         have q422 := fun (q65 : RankCircuits.Cash.L.D q66 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q67 _ _ _ (RankCircuits.Cash.L.refute _ _ q420) (RankCircuits.Cash.L.refute _ _ q420) q65 rfl
                         have q424 := fun (q62 : RankCircuits.Cash.L.D q63 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q64 _ _ _ (RankCircuits.Cash.L.refute _ _ q422) (RankCircuits.Cash.L.refute _ _ q416) q62 rfl
                         have q426 := fun (q59 : RankCircuits.Cash.L.D q60 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q61 _ _ _ (RankCircuits.Cash.L.refute _ _ q424) (RankCircuits.Cash.L.refute _ _ q424) q59 rfl
                         have q428 := fun (q56 : RankCircuits.Cash.L.D q57 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q58 _ _ _ (RankCircuits.Cash.L.refute _ _ q426) (RankCircuits.Cash.L.refute _ _ q416) q56 rfl
                         have q430 := fun (q53 : RankCircuits.Cash.L.D q54 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q55 _ _ _ (RankCircuits.Cash.L.refute _ _ q428) (RankCircuits.Cash.L.refute _ _ q428) q53 rfl
                         have q432 := fun (q50 : RankCircuits.Cash.L.D q51 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q52 _ _ _ (RankCircuits.Cash.L.refute _ _ q430) (RankCircuits.Cash.L.refute _ _ q416) q50 rfl
                         have q434 := fun (q47 : RankCircuits.Cash.L.D q48 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q49 _ _ _ (RankCircuits.Cash.L.refute _ _ q432) (RankCircuits.Cash.L.refute _ _ q432) q47 rfl
                         have q436 := fun (q44 : RankCircuits.Cash.L.D q45 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q46 _ _ _ (RankCircuits.Cash.L.refute _ _ q434) (RankCircuits.Cash.L.refute _ _ q434) q44 rfl
                         have q438 := fun (q40 : RankCircuits.Cash.L.D q41 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q43 _ _ _ (RankCircuits.Cash.L.refute _ _ q436) (RankCircuits.Cash.L.refute _ _ q436) q40 rfl
                         have q440 := fun (q36 : RankCircuits.Cash.L.D q37 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q39 _ _ _ (RankCircuits.Cash.L.refute _ _ q438) (RankCircuits.Cash.L.refute _ _ q438) q36 rfl
                         have q442 := fun (q33 : RankCircuits.Cash.L.D q34 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q35 _ _ _ (RankCircuits.Cash.L.refute _ _ q440) (RankCircuits.Cash.L.refute _ _ q416) q33 rfl
                         have q444 := fun (q29 : RankCircuits.Cash.L.D q30 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _ (RankCircuits.Cash.L.refute _ _ q442) (RankCircuits.Cash.L.refute _ _ q442) q29 rfl
                         have q446 := fun (q25 : RankCircuits.Cash.L.D q26 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ (RankCircuits.Cash.L.refute _ _ q444) (RankCircuits.Cash.L.refute _ _ q444) q25 rfl
                         have q448 := fun (q21 : RankCircuits.Cash.L.D q22 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ _ _ (RankCircuits.Cash.L.refute _ _ q446) (RankCircuits.Cash.L.refute _ _ q446) q21 rfl
                         have q450 := fun (q14 : RankCircuits.Cash.L.D q17 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q448) (RankCircuits.Cash.L.refute _ _ q448) q14 rfl
                         have q451 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q15)
                         have q452 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q451 q73
                         have q453 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q452 q70
                         have q454 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q453 q67
                         have q455 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q454 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q15) q64
                         have q456 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q455 q61
                         have q457 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q456 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q15) q58
                         have q458 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q457 q55
                         have q459 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q458 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q15) q52
                         have q460 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q459 q49
                         have q461 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q460 q46
                         have q462 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q461 q43
                         have q463 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q462 q39
                         have q464 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q463 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q15) q35
                         have q465 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q464 q32
                         have q466 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q465 q28
                         have q467 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q466 q24
                         have q468 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q467 q20
                         have q469 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q470 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q468 q469) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                         have q471 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q470 (H_s d)
                         have q472 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q473 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q474 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q472 q473 q234
                         have q475 := RankCircuits.Cash.L.negD _ _ 5 q474 (RankCircuits.Cash.L.packD _ _ q471)
                         have q476 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q17
                         have q477 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q3)
                         have q478 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q477
                         have q479 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q480 := @RankCircuits.Cash.Proof.left1 ℝ _ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13) RankCircuits.Cash.Proof.z q17 q479
                           (@RankCircuits.Cash.Proof.azr ℝ q5 q17)
                         have q481 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         let q482 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q17) 1 RankCircuits.Cash.Proof.eps
                         let q483 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q482
                         have q484 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q481 (@RankCircuits.Cash.Proof.azl ℝ q5 q483)
                         have q485 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q486 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q482 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q487 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q485 q486 q234
                         let q488 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                         let q489 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q482
                         let q490 := RankCircuits.Cash.Proof.node q488 q489
                         have q491 := RankCircuits.Cash.L.negD _ _ _ q487 (@RankCircuits.Cash.L.topD ℝ q5 q490)
                         have q493 := fun (q12 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13) 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q476 q478 q480 q484 _ _ 6 7
                           (RankCircuits.Cash.L.refute _ _ q450) q12 q475 q491 (@Eq.refl Bool true)
                         have q494 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q18) rfl
                         have q495 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q18) rfl
                         have q496 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q295 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q495
                         have q497 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q496 q494
                         have q498 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 6 q18) rfl
                         have q499 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q497 q498
                         have q500 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 12 12 q18) rfl
                         have q501 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q499 q500
                         have q502 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 24 24 q18) rfl
                         have q503 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q501 q502
                         have q504 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 48 48 q18) rfl
                         have q505 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q503 q504
                         have q506 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 96 1 q18) rfl
                         have q507 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q505 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q506
                         have q508 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 97 97 q18) rfl
                         have q509 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q507 q508
                         have q510 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 194 1 q18) rfl
                         have q511 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q509 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q510
                         have q512 := RankCircuits.Cash.Proof.preB q2 _ _ _ 195 195 q18
                         have q513 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q512 rfl
                         have q514 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q511 q513
                         have q515 := RankCircuits.Cash.Proof.preB q2 _ _ _ 390 390 q18
                         have q516 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q515 rfl
                         have q517 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q514 q516
                         have q518 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 780 1 q18) rfl
                         have q519 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q517 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q518
                         have q520 := RankCircuits.Cash.Proof.preB q2 _ _ _ 781 781 q18
                         have q521 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q520 rfl
                         have q522 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q519 q521
                         have q523 := RankCircuits.Cash.Proof.preB q2 _ _ _ 1562 1562 q18
                         have q524 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q523 rfl
                         have q525 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q522 q524
                         have q526 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3124 1 q18) rfl
                         have q527 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q525 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q526
                         have q528 := RankCircuits.Cash.Proof.preB q2 _ _ _ 3125 3125 q18
                         have q529 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q528 rfl
                         have q530 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q527 q529
                         have q531 := RankCircuits.Cash.Proof.preB q2 _ _ _ 6250 6250 q18
                         have q532 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q531 rfl
                         have q533 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q530 q532
                         have q534 := RankCircuits.Cash.Proof.preB q2 _ _ _ 12500 12500 q18
                         have q535 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q534 rfl
                         have q536 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q533 q535
                         have q537 := RankCircuits.Cash.Proof.preB q2 _ _ _ 25000 25000 q18
                         have q538 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q537 rfl
                         have q539 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q536 q538
                         have q540 := RankCircuits.Cash.Proof.preB q2 _ _ _ 50000 50000 q18
                         have q541 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q540 rfl
                         have q542 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q539 q541
                         have q543 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q542 (@RankCircuits.Cash.Proof.normNeg ℝ _ q3 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q473) (@RankCircuits.Cash.Proof.aj ℝ _ q6 _)
                         have q548 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                         have q549 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                           (⟨1, 0, 0⟩) rfl
                         have q550 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                         have q551 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q549 q550
                         have q552 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q209 q551)
                         have q553 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q18 rfl
                         have q554 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                         have q555 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q554 rfl
                         have q556 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q553 q555 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q557 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q548 q556 q552
                         have q558 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                           (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q557
                         have q559 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4275046522457629864157513961, 0, 4464249⟩) rfl
                         have q560 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4275046522457629864157513961, 0, 4464249⟩) (⟨4275046522457629864157513961, 0, 4464249⟩) q18 rfl
                         have q561 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨4275046522457629864157513961, 0, 4464249⟩) (⟨0, 24670353334088419887600000, 17856⟩) q554 rfl
                         have q562 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q560 q561 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q563 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q558 q559 q562
                         have q564 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q176
                         have q565 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q173
                         let q566 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q176) 1 RankCircuits.Cash.Proof.eps
                         have q567 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q566 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q568 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q566 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q569 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q173) 1 RankCircuits.Cash.Proof.eps
                         let q570 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q569
                         have q571 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q568 (@RankCircuits.Cash.Proof.azr ℝ q5 q570)
                         have q572 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q564 q565 q174 q567 q571
                         have q573 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q572)
                         have q574 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6400000000, 0, 0⟩) (⟨6400000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q569) (@Eq.refl Bool true)
                         have q575 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨6400000000, 0, 0⟩) (⟨0, 12800000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q566) (@Eq.refl Bool true)
                         let q576 := RankCircuits.Cash.Proof.leaf ⟨6400000000, 0, 0⟩ q569
                         let q577 := RankCircuits.Cash.Proof.leaf ⟨0, 12800000000, 0⟩ q566
                         have q578 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q574 q575 (@RankCircuits.Cash.Proof.aj ℝ q5 q576 q577)
                         have q579 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q26
                         have q580 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q22
                         let q581 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q26) 1 RankCircuits.Cash.Proof.eps
                         have q582 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q581 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q583 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q581 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q584 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q22) 1 RankCircuits.Cash.Proof.eps
                         let q585 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q584
                         have q586 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q583 (@RankCircuits.Cash.Proof.azr ℝ q5 q585)
                         have q587 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q579 q580 q24 q582 q586
                         have q588 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q587)
                         have q589 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q584) (@Eq.refl Bool true)
                         have q590 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q581) (@Eq.refl Bool true)
                         let q591 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q584
                         let q592 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q581
                         have q593 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q589 q590 (@RankCircuits.Cash.Proof.aj ℝ q5 q591 q592)
                         have q594 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q573 q578) (RankCircuits.Cash.Proof.heqMul _ _ _ q588 q593) (@RankCircuits.Cash.Proof.right0 ℝ _ q591 q592 _ _ _
                           (@RankCircuits.Cash.Proof.left0 ℝ _ q576 q577 q591 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q576 q591) (@RankCircuits.Cash.Proof.aj ℝ _ _ q577)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q592))
                         have q595 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q563 q594 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q592 _ _ _
                           (@RankCircuits.Cash.Proof.right0 ℝ _ _ q577 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q577)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q592) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         have q596 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q41
                         have q597 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q37
                         let q598 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q41) 1 RankCircuits.Cash.Proof.eps
                         have q599 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q598 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q600 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q598 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q601 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q37) 1 RankCircuits.Cash.Proof.eps
                         let q602 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q601
                         have q603 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q600 (@RankCircuits.Cash.Proof.azr ℝ q5 q602)
                         have q604 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q596 q597 q39 q599 q603
                         have q605 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q604)
                         have q606 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q601) (@Eq.refl Bool true)
                         have q607 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q598) (@Eq.refl Bool true)
                         let q608 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q601
                         let q609 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q598
                         have q610 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q606 q607 (@RankCircuits.Cash.Proof.aj ℝ q5 q608 q609)
                         let q611 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4275046522457629864157513961, 0, 4464249⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q576 q591)
                         let q612 := RankCircuits.Cash.Proof.node q611 q608
                         have q613 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q611 q608) (@RankCircuits.Cash.Proof.aj ℝ q5 q612 q609)
                         let q614 := RankCircuits.Cash.Proof.node q612 q609
                         have q615 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q613 (@RankCircuits.Cash.Proof.aj ℝ q5 q614 q577)
                         have q616 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q614 q577) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24670353334088419887600000, 17856⟩ (RankCircuits.Cash.Proof.pre
                           (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q592)
                         have q617 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q615 q616
                         have q618 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q595 (RankCircuits.Cash.Proof.heqMul _ _ _ q605 q610) q617
                         have q619 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q100
                         have q620 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q96
                         let q621 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q100) 1 RankCircuits.Cash.Proof.eps
                         have q622 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q621 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q623 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q621 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q624 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q96) 1 RankCircuits.Cash.Proof.eps
                         let q625 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q624
                         have q626 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q623 (@RankCircuits.Cash.Proof.azr ℝ q5 q625)
                         have q627 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q619 q620 q98 q622 q626
                         have q628 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q627)
                         have q629 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨80000, 0, 0⟩) (⟨80000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q624) (@Eq.refl Bool true)
                         have q630 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨80000, 0, 0⟩) (⟨0, 160000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q621) (@Eq.refl Bool true)
                         let q631 := RankCircuits.Cash.Proof.leaf ⟨80000, 0, 0⟩ q624
                         let q632 := RankCircuits.Cash.Proof.leaf ⟨0, 160000, 0⟩ q621
                         have q633 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q629 q630 (@RankCircuits.Cash.Proof.aj ℝ q5 q631 q632)
                         let q635 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q57) 1 RankCircuits.Cash.Proof.eps
                         let q636 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q635
                         let q637 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q60) 1 RankCircuits.Cash.Proof.eps
                         let q638 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q636 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q411)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q637)
                         have q639 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q60
                         have q640 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q57
                         let q641 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q637
                         have q642 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q637 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q643 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q411 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q644 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q643 (@RankCircuits.Cash.Proof.azr ℝ q5 q636)
                         have q645 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q644 q642 (@RankCircuits.Cash.Proof.azr ℝ q5 q636)
                         have q646 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q639 q76 q640 q58 (@RankCircuits.Cash.Proof.ajs ℝ q5 q641 q412) q645
                         have q647 := @RankCircuits.Cash.L.weaken ℝ _ q57 1 3 rfl (RankCircuits.Cash.L.refute _ _ q428)
                         have q649 := fun (q634 : RankCircuits.Cash.L.D q638 3) => RankCircuits.Cash.L.orClash _ _ _ _ q646 q647 q634
                         have q650 := @RankCircuits.Cash.L.unpackD ℝ q5 q638 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q649)
                         have q651 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q637) (@Eq.refl Bool true)
                         have q652 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q635) (@Eq.refl Bool true)
                         have q653 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q411) rfl
                         let q654 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q635
                         let q655 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q411
                         have q656 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q652 q653 (@RankCircuits.Cash.Proof.aj ℝ q5 q654 q655)
                         let q657 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q637
                         have q658 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q654 q655) q657
                         have q659 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q656 q651 q658
                         have q660 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q628 q633) (RankCircuits.Cash.Proof.heqMul _ _ _ q650 q659) (@RankCircuits.Cash.Proof.both ℝ _ q631 q632 _ q657 _ _ _
                           (@RankCircuits.Cash.Proof.right0 ℝ _ q654 q655 q631 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q631 q654) (@RankCircuits.Cash.Proof.aj ℝ _ _ q655)) (@RankCircuits.Cash.Proof.aj ℝ _ q632 q657)
                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         let q661 := RankCircuits.Cash.Proof.node q631 q654
                         let q662 := RankCircuits.Cash.Proof.node q612 q661
                         have q663 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q612 q661) (@RankCircuits.Cash.Proof.aj ℝ q5 q662 q609)
                         let q664 := RankCircuits.Cash.Proof.node q662 q609
                         let q665 := RankCircuits.Cash.Proof.node q655 q577
                         have q666 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q663 (@RankCircuits.Cash.Proof.ajs ℝ q5 q577 q655) (@RankCircuits.Cash.Proof.aj ℝ q5 q664 q665)
                         have q667 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 24670353334088419887600000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q657
                         let q668 := RankCircuits.Cash.Proof.node q657 (RankCircuits.Cash.Proof.leaf ⟨0, 24670353334088419887600000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q669 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q667 (@RankCircuits.Cash.Proof.aj ℝ q5 q632 q668)
                         let q670 := RankCircuits.Cash.Proof.node q632 q668
                         have q671 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q669 (@RankCircuits.Cash.Proof.aj ℝ q5 q670 q592)
                         let q672 := RankCircuits.Cash.Proof.node q670 q592
                         have q673 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q664 q665) q672
                         have q674 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q666 q671 q673
                         have q675 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q618 q660 q674
                         have q676 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q138
                         have q677 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q325 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q678 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q325 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q679 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q138) 1 RankCircuits.Cash.Proof.eps
                         let q680 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q679
                         have q681 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q678 (@RankCircuits.Cash.Proof.azr ℝ q5 q680)
                         have q682 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q143 q676 q139 q677 q681
                         have q683 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q682)
                         have q684 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40960000, 0, 0⟩) (⟨40960000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q679) (@Eq.refl Bool true)
                         have q685 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨40960000, 0, 0⟩) (⟨0, 81920000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q325) (@Eq.refl Bool true)
                         let q686 := RankCircuits.Cash.Proof.leaf ⟨40960000, 0, 0⟩ q679
                         let q687 := RankCircuits.Cash.Proof.leaf ⟨0, 81920000, 0⟩ q325
                         have q688 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q684 q685 (@RankCircuits.Cash.Proof.aj ℝ q5 q686 q687)
                         let q689 := RankCircuits.Cash.Proof.node q662 q686
                         let q690 := RankCircuits.Cash.Proof.node q687 q609
                         have q691 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q662 q686) (@RankCircuits.Cash.Proof.ajs ℝ q5 q609 q687) (@RankCircuits.Cash.Proof.aj ℝ q5 q689 q690)
                         let q692 := RankCircuits.Cash.Proof.node q689 q690
                         have q693 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q691 (@RankCircuits.Cash.Proof.aj ℝ q5 q692 q665)
                         have q694 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q692 q665) q672
                         have q695 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q693 q694
                         have q696 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q675 (RankCircuits.Cash.Proof.heqMul _ _ _ q683 q688) q695
                         have q697 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
                         have q698 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q54
                         have q699 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q635 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q700 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q635 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q701 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q54) 1 RankCircuits.Cash.Proof.eps
                         let q702 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q701
                         have q703 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q700 (@RankCircuits.Cash.Proof.azl ℝ q5 q702)
                         have q704 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q640 q698 q55 q699 q703
                         have q705 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q701 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q706 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q700 q705 q234
                         have q707 := RankCircuits.Cash.L.negD _ _ 4 q706 (RankCircuits.Cash.L.packD _ _ q704)
                         have q708 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q635) rfl
                         have q709 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q701) rfl
                         let q710 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q701
                         have q711 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q708 q709 (@RankCircuits.Cash.Proof.aj ℝ q5 q636 q710)
                         have q712 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q711 q707
                         have q713 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q636 q710) RankCircuits.Cash.Proof.Kind.eq q712
                         have q714 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q635) rfl
                         have q715 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q701) rfl
                         let q716 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q635
                         let q717 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q701
                         have q718 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q714 q715 (@RankCircuits.Cash.Proof.aj ℝ q5 q716 q717)
                         let q720 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q191) 1 RankCircuits.Cash.Proof.eps
                         let q721 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q720
                         let q722 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q194) 1 RankCircuits.Cash.Proof.eps
                         let q723 := RankCircuits.Cash.Proof.node q721 (RankCircuits.Cash.Proof.node q255 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q722))
                         have q724 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q194
                         have q725 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q191
                         let q726 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q722
                         let q727 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q251
                         have q728 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q722 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q729 := @RankCircuits.Cash.Proof.both ℝ _ q255 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q722) q727 q726 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q252 q728 q234
                         have q730 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q729 (@RankCircuits.Cash.Proof.azr ℝ q5 q721)
                         have q731 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q724 q205 q725 q192 (@RankCircuits.Cash.Proof.ajs ℝ q5 q726 q727) q730
                         have q732 := @RankCircuits.Cash.L.weaken ℝ _ q191 1 3 rfl (RankCircuits.Cash.L.refute _ _ q267)
                         have q734 := fun (q719 : RankCircuits.Cash.L.D q723 3) => RankCircuits.Cash.L.orClash _ _ _ _ q731 q732 q719
                         have q735 := @RankCircuits.Cash.L.unpackD ℝ q5 q723 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q734)
                         have q736 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨102400000000, 0, 0⟩) (⟨102400000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q720) (@Eq.refl Bool true)
                         have q737 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨102400000000, 0, 0⟩) (⟨0, 102400000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q251) rfl
                         have q738 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨102400000000, 0, 0⟩) (⟨0, 102400000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q722) (@Eq.refl Bool true)
                         let q739 := RankCircuits.Cash.Proof.leaf ⟨0, 102400000000, 0⟩ q251
                         let q740 := RankCircuits.Cash.Proof.leaf ⟨0, 102400000000, 0⟩ q722
                         have q741 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q737 q738 (@RankCircuits.Cash.Proof.aj ℝ q5 q739 q740)
                         let q742 := RankCircuits.Cash.Proof.leaf ⟨102400000000, 0, 0⟩ q720
                         let q743 := RankCircuits.Cash.Proof.node q739 q740
                         have q744 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q736 q741 (@RankCircuits.Cash.Proof.aj ℝ q5 q742 q743)
                         let q745 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 6 RankCircuits.Cash.Proof.eps)
                         have q746 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q745
                         let q747 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 12 RankCircuits.Cash.Proof.eps)
                         have q748 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q747
                         let q749 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q745) 1 RankCircuits.Cash.Proof.eps
                         have q750 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q749 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q751 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q749 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q752 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q747) 1 RankCircuits.Cash.Proof.eps
                         let q753 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q752
                         have q754 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q751 (@RankCircuits.Cash.Proof.azr ℝ q5 q753)
                         have q755 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q746 q748 q498 q750 q754
                         have q756 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q755)
                         have q757 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 8192, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q752) (@Eq.refl Bool true)
                         have q758 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8192, 0⟩) (⟨16384, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q749) (@Eq.refl Bool true)
                         let q759 := RankCircuits.Cash.Proof.leaf ⟨0, 8192, 0⟩ q752
                         let q760 := RankCircuits.Cash.Proof.leaf ⟨16384, 0, 0⟩ q749
                         have q761 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q757 q758 (@RankCircuits.Cash.Proof.aj ℝ q5 q759 q760)
                         have q762 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q735 q744) (RankCircuits.Cash.Proof.heqMul _ _ _ q756 q761) (@RankCircuits.Cash.Proof.left0 ℝ _ q742 q743 _ _ _
                           (@RankCircuits.Cash.Proof.right0 ℝ _ q759 q760 q742 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q742 q759) (@RankCircuits.Cash.Proof.aj ℝ _ _ q760)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q743))
                         let q763 := RankCircuits.Cash.Proof.node q742 q759
                         let q764 := RankCircuits.Cash.Proof.node q717 q763
                         have q765 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q717 q763) (@RankCircuits.Cash.Proof.aj ℝ q5 q716 q764)
                         let q766 := RankCircuits.Cash.Proof.node q716 q764
                         have q767 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q765 (@RankCircuits.Cash.Proof.aj ℝ q5 q766 q760)
                         have q768 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q766 q760) q743
                         have q769 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q767 q768
                         have q770 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q713 q718) q762 q769
                         have q773 := fun (q771 : RankCircuits.Cash.L.D q328 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q143 q321 q322 q327 _ _ 5 _ (@RankCircuits.Cash.L.topD ℝ q5 q142) (RankCircuits.Cash.L.refute _ _ q293)
                           (RankCircuits.Cash.L.negD _ _ 6 q320 q318) q771 rfl
                         have q774 := @RankCircuits.Cash.L.unpackD ℝ q5 q328 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q773)
                         have q775 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 0⟩) rfl
                         have q776 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q325) rfl
                         have q777 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 0⟩) (⟨0, 100000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q323) (@Eq.refl Bool true)
                         let q778 := RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 0⟩ q323
                         have q779 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨100000000, 0, 0⟩ q325) q778
                         have q780 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q776 q777 q779
                         have q781 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q774 q775 q780
                         let q783 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q129) 1 RankCircuits.Cash.Proof.eps
                         let q784 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q132) 1 RankCircuits.Cash.Proof.eps
                         let q785 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q784
                         let q786 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q326 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q783)) q785
                         have q787 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q132
                         have q788 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q129
                         have q789 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q784 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q790 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q325 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         let q791 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q783
                         have q792 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q790 (@RankCircuits.Cash.Proof.azl ℝ q5 q791)
                         have q793 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q792 q789 (@RankCircuits.Cash.Proof.azr ℝ q5 q791)
                         have q794 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q787 q143 q788 q130 (@RankCircuits.Cash.Proof.ajs ℝ q5 q785 q326) q793
                         have q795 := @RankCircuits.Cash.L.weaken ℝ _ q129 1 3 rfl (RankCircuits.Cash.L.refute _ _ q338)
                         have q796 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q784 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q797 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q325 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q798 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q783 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q799 := @RankCircuits.Cash.Proof.both ℝ _ q326 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q783) (RankCircuits.Cash.Proof.leaf
                           ⟨0, 1, 0⟩ q325) q791 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q797 q798 q234
                         have q800 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q799 q796 q234
                         have q802 := fun (q782 : RankCircuits.Cash.L.D q786 3) => RankCircuits.Cash.L.orClash _ _ _ _ q794 q795 (RankCircuits.Cash.L.negD _ _ _ q800 q782)
                         have q803 := @RankCircuits.Cash.L.unpackD ℝ q5 q786 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q802)
                         have q804 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10240000, 0⟩) (⟨0, 10240000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q784) (@Eq.refl Bool true)
                         have q805 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10240000, 0⟩) (⟨0, 10240000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q325) rfl
                         have q806 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 10240000, 0⟩) (⟨10240000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q783) rfl
                         let q807 := RankCircuits.Cash.Proof.leaf ⟨0, 10240000, 0⟩ q325
                         let q808 := RankCircuits.Cash.Proof.leaf ⟨10240000, 0, 0⟩ q783
                         have q809 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q805 q806 (@RankCircuits.Cash.Proof.aj ℝ q5 q807 q808)
                         let q810 := RankCircuits.Cash.Proof.leaf ⟨0, 10240000, 0⟩ q784
                         have q811 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q807 q808) q810
                         have q812 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q809 q804 q811
                         have q813 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q325 (⟨100000000, 0, 0⟩) (⟨0, 10240000, 0⟩) (⟨89760000, 0, 0⟩) rfl
                         let q814 := RankCircuits.Cash.Proof.leaf ⟨89760000, 0, 0⟩ q325
                         have q815 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q813 (@RankCircuits.Cash.Proof.aj ℝ q5 q814 q808)
                         let q816 := RankCircuits.Cash.Proof.node q814 q808
                         have q817 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q815 (@RankCircuits.Cash.Proof.aj ℝ q5 q816 q778)
                         have q818 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q816 q778) q810
                         have q819 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q817 q818
                         have q820 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q781 (RankCircuits.Cash.Proof.heqMul _ _ _ q803 q812) q819
                         have q821 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q88
                         let q822 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q88) 1 RankCircuits.Cash.Proof.eps
                         have q823 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q822 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q824 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q822 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q825 := @RankCircuits.Cash.Proof.left1 ℝ _ q403 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q822) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q822) RankCircuits.Cash.Proof.z q403 q824
                           (@RankCircuits.Cash.Proof.azr ℝ q5 q403)
                         have q826 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q821 q393 q86 q823 q825
                         have q827 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q826)
                         have q828 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q395) rfl
                         have q829 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 20000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q822) (@Eq.refl Bool true)
                         let q830 := RankCircuits.Cash.Proof.leaf ⟨10000, 0, 0⟩ q395
                         let q831 := RankCircuits.Cash.Proof.leaf ⟨0, 20000, 0⟩ q822
                         have q832 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q828 q829 (@RankCircuits.Cash.Proof.aj ℝ q5 q830 q831)
                         let q833 := RankCircuits.Cash.Proof.node q816 q830
                         have q834 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q816 q830) (@RankCircuits.Cash.Proof.aj ℝ q5 q833 q778)
                         let q835 := RankCircuits.Cash.Proof.node q833 q778
                         have q836 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q834 (@RankCircuits.Cash.Proof.aj ℝ q5 q835 q810)
                         have q837 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q835 q810) q831
                         have q838 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q836 q837
                         have q839 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q820 (RankCircuits.Cash.Proof.heqMul _ _ _ q827 q832) q838
                         let q841 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3125 RankCircuits.Cash.Proof.eps)
                         let q842 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q841) 1 RankCircuits.Cash.Proof.eps
                         let q843 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q842
                         let q844 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3124 RankCircuits.Cash.Proof.eps)
                         let q845 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q844) 1 RankCircuits.Cash.Proof.eps
                         let q846 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q843 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q845)) q255
                         have q847 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q844
                         have q848 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q841
                         let q849 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q845
                         have q850 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q845 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q851 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q850 (@RankCircuits.Cash.Proof.azr ℝ q5 q843)
                         have q852 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q851 q252 (@RankCircuits.Cash.Proof.azr ℝ q5 q843)
                         have q853 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q847 q205 q848 q526 (@RankCircuits.Cash.Proof.aj ℝ q5 q849 q727) q852
                         let q857 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1562 RankCircuits.Cash.Proof.eps)
                         let q859 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 781 RankCircuits.Cash.Proof.eps)
                         let q861 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 780 RankCircuits.Cash.Proof.eps)
                         let q863 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 390 RankCircuits.Cash.Proof.eps)
                         let q865 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 195 RankCircuits.Cash.Proof.eps)
                         let q867 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 194 RankCircuits.Cash.Proof.eps)
                         let q869 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 97 RankCircuits.Cash.Proof.eps)
                         let q871 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 96 RankCircuits.Cash.Proof.eps)
                         let q873 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 48 RankCircuits.Cash.Proof.eps)
                         let q875 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 24 RankCircuits.Cash.Proof.eps)
                         let q879 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps)
                         have q881 := fun (q878 : RankCircuits.Cash.L.D q879 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q495 _ _ _ (RankCircuits.Cash.L.refute _ _ q261) (RankCircuits.Cash.L.refute _ _ q259) q878 rfl
                         have q883 := fun (q877 : RankCircuits.Cash.L.D q745 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q494 _ _ _ (RankCircuits.Cash.L.refute _ _ q881) (RankCircuits.Cash.L.refute _ _ q881) q877 rfl
                         have q885 := fun (q876 : RankCircuits.Cash.L.D q747 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q498 _ _ _ (RankCircuits.Cash.L.refute _ _ q883) (RankCircuits.Cash.L.refute _ _ q883) q876 rfl
                         have q887 := fun (q874 : RankCircuits.Cash.L.D q875 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q500 _ _ _ (RankCircuits.Cash.L.refute _ _ q885) (RankCircuits.Cash.L.refute _ _ q885) q874 rfl
                         have q889 := fun (q872 : RankCircuits.Cash.L.D q873 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q502 _ _ _ (RankCircuits.Cash.L.refute _ _ q887) (RankCircuits.Cash.L.refute _ _ q887) q872 rfl
                         have q891 := fun (q870 : RankCircuits.Cash.L.D q871 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q504 _ _ _ (RankCircuits.Cash.L.refute _ _ q889) (RankCircuits.Cash.L.refute _ _ q889) q870 rfl
                         have q893 := fun (q868 : RankCircuits.Cash.L.D q869 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q506 _ _ _ (RankCircuits.Cash.L.refute _ _ q891) (RankCircuits.Cash.L.refute _ _ q259) q868 rfl
                         have q895 := fun (q866 : RankCircuits.Cash.L.D q867 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q508 _ _ _ (RankCircuits.Cash.L.refute _ _ q893) (RankCircuits.Cash.L.refute _ _ q893) q866 rfl
                         have q897 := fun (q864 : RankCircuits.Cash.L.D q865 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q510 _ _ _ (RankCircuits.Cash.L.refute _ _ q895) (RankCircuits.Cash.L.refute _ _ q259) q864 rfl
                         have q899 := fun (q862 : RankCircuits.Cash.L.D q863 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q513 _ _ _ (RankCircuits.Cash.L.refute _ _ q897) (RankCircuits.Cash.L.refute _ _ q897) q862 rfl
                         have q901 := fun (q860 : RankCircuits.Cash.L.D q861 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q516 _ _ _ (RankCircuits.Cash.L.refute _ _ q899) (RankCircuits.Cash.L.refute _ _ q899) q860 rfl
                         have q903 := fun (q858 : RankCircuits.Cash.L.D q859 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q518 _ _ _ (RankCircuits.Cash.L.refute _ _ q901) (RankCircuits.Cash.L.refute _ _ q259) q858 rfl
                         have q905 := fun (q856 : RankCircuits.Cash.L.D q857 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q521 _ _ _ (RankCircuits.Cash.L.refute _ _ q903) (RankCircuits.Cash.L.refute _ _ q903) q856 rfl
                         have q907 := fun (q855 : RankCircuits.Cash.L.D q844 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q524 _ _ _ (RankCircuits.Cash.L.refute _ _ q905) (RankCircuits.Cash.L.refute _ _ q905) q855 rfl
                         have q909 := fun (q854 : RankCircuits.Cash.L.D q841 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q526 _ _ _ (RankCircuits.Cash.L.refute _ _ q907) (RankCircuits.Cash.L.refute _ _ q259) q854 rfl
                         have q910 := @RankCircuits.Cash.L.weaken ℝ _ q841 1 3 rfl (RankCircuits.Cash.L.refute _ _ q909)
                         have q912 := fun (q840 : RankCircuits.Cash.L.D q846 3) => RankCircuits.Cash.L.orClash _ _ _ _ q853 q910 q840
                         have q913 := @RankCircuits.Cash.L.unpackD ℝ q5 q846 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q912)
                         have q914 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q251) rfl
                         have q915 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q842) (@Eq.refl Bool true)
                         have q916 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q845) rfl
                         let q917 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q842
                         let q918 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q845
                         have q919 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q915 q916 (@RankCircuits.Cash.Proof.aj ℝ q5 q917 q918)
                         let q920 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q251
                         have q921 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q917 q918) q920
                         have q922 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q919 q914 q921
                         let q923 := RankCircuits.Cash.Proof.node q833 q917
                         have q924 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q833 q917) (@RankCircuits.Cash.Proof.aj ℝ q5 q923 q778)
                         let q925 := RankCircuits.Cash.Proof.node q923 q778
                         have q926 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q924 (@RankCircuits.Cash.Proof.aj ℝ q5 q925 q810)
                         let q927 := RankCircuits.Cash.Proof.node q925 q810
                         let q928 := RankCircuits.Cash.Proof.node q831 q918
                         have q929 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q926 (@RankCircuits.Cash.Proof.aj ℝ q5 q831 q918) (@RankCircuits.Cash.Proof.aj ℝ q5 q927 q928)
                         have q930 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q927 q928) q920
                         have q931 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q929 q930
                         have q932 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q839 (RankCircuits.Cash.Proof.heqMul _ _ _ q913 q922) q931
                         have q933 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q150
                         let q934 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q150) 1 RankCircuits.Cash.Proof.eps
                         have q935 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q934 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q936 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q934 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q937 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q323)
                         have q938 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q936 q937
                         have q939 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q933 q321 q148 q935 q938
                         have q940 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q939)
                         have q941 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q323) rfl
                         have q942 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨100000000, 0, 0⟩) (⟨0, 200000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q934) (@Eq.refl Bool true)
                         let q943 := RankCircuits.Cash.Proof.leaf ⟨0, 200000000, 0⟩ q934
                         have q944 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨100000000, 0, 0⟩ q323) q943
                         have q945 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q941 q942 q944
                         have q946 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q72
                         have q947 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q411 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q948 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q411 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q949 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q72) 1 RankCircuits.Cash.Proof.eps
                         let q950 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q949
                         have q951 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q948 (@RankCircuits.Cash.Proof.azr ℝ q5 q950)
                         have q952 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q76 q946 q73 q947 q951
                         have q953 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q952)
                         have q954 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q949) (@Eq.refl Bool true)
                         have q955 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4096, 0, 0⟩) (⟨0, 8192, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q411) rfl
                         let q956 := RankCircuits.Cash.Proof.leaf ⟨4096, 0, 0⟩ q949
                         let q957 := RankCircuits.Cash.Proof.leaf ⟨0, 8192, 0⟩ q411
                         have q958 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q954 q955 (@RankCircuits.Cash.Proof.aj ℝ q5 q956 q957)
                         have q959 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q940 q945) (RankCircuits.Cash.Proof.heqMul _ _ _ q953 q958) (@RankCircuits.Cash.Proof.both ℝ _ _ q943 q956 q957 _ _ _
                           (@RankCircuits.Cash.Proof.aj ℝ _ _ q956) (@RankCircuits.Cash.Proof.ajs ℝ _ q943 q957) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         have q960 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q323 (⟨0, 100000000, 0⟩) (⟨100000000, 0, 0⟩) rfl
                         have q961 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨100000000, 0, 0⟩ q323) q956 q778 RankCircuits.Cash.Proof.z q956 q960 (@RankCircuits.Cash.Proof.azl ℝ q5 q956)
                         have q962 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q961 (@RankCircuits.Cash.Proof.aj ℝ q5 q923 q956)
                         let q963 := RankCircuits.Cash.Proof.node q923 q956
                         have q964 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q962 (@RankCircuits.Cash.Proof.aj ℝ q5 q963 q810)
                         let q965 := RankCircuits.Cash.Proof.node q957 q831
                         let q966 := RankCircuits.Cash.Proof.node q918 q943
                         have q967 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q831 q957) (@RankCircuits.Cash.Proof.aj ℝ q5 q918 q943) (@RankCircuits.Cash.Proof.aj ℝ q5 q965 q966)
                         let q968 := RankCircuits.Cash.Proof.node q963 q810
                         let q969 := RankCircuits.Cash.Proof.node q965 q966
                         have q970 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q964 q967 (@RankCircuits.Cash.Proof.aj ℝ q5 q968 q969)
                         have q971 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q968 q969) q920
                         have q972 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q970 q971
                         have q973 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q932 q959 q972
                         let q974 := RankCircuits.Cash.Proof.node q764 q963
                         have q975 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q764 q963) (@RankCircuits.Cash.Proof.aj ℝ q5 q974 q810)
                         let q976 := RankCircuits.Cash.Proof.node q974 q810
                         have q977 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q975 (@RankCircuits.Cash.Proof.aj ℝ q5 q716 q976)
                         let q978 := RankCircuits.Cash.Proof.node q943 q760
                         have q979 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q760 q943) (@RankCircuits.Cash.Proof.aj ℝ q5 q918 q978)
                         let q980 := RankCircuits.Cash.Proof.node q918 q978
                         have q981 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q979 (@RankCircuits.Cash.Proof.aj ℝ q5 q965 q980)
                         let q982 := RankCircuits.Cash.Proof.node q716 q976
                         let q983 := RankCircuits.Cash.Proof.node q965 q980
                         have q984 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q977 q981 (@RankCircuits.Cash.Proof.aj ℝ q5 q982 q983)
                         have q985 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q251 (⟨0, 102400000000, 0⟩) (⟨32, 0, 0⟩) (⟨0, 102399999968, 0⟩) rfl
                         let q986 := RankCircuits.Cash.Proof.leaf ⟨0, 102399999968, 0⟩ q251
                         have q987 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q985 (@RankCircuits.Cash.Proof.aj ℝ q5 q986 q740)
                         have q988 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q982 q983) (RankCircuits.Cash.Proof.node q986 q740)
                         have q989 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q984 q987 q988
                         have q990 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q770 q973 q989
                         have q991 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q45
                         let q992 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q45) 1 RankCircuits.Cash.Proof.eps
                         have q993 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q992 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q994 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q992 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q995 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q598)
                         have q996 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q994 q995
                         have q997 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q991 q596 q43 q993 q996
                         have q998 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q997)
                         have q999 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q598) rfl
                         have q1000 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q992) (@Eq.refl Bool true)
                         let q1001 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q598
                         let q1002 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q992
                         have q1003 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q999 q1000 (@RankCircuits.Cash.Proof.aj ℝ q5 q1001 q1002)
                         let q1005 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q179) 1 RankCircuits.Cash.Proof.eps
                         let q1006 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1005
                         let q1007 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q182) 1 RankCircuits.Cash.Proof.eps
                         let q1008 := RankCircuits.Cash.Proof.node q1006 (RankCircuits.Cash.Proof.node q255 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1007))
                         have q1009 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q182
                         have q1010 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q179
                         let q1011 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1007
                         have q1012 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1007 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q1013 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q252 q1012 q234
                         have q1014 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1013 (@RankCircuits.Cash.Proof.azr ℝ q5 q1006)
                         have q1015 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1009 q205 q1010 q180 (@RankCircuits.Cash.Proof.ajs ℝ q5 q1011 q727) q1014
                         have q1016 := @RankCircuits.Cash.L.weaken ℝ _ q179 1 3 rfl (RankCircuits.Cash.L.refute _ _ q275)
                         have q1018 := fun (q1004 : RankCircuits.Cash.L.D q1008 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1015 q1016 q1004
                         have q1019 := @RankCircuits.Cash.L.unpackD ℝ q5 q1008 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1018)
                         have q1020 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨25600000000, 0, 0⟩) (⟨25600000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1005) (@Eq.refl Bool true)
                         have q1021 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨25600000000, 0, 0⟩) (⟨0, 25600000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q251) rfl
                         have q1022 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨25600000000, 0, 0⟩) (⟨0, 25600000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1007) rfl
                         have q1023 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1021 q1022 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         let q1024 := RankCircuits.Cash.Proof.leaf ⟨25600000000, 0, 0⟩ q1005
                         let q1025 := RankCircuits.Cash.Proof.leaf ⟨0, 25600000000, 0⟩ q1007
                         have q1026 := @RankCircuits.Cash.Proof.aj ℝ q5 q1024 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 25600000000, 0⟩ q251) q1025)
                         have q1027 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1020 q1023 q1026
                         have q1028 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q998 q1003) (RankCircuits.Cash.Proof.heqMul _ _ _ q1019 q1027) (@RankCircuits.Cash.Proof.both ℝ _ q1001 q1002 q1024 _ _ _ _
                           (@RankCircuits.Cash.Proof.aj ℝ _ q1001 q1024) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q1025 q1002 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1002 q1025) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         have q1029 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q135
                         let q1030 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q135) 1 RankCircuits.Cash.Proof.eps
                         have q1031 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1030 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1032 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1030 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1033 := @RankCircuits.Cash.Proof.left1 ℝ _ q785 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1030) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1030) RankCircuits.Cash.Proof.z q785 q1032
                           (@RankCircuits.Cash.Proof.azr ℝ q5 q785)
                         have q1034 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1029 q787 q133 q1031 q1033
                         have q1035 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1034)
                         have q1036 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10240000, 0, 0⟩) (⟨10240000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q784) rfl
                         have q1037 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨10240000, 0, 0⟩) (⟨0, 20480000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1030) (@Eq.refl Bool true)
                         let q1038 := RankCircuits.Cash.Proof.leaf ⟨10240000, 0, 0⟩ q784
                         let q1039 := RankCircuits.Cash.Proof.leaf ⟨0, 20480000, 0⟩ q1030
                         have q1040 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1036 q1037 (@RankCircuits.Cash.Proof.aj ℝ q5 q1038 q1039)
                         let q1042 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q865) 1 RankCircuits.Cash.Proof.eps
                         let q1043 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1042
                         let q1044 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q867) 1 RankCircuits.Cash.Proof.eps
                         let q1045 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1043 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1044)) q255
                         have q1046 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q867
                         have q1047 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q865
                         let q1048 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1044
                         have q1049 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1044 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q1050 := @RankCircuits.Cash.Proof.left1 ℝ _ q1043 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1044) q1048 RankCircuits.Cash.Proof.z q1043 q1049 (@RankCircuits.Cash.Proof.azr ℝ q5 q1043)
                         have q1051 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1050 q252 (@RankCircuits.Cash.Proof.azr ℝ q5 q1043)
                         have q1052 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1046 q205 q1047 q510 (@RankCircuits.Cash.Proof.aj ℝ q5 q1048 q727) q1051
                         have q1053 := @RankCircuits.Cash.L.weaken ℝ _ q865 1 3 rfl (RankCircuits.Cash.L.refute _ _ q897)
                         have q1055 := fun (q1041 : RankCircuits.Cash.L.D q1045 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1052 q1053 q1041
                         have q1056 := @RankCircuits.Cash.L.unpackD ℝ q5 q1045 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1055)
                         have q1057 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q251) rfl
                         have q1058 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1042) (@Eq.refl Bool true)
                         have q1059 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1044) (@Eq.refl Bool true)
                         let q1060 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q1042
                         let q1061 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q1044
                         have q1062 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1058 q1059 (@RankCircuits.Cash.Proof.aj ℝ q5 q1060 q1061)
                         let q1063 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q251
                         have q1064 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1060 q1061) q1063
                         have q1065 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1062 q1057 q1064
                         have q1066 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1035 q1040) (RankCircuits.Cash.Proof.heqMul _ _ _ q1056 q1065) (@RankCircuits.Cash.Proof.both ℝ _ q1038 q1039 _ q1063 _ _ _
                           (@RankCircuits.Cash.Proof.right0 ℝ _ q1060 q1061 q1038 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1038 q1060) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1061)) (@RankCircuits.Cash.Proof.ajs ℝ _ q1039 q1063)
                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         have q1067 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q869
                         let q1068 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q869) 1 RankCircuits.Cash.Proof.eps
                         have q1069 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1068 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1070 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1068 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1071 := @RankCircuits.Cash.Proof.left1 ℝ _ q1048 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1068) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1068) RankCircuits.Cash.Proof.z q1048 q1070
                           (@RankCircuits.Cash.Proof.azr ℝ q5 q1048)
                         have q1072 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1067 q1046 q508 q1069 q1071
                         have q1073 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1072)
                         have q1074 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1044) rfl
                         have q1075 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 512, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1068) (@Eq.refl Bool true)
                         let q1076 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q1068
                         have q1077 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q1044) q1076
                         have q1078 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1074 q1075 q1077
                         have q1079 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1044 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
                         let q1080 := RankCircuits.Cash.Proof.node q1038 q1060
                         have q1081 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1079 (@RankCircuits.Cash.Proof.azr ℝ q5 q1080)
                         have q1082 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1081 (@RankCircuits.Cash.Proof.aj ℝ q5 q1080 q1076)
                         have q1083 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1080 q1076) (RankCircuits.Cash.Proof.node q1063 q1039)
                         have q1084 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1082 q1083
                         have q1085 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1066 (RankCircuits.Cash.Proof.heqMul _ _ _ q1073 q1078) q1084
                         have q1086 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q169
                         have q1087 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q165
                         let q1088 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q169) 1 RankCircuits.Cash.Proof.eps
                         have q1089 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1088 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1090 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1088 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q1091 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q165) 1 RankCircuits.Cash.Proof.eps
                         let q1092 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1091
                         have q1093 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1090 (@RankCircuits.Cash.Proof.azr ℝ q5 q1092)
                         have q1094 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1086 q1087 q167 q1089 q1093
                         have q1095 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1094)
                         have q1096 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1600000000, 0, 0⟩) (⟨1600000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1091) (@Eq.refl Bool true)
                         have q1097 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1600000000, 0, 0⟩) (⟨0, 3200000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1088) (@Eq.refl Bool true)
                         let q1098 := RankCircuits.Cash.Proof.leaf ⟨1600000000, 0, 0⟩ q1091
                         let q1099 := RankCircuits.Cash.Proof.leaf ⟨0, 3200000000, 0⟩ q1088
                         have q1100 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1096 q1097 (@RankCircuits.Cash.Proof.aj ℝ q5 q1098 q1099)
                         have q1101 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1085 (RankCircuits.Cash.Proof.heqMul _ _ _ q1095 q1100) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1098 q1099 _ _ _
                           (@RankCircuits.Cash.Proof.left0 ℝ _ q1080 q1076 q1098 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1080 q1098) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1076)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1099)
                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         let q1102 := RankCircuits.Cash.Proof.node q1001 q1024
                         let q1103 := RankCircuits.Cash.Proof.node q1080 q1098
                         let q1104 := RankCircuits.Cash.Proof.node q1102 q1103
                         have q1105 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1102 q1103) (@RankCircuits.Cash.Proof.aj ℝ q5 q1104 q1076)
                         have q1106 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q251 (⟨0, 25600000000, 0⟩) (⟨512, 0, 0⟩) (⟨0, 25599999488, 0⟩) rfl
                         let q1107 := RankCircuits.Cash.Proof.leaf ⟨0, 25599999488, 0⟩ q251
                         have q1108 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1106 (@RankCircuits.Cash.Proof.aj ℝ q5 q1107 q1039)
                         let q1109 := RankCircuits.Cash.Proof.node q1099 q1025
                         have q1110 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1025 q1099) (@RankCircuits.Cash.Proof.aj ℝ q5 q1002 q1109)
                         let q1111 := RankCircuits.Cash.Proof.node q1107 q1039
                         let q1112 := RankCircuits.Cash.Proof.node q1002 q1109
                         have q1113 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1108 q1110 (@RankCircuits.Cash.Proof.aj ℝ q5 q1111 q1112)
                         have q1114 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1104 q1076) (RankCircuits.Cash.Proof.node q1111 q1112)
                         have q1115 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1105 q1113 q1114
                         have q1116 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1028 q1101 q1115
                         have q1117 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q784 (⟨0, 10240000, 0⟩) (⟨10240000, 0, 0⟩) rfl
                         have q1118 := @RankCircuits.Cash.Proof.right0 ℝ _ q1038 q1060 q810 RankCircuits.Cash.Proof.z q1060 q1117 (@RankCircuits.Cash.Proof.azl ℝ q5 q1060)
                         let q1119 := RankCircuits.Cash.Proof.node q1060 q1098
                         have q1120 := @RankCircuits.Cash.Proof.right0 ℝ _ q1080 q1098 q810 q1060 q1119 q1118 (@RankCircuits.Cash.Proof.aj ℝ q5 q1060 q1098)
                         have q1121 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1120 (@RankCircuits.Cash.Proof.aj ℝ q5 q1102 q1119)
                         let q1122 := RankCircuits.Cash.Proof.node q1102 q1119
                         have q1123 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1121 (@RankCircuits.Cash.Proof.aj ℝ q5 q974 q1122)
                         let q1124 := RankCircuits.Cash.Proof.node q974 q1122
                         have q1125 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1123 (@RankCircuits.Cash.Proof.aj ℝ q5 q716 q1124)
                         let q1126 := RankCircuits.Cash.Proof.node q943 q1076
                         have q1127 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q943 q1076) (@RankCircuits.Cash.Proof.aj ℝ q5 q1126 q760)
                         let q1128 := RankCircuits.Cash.Proof.node q1126 q760
                         have q1129 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1127 (@RankCircuits.Cash.Proof.aj ℝ q5 q918 q1128)
                         let q1130 := RankCircuits.Cash.Proof.node q918 q1128
                         have q1131 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1129 (@RankCircuits.Cash.Proof.aj ℝ q5 q965 q1130)
                         have q1132 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1125 q1131 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q1133 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q251 (⟨0, 102399999968, 0⟩) (⟨0, 25599999488, 0⟩) (⟨0, 127999999456, 0⟩) rfl
                         let q1134 := RankCircuits.Cash.Proof.leaf ⟨0, 127999999456, 0⟩ q251
                         let q1135 := RankCircuits.Cash.Proof.node q1039 q740
                         have q1136 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1133 (@RankCircuits.Cash.Proof.ajs ℝ q5 q740 q1039) (@RankCircuits.Cash.Proof.aj ℝ q5 q1134 q1135)
                         let q1137 := RankCircuits.Cash.Proof.node q1134 q1135
                         have q1138 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1136 (@RankCircuits.Cash.Proof.aj ℝ q5 q1137 q1112)
                         have q1139 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q716 q1124) (RankCircuits.Cash.Proof.node q965 q1130)) (RankCircuits.Cash.Proof.node q1137 q1112)
                         have q1140 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1132 q1138 q1139
                         have q1141 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q990 q1116 q1140
                         have q1142 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q635 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
                         have q1143 := @RankCircuits.Cash.Proof.left1 ℝ _ q631 q654 q716 RankCircuits.Cash.Proof.z q631 q1142 (@RankCircuits.Cash.Proof.azr ℝ q5 q631)
                         let q1144 := RankCircuits.Cash.Proof.node q612 q631
                         have q1145 := @RankCircuits.Cash.Proof.left1 ℝ _ q612 q661 q716 q631 q1144 q1143 (@RankCircuits.Cash.Proof.aj ℝ q5 q612 q631)
                         have q1146 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1145 (@RankCircuits.Cash.Proof.aj ℝ q5 q1144 q686)
                         have q1147 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q325 (⟨0, 81920000, 0⟩) (⟨89760000, 0, 0⟩) (⟨7840000, 0, 0⟩) rfl
                         let q1148 := RankCircuits.Cash.Proof.leaf ⟨7840000, 0, 0⟩ q325
                         have q1149 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1147 (@RankCircuits.Cash.Proof.aj ℝ q5 q1148 q808)
                         let q1150 := RankCircuits.Cash.Proof.node q1148 q808
                         have q1151 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1149 (@RankCircuits.Cash.Proof.aj ℝ q5 q1150 q830)
                         let q1152 := RankCircuits.Cash.Proof.node q1150 q830
                         have q1153 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1151 (@RankCircuits.Cash.Proof.aj ℝ q5 q1152 q917)
                         let q1154 := RankCircuits.Cash.Proof.node q1152 q917
                         have q1155 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1153 (@RankCircuits.Cash.Proof.aj ℝ q5 q1154 q956)
                         let q1156 := RankCircuits.Cash.Proof.node q1154 q956
                         have q1157 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1155 (@RankCircuits.Cash.Proof.aj ℝ q5 q764 q1156)
                         have q1158 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q598 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                         have q1159 := @RankCircuits.Cash.Proof.right0 ℝ _ q1001 q1024 q609 RankCircuits.Cash.Proof.z q1024 q1158 (@RankCircuits.Cash.Proof.azl ℝ q5 q1024)
                         have q1160 := @RankCircuits.Cash.Proof.right0 ℝ _ q1102 q1119 q609 q1024 (RankCircuits.Cash.Proof.node q1024 q1119) q1159 (@RankCircuits.Cash.Proof.aj ℝ q5 q1024 q1119)
                         have q1161 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q764 q1156) (RankCircuits.Cash.Proof.node q1024 q1119)
                         have q1162 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1157 q1160 q1161
                         have q1163 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1146 q1162 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q1164 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q411 (⟨0, 512, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 8704, 0⟩) rfl
                         let q1165 := RankCircuits.Cash.Proof.leaf ⟨0, 8704, 0⟩ q411
                         have q1166 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1164 (@RankCircuits.Cash.Proof.aj ℝ q5 q1165 q577)
                         let q1167 := RankCircuits.Cash.Proof.node q1165 q577
                         have q1168 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1166 (@RankCircuits.Cash.Proof.aj ℝ q5 q1167 q831)
                         have q1169 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1167 q831) q1130
                         have q1170 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1168 q1169
                         have q1171 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1163 q1170 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q1172 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 24670353334088419887600000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q740
                         let q1173 := RankCircuits.Cash.Proof.node q657 q1039
                         let q1174 := RankCircuits.Cash.Proof.node q740 (RankCircuits.Cash.Proof.leaf ⟨0, 24670353334088419887600000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q1175 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q657 q1039) q1172 (@RankCircuits.Cash.Proof.aj ℝ q5 q1173 q1174)
                         let q1176 := RankCircuits.Cash.Proof.node q1173 q1174
                         have q1177 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1175 (@RankCircuits.Cash.Proof.aj ℝ q5 q632 q1176)
                         let q1178 := RankCircuits.Cash.Proof.node q632 q1176
                         have q1179 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1177 (@RankCircuits.Cash.Proof.aj ℝ q5 q1134 q1178)
                         let q1180 := RankCircuits.Cash.Proof.node q1002 q592
                         have q1181 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q592 q1002) (@RankCircuits.Cash.Proof.aj ℝ q5 q1180 q1109)
                         have q1182 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1134 q1178) (RankCircuits.Cash.Proof.node q1180 q1109)
                         have q1183 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1179 q1181 q1182
                         have q1184 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1171 q1183 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q1185 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q696 q1141 q1184
                         have q1188 := fun (q1186 : RankCircuits.Cash.L.D q414 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q76 q80 q410 q413 _ _ 5 _ (@RankCircuits.Cash.L.topD ℝ q5 q75) (RankCircuits.Cash.L.refute _ _ q408)
                           (RankCircuits.Cash.L.packD _ _ q409) q1186 rfl
                         have q1189 := @RankCircuits.Cash.L.unpackD ℝ q5 q414 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q1188)
                         have q1190 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨10000, 0, 0⟩) rfl
                         have q1191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q411) rfl
                         have q1192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q397) rfl
                         have q1193 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1191 q1192 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q1194 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1189 q1190 q1193
                         let q1195 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 12500 RankCircuits.Cash.Proof.eps)
                         have q1196 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1195
                         let q1197 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 25000 RankCircuits.Cash.Proof.eps)
                         have q1198 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1197
                         let q1199 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1195) 1 RankCircuits.Cash.Proof.eps
                         have q1200 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1199 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1201 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1199 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q1202 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1197) 1 RankCircuits.Cash.Proof.eps
                         let q1203 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1202
                         have q1204 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1201 (@RankCircuits.Cash.Proof.azr ℝ q5 q1203)
                         have q1205 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1196 q1198 q535 q1200 q1204
                         have q1206 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1205)
                         have q1207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1202) (@Eq.refl Bool true)
                         have q1208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1199) (@Eq.refl Bool true)
                         let q1209 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q1202
                         let q1210 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q1199
                         have q1211 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1207 q1208 (@RankCircuits.Cash.Proof.aj ℝ q5 q1209 q1210)
                         have q1212 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q1194 (RankCircuits.Cash.Proof.heqMul _ _ _ q1206 q1211) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1209 q1210 _ _ _
                           (@RankCircuits.Cash.Proof.aj ℝ _ _ q1209) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q1210) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         have q1213 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 17856⟩) rfl
                         have q1214 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                         have q1215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q1214 rfl
                         have q1216 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                         have q1217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q1216 (@Eq.refl Bool true)
                         have q1218 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                           (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                         have q1219 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q1220 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1218 q1219
                         have q1221 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q209 q216 q211 q218 q1215 q1217 q1220 (@Eq.refl Bool true)
                         have q1222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q554 rfl
                         have q1223 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                         have q1224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q1223 (@Eq.refl Bool true)
                         have q1225 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q1226 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1224 q1222 q1225
                         have q1227 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q1213 q1226 (RankCircuits.Cash.L.packD _ _ q1221)
                         have q1228 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q1227
                         have q1229 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨999999900000, 0, 0⟩) rfl
                         have q1230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨999999900000, 0, 0⟩) (⟨0, 248775975122400000, 17856⟩) q554 rfl
                         have q1231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999999900000, 0, 0⟩) (⟨999999900000, 0, 0⟩) q1223 rfl
                         have q1232 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨999999900000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248775975122400000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                           (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q1233 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1231 q1230 q1232
                         have q1234 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1228 q1229 q1233
                         have q1235 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q1212 q1234 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                           (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         have q1236 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q842 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q1237 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 6250 RankCircuits.Cash.Proof.eps)
                         have q1238 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1237
                         have q1239 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q842 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q1240 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1237) 1 RankCircuits.Cash.Proof.eps
                         let q1241 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1240
                         have q1242 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1239 (@RankCircuits.Cash.Proof.azl ℝ q5 q1241)
                         have q1243 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q848 q1238 q529 q1236 q1242
                         have q1244 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1240 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q1245 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1239 q1244 q234
                         have q1246 := RankCircuits.Cash.L.negD _ _ 4 q1245 (RankCircuits.Cash.L.packD _ _ q1243)
                         have q1247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q842) rfl
                         have q1248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1240) rfl
                         let q1249 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1240
                         have q1250 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1247 q1248 (@RankCircuits.Cash.Proof.aj ℝ q5 q843 q1249)
                         have q1251 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q1250 q1246
                         have q1252 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q843 q1249) RankCircuits.Cash.Proof.Kind.eq q1251
                         have q1253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q842) rfl
                         have q1254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1240) rfl
                         let q1255 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q842
                         let q1256 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q1240
                         have q1257 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1253 q1254 (@RankCircuits.Cash.Proof.aj ℝ q5 q1255 q1256)
                         have q1258 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q158
                         have q1259 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q154
                         let q1260 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q158) 1 RankCircuits.Cash.Proof.eps
                         have q1261 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1260 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1262 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1260 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q1263 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q154) 1 RankCircuits.Cash.Proof.eps
                         let q1264 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1263
                         have q1265 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1262 (@RankCircuits.Cash.Proof.azr ℝ q5 q1264)
                         have q1266 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1258 q1259 q156 q1261 q1265
                         have q1267 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1266)
                         have q1268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨400000000, 0, 0⟩) (⟨400000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1263) (@Eq.refl Bool true)
                         have q1269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨400000000, 0, 0⟩) (⟨0, 800000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1260) (@Eq.refl Bool true)
                         let q1270 := RankCircuits.Cash.Proof.leaf ⟨400000000, 0, 0⟩ q1263
                         let q1271 := RankCircuits.Cash.Proof.leaf ⟨0, 800000000, 0⟩ q1260
                         have q1272 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1268 q1269 (@RankCircuits.Cash.Proof.aj ℝ q5 q1270 q1271)
                         have q1273 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q859
                         have q1274 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q857
                         let q1275 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q859) 1 RankCircuits.Cash.Proof.eps
                         have q1276 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1275 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1277 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1275 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q1278 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q857) 1 RankCircuits.Cash.Proof.eps
                         let q1279 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1278
                         have q1280 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1277 (@RankCircuits.Cash.Proof.azr ℝ q5 q1279)
                         have q1281 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1273 q1274 q521 q1276 q1280
                         have q1282 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1281)
                         have q1283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1278) (@Eq.refl Bool true)
                         have q1284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 64, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1275) (@Eq.refl Bool true)
                         let q1285 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q1278
                         let q1286 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q1275
                         have q1287 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1283 q1284 (@RankCircuits.Cash.Proof.aj ℝ q5 q1285 q1286)
                         have q1288 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1267 q1272) (RankCircuits.Cash.Proof.heqMul _ _ _ q1282 q1287) (@RankCircuits.Cash.Proof.right0 ℝ _ q1285 q1286 _ _ _
                           (@RankCircuits.Cash.Proof.left0 ℝ _ q1270 q1271 q1285 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1270 q1285) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1271)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1286))
                         let q1289 := RankCircuits.Cash.Proof.node q1270 q1285
                         let q1290 := RankCircuits.Cash.Proof.node q1256 q1289
                         have q1291 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1256 q1289) (@RankCircuits.Cash.Proof.aj ℝ q5 q1290 q1271)
                         let q1292 := RankCircuits.Cash.Proof.node q1290 q1271
                         have q1293 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1291 (@RankCircuits.Cash.Proof.aj ℝ q5 q1255 q1292)
                         have q1294 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1255 q1292) q1286
                         have q1295 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1293 q1294
                         have q1296 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1252 q1257) q1288 q1295
                         have q1297 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q863
                         have q1298 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1042 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1299 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1042 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q1300 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q863) 1 RankCircuits.Cash.Proof.eps
                         let q1301 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1300
                         have q1302 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1299 (@RankCircuits.Cash.Proof.azl ℝ q5 q1301)
                         have q1303 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1047 q1297 q513 q1298 q1302
                         have q1304 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1300 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q1305 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1299 q1304 q234
                         have q1306 := RankCircuits.Cash.L.negD _ _ 4 q1305 (RankCircuits.Cash.L.packD _ _ q1303)
                         have q1307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1042) rfl
                         have q1308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1300) rfl
                         let q1309 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1300
                         have q1310 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1307 q1308 (@RankCircuits.Cash.Proof.aj ℝ q5 q1043 q1309)
                         have q1311 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q1310 q1306
                         have q1312 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1043 q1309) RankCircuits.Cash.Proof.Kind.eq q1311
                         have q1313 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1042) rfl
                         have q1314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨512, 0, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1300) rfl
                         let q1315 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q1042
                         let q1316 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q1300
                         have q1317 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1313 q1314 (@RankCircuits.Cash.Proof.aj ℝ q5 q1315 q1316)
                         have q1318 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1005 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1319 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1005 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1320 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q566)
                         have q1321 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1319 q1320
                         have q1322 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1010 q564 q177 q1318 q1321
                         have q1323 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q566 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q1324 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1005) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q566) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1005)
                           (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q566) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1319 q1323 q234
                         have q1325 := RankCircuits.Cash.L.negD _ _ 4 q1324 (RankCircuits.Cash.L.packD _ _ q1322)
                         have q1326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1005) rfl
                         have q1327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q566) rfl
                         let q1328 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q566
                         have q1329 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1326 q1327 (@RankCircuits.Cash.Proof.aj ℝ q5 q1006 q1328)
                         have q1330 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q1329 q1325
                         have q1331 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1006 q1328) RankCircuits.Cash.Proof.Kind.eq q1330
                         have q1332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 25600000000, 0⟩) (⟨0, 25600000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1005) rfl
                         have q1333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 25600000000, 0⟩) (⟨12800000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q566) rfl
                         let q1334 := RankCircuits.Cash.Proof.leaf ⟨0, 25600000000, 0⟩ q1005
                         let q1335 := RankCircuits.Cash.Proof.leaf ⟨12800000000, 0, 0⟩ q566
                         have q1336 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1332 q1333 (@RankCircuits.Cash.Proof.aj ℝ q5 q1334 q1335)
                         have q1337 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1312 q1317) (RankCircuits.Cash.Proof.heqMul _ _ _ q1331 q1336)
                           (@RankCircuits.Cash.Proof.both ℝ _ q1315 q1316 q1334 q1335 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q1315 q1334) (@RankCircuits.Cash.Proof.aj ℝ _ q1316 q1335) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         let q1338 := RankCircuits.Cash.Proof.node q1334 q1315
                         let q1339 := RankCircuits.Cash.Proof.node q1316 q1335
                         let q1340 := RankCircuits.Cash.Proof.node q1290 q1339
                         have q1341 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1290 q1339) (@RankCircuits.Cash.Proof.aj ℝ q5 q1340 q1271)
                         let q1342 := RankCircuits.Cash.Proof.node q1255 q1338
                         let q1343 := RankCircuits.Cash.Proof.node q1340 q1271
                         have q1344 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1255 q1338) q1341 (@RankCircuits.Cash.Proof.aj ℝ q5 q1342 q1343)
                         have q1345 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1342 q1343) q1286
                         have q1346 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1344 q1345
                         have q1347 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1296 q1337 q1346
                         let q1348 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨10000, 0, 0⟩ q411) q1209) (RankCircuits.Cash.Proof.leaf ⟨999999900000, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                           (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         let q1349 := RankCircuits.Cash.Proof.node q1348 q1340
                         have q1350 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1348 q1340) (@RankCircuits.Cash.Proof.aj ℝ q5 q1349 q1271)
                         let q1351 := RankCircuits.Cash.Proof.node q1349 q1271
                         have q1352 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1350 (@RankCircuits.Cash.Proof.aj ℝ q5 q1342 q1351)
                         have q1353 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 248775975122400000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1286
                         let q1354 := RankCircuits.Cash.Proof.node q1286 (RankCircuits.Cash.Proof.leaf ⟨0, 248775975122400000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         let q1355 := RankCircuits.Cash.Proof.leaf ⟨0, 10000, 0⟩ q397
                         let q1356 := RankCircuits.Cash.Proof.node q1210 q1355
                         have q1357 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1353 (@RankCircuits.Cash.Proof.aj ℝ q5 q1354 q1356)
                         have q1358 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1342 q1351) (RankCircuits.Cash.Proof.node q1354 q1356)
                         have q1359 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1352 q1357 q1358
                         have q1360 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1235 q1347 q1359
                         let q1362 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q162) 1 RankCircuits.Cash.Proof.eps
                         let q1363 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1092 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1362)) q727
                         have q1364 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q162
                         have q1365 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1091 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         let q1366 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1362
                         have q1367 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1365 (@RankCircuits.Cash.Proof.azl ℝ q5 q1366)
                         have q1368 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1367 q252 (@RankCircuits.Cash.Proof.azr ℝ q5 q1366)
                         have q1369 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1087 q205 q1364 q163 (@RankCircuits.Cash.Proof.aj ℝ q5 q1092 q727) q1368
                         have q1370 := @RankCircuits.Cash.L.weaken ℝ _ q162 1 3 rfl (RankCircuits.Cash.L.refute _ _ q285)
                         have q1371 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q251 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q1372 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1091 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q1373 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1362 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q1374 := @RankCircuits.Cash.Proof.both ℝ _ q1092 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1362) (RankCircuits.Cash.Proof.leaf
                           ⟨0, 1, 0⟩ q1091) q1366 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1372 q1373 q234
                         have q1375 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1374 q1371 q234
                         have q1377 := fun (q1361 : RankCircuits.Cash.L.D q1363 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1369 q1370 (RankCircuits.Cash.L.negD _ _ _ q1375 q1361)
                         have q1378 := @RankCircuits.Cash.L.unpackD ℝ q5 q1363 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1377)
                         have q1379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1600000000, 0⟩) (⟨0, 1600000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q251) rfl
                         have q1380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1600000000, 0⟩) (⟨0, 1600000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1091) rfl
                         have q1381 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1600000000, 0⟩) (⟨1600000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1362) rfl
                         let q1382 := RankCircuits.Cash.Proof.leaf ⟨0, 1600000000, 0⟩ q1091
                         let q1383 := RankCircuits.Cash.Proof.leaf ⟨1600000000, 0, 0⟩ q1362
                         have q1384 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1380 q1381 (@RankCircuits.Cash.Proof.aj ℝ q5 q1382 q1383)
                         let q1385 := RankCircuits.Cash.Proof.leaf ⟨0, 1600000000, 0⟩ q251
                         have q1386 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1382 q1383) q1385
                         have q1387 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1384 q1379 q1386
                         have q1388 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q92
                         let q1389 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q92) 1 RankCircuits.Cash.Proof.eps
                         have q1390 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1389 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1391 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1389 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1392 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q822)
                         have q1393 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1391 q1392
                         have q1394 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1388 q821 q90 q1390 q1393
                         have q1395 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1394)
                         have q1396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20000, 0, 0⟩) (⟨20000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q822) rfl
                         have q1397 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨20000, 0, 0⟩) (⟨0, 40000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1389) (@Eq.refl Bool true)
                         let q1398 := RankCircuits.Cash.Proof.leaf ⟨20000, 0, 0⟩ q822
                         let q1399 := RankCircuits.Cash.Proof.leaf ⟨0, 40000, 0⟩ q1389
                         have q1400 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1396 q1397 (@RankCircuits.Cash.Proof.aj ℝ q5 q1398 q1399)
                         have q1401 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1378 q1387) (RankCircuits.Cash.Proof.heqMul _ _ _ q1395 q1400) (@RankCircuits.Cash.Proof.both ℝ _ _ q1385 q1398 q1399 _ _ _
                           (@RankCircuits.Cash.Proof.left1 ℝ _ q1382 q1383 q1398 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1383 q1398) (@RankCircuits.Cash.Proof.aj ℝ _ q1382 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q1385 q1399)
                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         let q1402 := RankCircuits.Cash.Proof.node q1315 q1382
                         have q1403 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1315 q1382) (@RankCircuits.Cash.Proof.aj ℝ q5 q1334 q1402)
                         let q1404 := RankCircuits.Cash.Proof.node q1334 q1402
                         have q1405 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1403 (@RankCircuits.Cash.Proof.aj ℝ q5 q1255 q1404)
                         let q1406 := RankCircuits.Cash.Proof.node q1383 q1398
                         let q1407 := RankCircuits.Cash.Proof.node q1349 q1406
                         have q1408 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1349 q1406) (@RankCircuits.Cash.Proof.aj ℝ q5 q1407 q1271)
                         have q1409 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1255 q1404) (RankCircuits.Cash.Proof.node q1407 q1271)
                         have q1410 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1405 q1408 q1409
                         have q1411 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 248775975122400000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1399
                         let q1412 := RankCircuits.Cash.Proof.node q1399 (RankCircuits.Cash.Proof.leaf ⟨0, 248775975122400000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q1413 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1411 (@RankCircuits.Cash.Proof.aj ℝ q5 q1286 q1412)
                         let q1414 := RankCircuits.Cash.Proof.node q1286 q1412
                         have q1415 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1413 (@RankCircuits.Cash.Proof.aj ℝ q5 q1385 q1414)
                         have q1416 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1385 q1414) q1356
                         have q1417 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1415 q1416
                         have q1418 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1410 q1417 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q1419 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1360 q1401 q1418
                         let q1420 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 50000 RankCircuits.Cash.Proof.eps)
                         have q1421 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1420
                         let q1422 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1420) 1 RankCircuits.Cash.Proof.eps
                         have q1423 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1422 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1424 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1422 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q1425 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1422
                         let q1426 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1422
                         have q1427 := @RankCircuits.Cash.Proof.left1 ℝ _ q8 q1425 q1426 RankCircuits.Cash.Proof.z q8 q1424 (@RankCircuits.Cash.Proof.azr ℝ q5 q8)
                         have q1428 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1421 q11 q541 q1423 q1427
                         have q1429 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1428)
                         have q1430 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q7) (@Eq.refl Bool true)
                         have q1431 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1422) (@Eq.refl Bool true)
                         let q1432 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                         have q1433 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1430 q1431 (@RankCircuits.Cash.Proof.aj ℝ q5 q1432 q1426)
                         have q1434 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1278 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1435 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1278 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1436 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1278) q849 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1278) RankCircuits.Cash.Proof.z q849 q1435
                           (@RankCircuits.Cash.Proof.azl ℝ q5 q849)
                         have q1437 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1274 q847 q524 q1434 q1436
                         have q1438 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q845 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q1439 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1435 q1438 q234
                         have q1440 := RankCircuits.Cash.L.negD _ _ 4 q1439 (RankCircuits.Cash.L.packD _ _ q1437)
                         have q1441 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1278) rfl
                         have q1442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q845) rfl
                         let q1443 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q845
                         have q1444 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1441 q1442 (@RankCircuits.Cash.Proof.aj ℝ q5 q1279 q1443)
                         have q1445 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q1444 q1440
                         have q1446 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1279 q1443) RankCircuits.Cash.Proof.Kind.eq q1445
                         have q1447 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1278) rfl
                         have q1448 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨64, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q845) rfl
                         let q1449 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q1278
                         let q1450 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q845
                         have q1451 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1447 q1448 (@RankCircuits.Cash.Proof.aj ℝ q5 q1449 q1450)
                         have q1452 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q875
                         have q1453 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q752 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1454 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q752 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q1455 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q875) 1 RankCircuits.Cash.Proof.eps
                         let q1456 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1455
                         have q1457 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1454 (@RankCircuits.Cash.Proof.azl ℝ q5 q1456)
                         have q1458 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q748 q1452 q500 q1453 q1457
                         have q1459 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1455 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q1460 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1454 q1459 q234
                         have q1461 := RankCircuits.Cash.L.negD _ _ 4 q1460 (RankCircuits.Cash.L.packD _ _ q1458)
                         have q1462 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q752) rfl
                         have q1463 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1455) rfl
                         let q1464 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1455
                         have q1465 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1462 q1463 (@RankCircuits.Cash.Proof.aj ℝ q5 q753 q1464)
                         have q1466 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q1465 q1461
                         have q1467 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q753 q1464) RankCircuits.Cash.Proof.Kind.eq q1466
                         have q1468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8192, 0, 0⟩) (⟨8192, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q752) rfl
                         have q1469 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8192, 0, 0⟩) (⟨0, 4096, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1455) rfl
                         let q1470 := RankCircuits.Cash.Proof.leaf ⟨8192, 0, 0⟩ q752
                         let q1471 := RankCircuits.Cash.Proof.leaf ⟨0, 4096, 0⟩ q1455
                         have q1472 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1468 q1469 (@RankCircuits.Cash.Proof.aj ℝ q5 q1470 q1471)
                         have q1473 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1446 q1451) (RankCircuits.Cash.Proof.heqMul _ _ _ q1467 q1472) (@RankCircuits.Cash.Proof.right1 ℝ _ q1470 q1471 _ _ _
                           (@RankCircuits.Cash.Proof.left1 ℝ _ q1449 q1450 q1471 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1450 q1471) (@RankCircuits.Cash.Proof.aj ℝ _ q1449 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q1470 _))
                         have q1474 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1362 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1475 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1362 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1476 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1260)
                         have q1477 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1475 q1476
                         have q1478 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1364 q1258 q160 q1474 q1477
                         have q1479 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1260 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q1480 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1362) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1260) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1362)
                           (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1260) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1475 q1479 q234
                         have q1481 := RankCircuits.Cash.L.negD _ _ 4 q1480 (RankCircuits.Cash.L.packD _ _ q1478)
                         have q1482 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1362) rfl
                         have q1483 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1260) rfl
                         let q1484 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1260
                         have q1485 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1482 q1483 (@RankCircuits.Cash.Proof.aj ℝ q5 q1366 q1484)
                         have q1486 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q1485 q1481
                         have q1487 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1366 q1484) RankCircuits.Cash.Proof.Kind.eq q1486
                         have q1488 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1600000000, 0⟩) (⟨0, 1600000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1362) rfl
                         have q1489 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1600000000, 0⟩) (⟨800000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1260) rfl
                         let q1490 := RankCircuits.Cash.Proof.leaf ⟨0, 1600000000, 0⟩ q1362
                         let q1491 := RankCircuits.Cash.Proof.leaf ⟨800000000, 0, 0⟩ q1260
                         have q1492 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1488 q1489 (@RankCircuits.Cash.Proof.aj ℝ q5 q1490 q1491)
                         have q1493 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1473 (RankCircuits.Cash.Proof.heqMul _ _ _ q1487 q1492) (@RankCircuits.Cash.Proof.left1 ℝ _ q1470 _ _ _ _
                           (@RankCircuits.Cash.Proof.both ℝ _ q1449 _ q1490 q1491 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1449 q1490) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1491) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                           (@RankCircuits.Cash.Proof.aj ℝ _ q1470 _))
                         let q1494 := RankCircuits.Cash.Proof.node q1450 q1471
                         let q1495 := RankCircuits.Cash.Proof.node q1494 q1491
                         let q1496 := RankCircuits.Cash.Proof.node q1449 q1490
                         let q1497 := RankCircuits.Cash.Proof.node q1432 q1495
                         have q1498 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1432 q1495) (@RankCircuits.Cash.Proof.aj ℝ q5 q1496 q1497)
                         let q1499 := RankCircuits.Cash.Proof.node q1496 q1497
                         have q1500 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1498 (@RankCircuits.Cash.Proof.aj ℝ q5 q1470 q1499)
                         have q1501 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1470 q1499) q1426
                         have q1502 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1500 q1501
                         have q1503 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1429 q1433) q1493 q1502
                         have q1504 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1263 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1505 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1263 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1506 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q934)
                         have q1507 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1505 q1506
                         have q1508 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1259 q933 q152 q1504 q1507
                         have q1509 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q934 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q1510 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1263) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q934) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1263)
                           (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q934) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1505 q1509 q234
                         have q1511 := RankCircuits.Cash.L.negD _ _ 4 q1510 (RankCircuits.Cash.L.packD _ _ q1508)
                         have q1512 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1263) rfl
                         have q1513 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q934) rfl
                         let q1514 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q934
                         have q1515 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1512 q1513 (@RankCircuits.Cash.Proof.aj ℝ q5 q1264 q1514)
                         have q1516 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q1515 q1511
                         have q1517 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1264 q1514) RankCircuits.Cash.Proof.Kind.eq q1516
                         have q1518 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 400000000, 0⟩) (⟨0, 400000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1263) rfl
                         have q1519 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 400000000, 0⟩) (⟨200000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q934) rfl
                         let q1520 := RankCircuits.Cash.Proof.leaf ⟨0, 400000000, 0⟩ q1263
                         let q1521 := RankCircuits.Cash.Proof.leaf ⟨200000000, 0, 0⟩ q934
                         have q1522 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1518 q1519 (@RankCircuits.Cash.Proof.aj ℝ q5 q1520 q1521)
                         let q1524 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1068
                         let q1525 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q871) 1 RankCircuits.Cash.Proof.eps
                         let q1526 := RankCircuits.Cash.Proof.node q1524 (RankCircuits.Cash.Proof.node q255 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1525))
                         have q1527 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q871
                         let q1528 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1525
                         have q1529 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1525 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q1530 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q252 q1529 q234
                         have q1531 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1530 (@RankCircuits.Cash.Proof.azr ℝ q5 q1524)
                         have q1532 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1527 q205 q1067 q506 (@RankCircuits.Cash.Proof.ajs ℝ q5 q1528 q727) q1531
                         have q1533 := @RankCircuits.Cash.L.weaken ℝ _ q869 1 3 rfl (RankCircuits.Cash.L.refute _ _ q893)
                         have q1535 := fun (q1523 : RankCircuits.Cash.L.D q1526 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1532 q1533 q1523
                         have q1536 := @RankCircuits.Cash.L.unpackD ℝ q5 q1526 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1535)
                         have q1537 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1068) rfl
                         have q1538 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q251) rfl
                         have q1539 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1525) rfl
                         have q1540 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1538 q1539 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         let q1541 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q1068
                         let q1542 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q1525
                         have q1543 := @RankCircuits.Cash.Proof.aj ℝ q5 q1541 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q251) q1542)
                         have q1544 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1537 q1540 q1543
                         have q1545 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1517 q1522) (RankCircuits.Cash.Proof.heqMul _ _ _ q1536 q1544) (@RankCircuits.Cash.Proof.right0 ℝ _ q1541 _ _ _ _
                           (@RankCircuits.Cash.Proof.left1 ℝ _ q1520 q1521 q1541 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1521 q1541) (@RankCircuits.Cash.Proof.aj ℝ _ q1520 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         have q1546 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q879
                         let q1547 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q879) 1 RankCircuits.Cash.Proof.eps
                         have q1548 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1547 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1549 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1547 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1550 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q749)
                         have q1551 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1549 q1550
                         have q1552 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1546 q746 q494 q1548 q1551
                         have q1553 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1552)
                         have q1554 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16384, 0⟩) (⟨0, 16384, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q749) rfl
                         have q1555 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 16384, 0⟩) (⟨32768, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1547) (@Eq.refl Bool true)
                         let q1556 := RankCircuits.Cash.Proof.leaf ⟨0, 16384, 0⟩ q749
                         let q1557 := RankCircuits.Cash.Proof.leaf ⟨32768, 0, 0⟩ q1547
                         have q1558 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1554 q1555 (@RankCircuits.Cash.Proof.aj ℝ q5 q1556 q1557)
                         have q1559 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1545 (RankCircuits.Cash.Proof.heqMul _ _ _ q1553 q1558) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1556 q1557 _ _ _
                           (@RankCircuits.Cash.Proof.left1 ℝ _ q1520 _ q1556 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1556) (@RankCircuits.Cash.Proof.aj ℝ _ q1520 _)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q1542 q1557 _ _
                           (@RankCircuits.Cash.Proof.aj ℝ _ q1542 q1557) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         have q1560 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q200
                         have q1561 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q251 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1562 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q251 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q1563 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q200) 1 RankCircuits.Cash.Proof.eps
                         let q1564 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1563
                         have q1565 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1562 (@RankCircuits.Cash.Proof.azr ℝ q5 q1564)
                         have q1566 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q205 q1560 q201 q1561 q1565
                         have q1567 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1566)
                         have q1568 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨409599967232, 0, 0⟩) (⟨409599967232, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1563) (@Eq.refl Bool true)
                         have q1569 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨409599967232, 0, 0⟩) (⟨0, 819199934464, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q251) rfl
                         let q1570 := RankCircuits.Cash.Proof.leaf ⟨409599967232, 0, 0⟩ q1563
                         have q1571 := @RankCircuits.Cash.Proof.aj ℝ q5 q1570 (RankCircuits.Cash.Proof.leaf ⟨0, 819199934464, 0⟩ q251)
                         have q1572 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1568 q1569 q1571
                         let q1574 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q123) 1 RankCircuits.Cash.Proof.eps
                         let q1575 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q126) 1 RankCircuits.Cash.Proof.eps
                         let q1576 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1575
                         let q1577 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q326 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1574)) q1576
                         have q1578 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q126
                         have q1579 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q123
                         have q1580 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1575 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         let q1581 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1574
                         have q1582 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q790 (@RankCircuits.Cash.Proof.azl ℝ q5 q1581)
                         have q1583 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1582 q1580 (@RankCircuits.Cash.Proof.azr ℝ q5 q1581)
                         have q1584 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1578 q143 q1579 q124 (@RankCircuits.Cash.Proof.ajs ℝ q5 q1576 q326) q1583
                         have q1585 := @RankCircuits.Cash.L.weaken ℝ _ q123 1 3 rfl (RankCircuits.Cash.L.refute _ _ q342)
                         have q1586 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1575 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q1587 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1574 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q1588 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q797 q1587 q234
                         have q1589 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1588 q1586 q234
                         have q1591 := fun (q1573 : RankCircuits.Cash.L.D q1577 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1584 q1585 (RankCircuits.Cash.L.negD _ _ _ q1589 q1573)
                         have q1592 := @RankCircuits.Cash.L.unpackD ℝ q5 q1577 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1591)
                         have q1593 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5120000, 0⟩) (⟨0, 5120000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1575) rfl
                         have q1594 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5120000, 0⟩) (⟨0, 5120000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q325) rfl
                         have q1595 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 5120000, 0⟩) (⟨5120000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1574) rfl
                         let q1596 := RankCircuits.Cash.Proof.leaf ⟨0, 5120000, 0⟩ q325
                         let q1597 := RankCircuits.Cash.Proof.leaf ⟨5120000, 0, 0⟩ q1574
                         have q1598 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1594 q1595 (@RankCircuits.Cash.Proof.aj ℝ q5 q1596 q1597)
                         let q1599 := RankCircuits.Cash.Proof.leaf ⟨0, 5120000, 0⟩ q1575
                         have q1600 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1596 q1597) q1599
                         have q1601 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1598 q1593 q1600
                         have q1602 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1567 q1572) (RankCircuits.Cash.Proof.heqMul _ _ _ q1592 q1601) (@RankCircuits.Cash.Proof.both ℝ _ q1570 _ _ q1599 _ _ _
                           (@RankCircuits.Cash.Proof.right1 ℝ _ q1596 q1597 q1570 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1570 q1597) (@RankCircuits.Cash.Proof.aj ℝ _ q1596 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1599)
                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         let q1603 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1521 q1541) q1556
                         let q1604 := RankCircuits.Cash.Proof.node q1570 q1597
                         let q1605 := RankCircuits.Cash.Proof.node q1603 q1604
                         have q1606 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1603 q1604) (@RankCircuits.Cash.Proof.aj ℝ q5 q1520 q1605)
                         let q1607 := RankCircuits.Cash.Proof.node q1520 q1605
                         have q1608 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1606 (@RankCircuits.Cash.Proof.aj ℝ q5 q1596 q1607)
                         have q1609 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q251 (⟨1024, 0, 0⟩) (⟨0, 819199934464, 0⟩) (⟨0, 819199933440, 0⟩) rfl
                         let q1610 := RankCircuits.Cash.Proof.leaf ⟨0, 819199933440, 0⟩ q251
                         have q1611 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1609 (@RankCircuits.Cash.Proof.aj ℝ q5 q1610 q1599)
                         let q1612 := RankCircuits.Cash.Proof.node q1610 q1599
                         let q1613 := RankCircuits.Cash.Proof.node q1542 q1557
                         have q1614 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1611 (@RankCircuits.Cash.Proof.aj ℝ q5 q1612 q1613)
                         have q1615 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1596 q1607) (RankCircuits.Cash.Proof.node q1612 q1613)
                         have q1616 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1608 q1614 q1615
                         have q1617 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1559 q1602 q1616
                         let q1618 := RankCircuits.Cash.Proof.node q1520 q1449
                         have q1619 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1449 q1520) (@RankCircuits.Cash.Proof.aj ℝ q5 q1618 q1490)
                         let q1620 := RankCircuits.Cash.Proof.node q1618 q1490
                         let q1621 := RankCircuits.Cash.Proof.node q1497 q1605
                         have q1622 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1619 (@RankCircuits.Cash.Proof.aj ℝ q5 q1497 q1605) (@RankCircuits.Cash.Proof.aj ℝ q5 q1620 q1621)
                         let q1623 := RankCircuits.Cash.Proof.node q1470 q1596
                         let q1624 := RankCircuits.Cash.Proof.node q1620 q1621
                         have q1625 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1470 q1596) q1622 (@RankCircuits.Cash.Proof.aj ℝ q5 q1623 q1624)
                         let q1626 := RankCircuits.Cash.Proof.node q1599 q1426
                         have q1627 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1426 q1599) (@RankCircuits.Cash.Proof.aj ℝ q5 q1610 q1626)
                         let q1628 := RankCircuits.Cash.Proof.node q1610 q1626
                         have q1629 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1627 (@RankCircuits.Cash.Proof.aj ℝ q5 q1628 q1613)
                         have q1630 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1623 q1624) (RankCircuits.Cash.Proof.node q1628 q1613)
                         have q1631 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1625 q1629 q1630
                         have q1632 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1503 q1617 q1631
                         have q1633 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1263 (⟨400000000, 0, 0⟩) (⟨0, 400000000, 0⟩) rfl
                         have q1634 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1278 (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
                         have q1635 := @RankCircuits.Cash.Proof.both ℝ _ q1270 q1285 q1520 q1449 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1633 q1634 q234
                         have q1636 := @RankCircuits.Cash.Proof.left1 ℝ _ q1256 q1289 q1618 RankCircuits.Cash.Proof.z q1256 q1635 (@RankCircuits.Cash.Proof.azr ℝ q5 q1256)
                         let q1637 := RankCircuits.Cash.Proof.node q1256 q1339
                         have q1638 := @RankCircuits.Cash.Proof.left0 ℝ _ q1290 q1339 q1618 q1256 q1637 q1636 (@RankCircuits.Cash.Proof.aj ℝ q5 q1256 q1339)
                         let q1639 := RankCircuits.Cash.Proof.node q1348 q1637
                         have q1640 := @RankCircuits.Cash.Proof.left1 ℝ _ q1348 q1340 q1618 q1637 q1639 q1638 (@RankCircuits.Cash.Proof.aj ℝ q5 q1348 q1637)
                         have q1641 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1362 (⟨1600000000, 0, 0⟩) (⟨0, 1600000000, 0⟩) rfl
                         have q1642 := @RankCircuits.Cash.Proof.left0 ℝ _ q1383 q1398 q1490 RankCircuits.Cash.Proof.z q1398 q1641 (@RankCircuits.Cash.Proof.azl ℝ q5 q1398)
                         have q1643 := @RankCircuits.Cash.Proof.both ℝ _ q1349 q1406 q1618 q1490 q1639 q1398 (RankCircuits.Cash.Proof.node q1639 q1398) q1640 q1642 (@RankCircuits.Cash.Proof.aj ℝ q5 q1639 q1398)
                         have q1644 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1260 (⟨0, 800000000, 0⟩) (⟨800000000, 0, 0⟩) rfl
                         have q1645 := @RankCircuits.Cash.Proof.right1 ℝ _ q1494 q1491 q1271 RankCircuits.Cash.Proof.z q1494 q1644 (@RankCircuits.Cash.Proof.azr ℝ q5 q1494)
                         let q1646 := RankCircuits.Cash.Proof.node q1432 q1494
                         have q1647 := @RankCircuits.Cash.Proof.right1 ℝ _ q1432 q1495 q1271 q1494 q1646 q1645 (@RankCircuits.Cash.Proof.aj ℝ q5 q1432 q1494)
                         have q1648 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1647 (@RankCircuits.Cash.Proof.aj ℝ q5 q1646 q1605)
                         have q1649 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1643 q1648 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         let q1650 := RankCircuits.Cash.Proof.node q1596 q1255
                         have q1651 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1255 q1596) (@RankCircuits.Cash.Proof.aj ℝ q5 q1470 q1650)
                         let q1652 := RankCircuits.Cash.Proof.node q1470 q1650
                         have q1653 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1651 (@RankCircuits.Cash.Proof.aj ℝ q5 q1652 q1404)
                         have q1654 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1652 q1404) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1639 q1398) (RankCircuits.Cash.Proof.node q1646 q1605))
                         have q1655 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1653 q1649 q1654
                         have q1656 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q251 (⟨0, 1600000000, 0⟩) (⟨0, 819199933440, 0⟩) (⟨0, 820799933440, 0⟩) rfl
                         let q1657 := RankCircuits.Cash.Proof.leaf ⟨0, 820799933440, 0⟩ q251
                         have q1658 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1656 (@RankCircuits.Cash.Proof.aj ℝ q5 q1657 q1626)
                         let q1659 := RankCircuits.Cash.Proof.node q1657 q1626
                         have q1660 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1658 (@RankCircuits.Cash.Proof.aj ℝ q5 q1659 q1414)
                         let q1661 := RankCircuits.Cash.Proof.node q1210 q1557
                         have q1662 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1210 q1557) (@RankCircuits.Cash.Proof.aj ℝ q5 q1661 q1355)
                         let q1663 := RankCircuits.Cash.Proof.node q1661 q1355
                         have q1664 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1662 (@RankCircuits.Cash.Proof.aj ℝ q5 q1542 q1663)
                         have q1665 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1659 q1414) (RankCircuits.Cash.Proof.node q1542 q1663)
                         have q1666 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1660 q1664 q1665
                         have q1667 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1655 q1666 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q1668 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1419 q1632 q1667
                         have q1669 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q842 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                         have q1670 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q325 (⟨7840000, 0, 0⟩) (⟨0, 5120000, 0⟩) (⟨2720000, 0, 0⟩) rfl
                         let q1671 := RankCircuits.Cash.Proof.leaf ⟨2720000, 0, 0⟩ q325
                         have q1672 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1670 (@RankCircuits.Cash.Proof.aj ℝ q5 q1671 q808)
                         let q1673 := RankCircuits.Cash.Proof.node q1671 q808
                         have q1674 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1672 (@RankCircuits.Cash.Proof.aj ℝ q5 q1673 q830)
                         let q1675 := RankCircuits.Cash.Proof.node q1673 q830
                         have q1676 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1674 q1669 (@RankCircuits.Cash.Proof.azr ℝ q5 q1675)
                         let q1677 := RankCircuits.Cash.Proof.node q1675 q956
                         have q1678 := @RankCircuits.Cash.Proof.left0 ℝ _ q1154 q956 q1650 q1675 q1677 q1676 (@RankCircuits.Cash.Proof.aj ℝ q5 q1675 q956)
                         have q1679 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q752 (⟨0, 8192, 0⟩) (⟨8192, 0, 0⟩) rfl
                         have q1680 := @RankCircuits.Cash.Proof.left1 ℝ _ q742 q759 q1470 RankCircuits.Cash.Proof.z q742 q1679 (@RankCircuits.Cash.Proof.azr ℝ q5 q742)
                         let q1681 := RankCircuits.Cash.Proof.node q717 q742
                         have q1682 := @RankCircuits.Cash.Proof.left1 ℝ _ q717 q763 q1470 q742 q1681 q1680 (@RankCircuits.Cash.Proof.aj ℝ q5 q717 q742)
                         have q1683 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1682 q1678 (@RankCircuits.Cash.Proof.aj ℝ q5 q1681 q1677)
                         have q1684 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1005 (⟨25600000000, 0, 0⟩) (⟨0, 25600000000, 0⟩) rfl
                         have q1685 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1042 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
                         have q1686 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1091 (⟨1600000000, 0, 0⟩) (⟨0, 1600000000, 0⟩) rfl
                         have q1687 := @RankCircuits.Cash.Proof.both ℝ _ q1060 q1098 q1315 q1382 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1685 q1686 q234
                         have q1688 := @RankCircuits.Cash.Proof.both ℝ _ q1024 q1119 q1334 q1402 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1684 q1687 q234
                         let q1689 := RankCircuits.Cash.Proof.node q1681 q1677
                         have q1690 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1683 q1688 (@RankCircuits.Cash.Proof.azr ℝ q5 q1689)
                         have q1691 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1144 q686) q1689
                         have q1692 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1690 q1691
                         have q1693 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q411 (⟨0, 8704, 0⟩) (⟨10000, 0, 0⟩) (⟨1296, 0, 0⟩) rfl
                         let q1694 := RankCircuits.Cash.Proof.leaf ⟨1296, 0, 0⟩ q411
                         have q1695 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1693 (@RankCircuits.Cash.Proof.aj ℝ q5 q1694 q1209)
                         let q1696 := RankCircuits.Cash.Proof.node q1694 q1209
                         have q1697 := @RankCircuits.Cash.Proof.aj ℝ q5 q1696 (RankCircuits.Cash.Proof.leaf ⟨999999900000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q1698 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1695 q1697
                         have q1699 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q566 (⟨0, 12800000000, 0⟩) (⟨12800000000, 0, 0⟩) rfl
                         have q1700 := @RankCircuits.Cash.Proof.right1 ℝ _ q1316 q1335 q577 RankCircuits.Cash.Proof.z q1316 q1699 (@RankCircuits.Cash.Proof.azr ℝ q5 q1316)
                         let q1701 := RankCircuits.Cash.Proof.node q1256 q1316
                         have q1702 := @RankCircuits.Cash.Proof.right1 ℝ _ q1256 q1339 q577 q1316 q1701 q1700 (@RankCircuits.Cash.Proof.aj ℝ q5 q1256 q1316)
                         let q1703 := RankCircuits.Cash.Proof.node q1696 (RankCircuits.Cash.Proof.leaf ⟨999999900000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q1704 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1698 q1702 (@RankCircuits.Cash.Proof.aj ℝ q5 q1703 q1701)
                         have q1705 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q822 (⟨0, 20000, 0⟩) (⟨20000, 0, 0⟩) rfl
                         have q1706 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.node q1703 q1701)
                         have q1707 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1704 q1705 q1706
                         have q1708 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q934 (⟨0, 200000000, 0⟩) (⟨200000000, 0, 0⟩) rfl
                         have q1709 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1068 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
                         have q1710 := @RankCircuits.Cash.Proof.both ℝ _ q943 q1076 q1521 q1541 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1708 q1709 q234
                         have q1711 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q749 (⟨16384, 0, 0⟩) (⟨0, 16384, 0⟩) rfl
                         have q1712 := @RankCircuits.Cash.Proof.both ℝ _ q1126 q760 (RankCircuits.Cash.Proof.node q1521 q1541) q1556 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1710 q1711 q234
                         have q1713 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1712 (@RankCircuits.Cash.Proof.azl ℝ q5 q1604)
                         have q1714 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q845 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                         have q1715 := @RankCircuits.Cash.Proof.right0 ℝ _ q1450 q1471 q918 RankCircuits.Cash.Proof.z q1471 q1714 (@RankCircuits.Cash.Proof.azl ℝ q5 q1471)
                         have q1716 := @RankCircuits.Cash.Proof.right1 ℝ _ q1432 q1494 q918 q1471 (RankCircuits.Cash.Proof.node q1432 q1471) q1715 (@RankCircuits.Cash.Proof.aj ℝ q5 q1432 q1471)
                         have q1717 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1432 q1471) q1604
                         have q1718 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1716 q1713 q1717
                         have q1719 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1707 q1718 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q1720 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1692 q1719 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         let q1721 := RankCircuits.Cash.Proof.node q1399 q657
                         have q1722 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q657 q1399) (@RankCircuits.Cash.Proof.aj ℝ q5 q1721 q1039)
                         have q1723 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                           (⟨0, 24670353334088419887600000, 17856⟩) (⟨0, 248775975122400000, 17856⟩) (⟨0, 24670353582864395010000000, 17856⟩) rfl
                         have q1724 := @RankCircuits.Cash.Proof.aj ℝ q5 q740 (RankCircuits.Cash.Proof.leaf ⟨0, 24670353582864395010000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q1725 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1723 q1724
                         let q1726 := RankCircuits.Cash.Proof.node q1721 q1039
                         let q1727 := RankCircuits.Cash.Proof.node q740 (RankCircuits.Cash.Proof.leaf ⟨0, 24670353582864395010000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q1728 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1722 q1725 (@RankCircuits.Cash.Proof.aj ℝ q5 q1726 q1727)
                         let q1729 := RankCircuits.Cash.Proof.node q632 q1286
                         let q1730 := RankCircuits.Cash.Proof.node q1726 q1727
                         have q1731 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q632 q1286) q1728 (@RankCircuits.Cash.Proof.aj ℝ q5 q1729 q1730)
                         have q1732 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q251 (⟨0, 127999999456, 0⟩) (⟨0, 820799933440, 0⟩) (⟨0, 948799932896, 0⟩) rfl
                         let q1733 := RankCircuits.Cash.Proof.leaf ⟨0, 948799932896, 0⟩ q251
                         have q1734 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1732 (@RankCircuits.Cash.Proof.aj ℝ q5 q1733 q1626)
                         have q1735 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1733 q1626) (RankCircuits.Cash.Proof.node q1729 q1730)
                         have q1736 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1734 q1731 q1735
                         let q1737 := RankCircuits.Cash.Proof.node q1355 q1109
                         have q1738 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1109 q1355) (@RankCircuits.Cash.Proof.aj ℝ q5 q1180 q1737)
                         let q1739 := RankCircuits.Cash.Proof.node q1180 q1737
                         have q1740 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1738 (@RankCircuits.Cash.Proof.aj ℝ q5 q1661 q1739)
                         have q1741 := @RankCircuits.Cash.Proof.aj ℝ q5 q1542 (RankCircuits.Cash.Proof.node q1661 q1739)
                         have q1742 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1740 q1741
                         have q1743 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1736 q1742 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q1744 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1720 q1743 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q1745 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1185 q1668 q1744
                         have q1747 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                           (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q1748 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩)
                           (⟨6, 0, 0⟩) rfl
                         have q1749 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1748 (@RankCircuits.Cash.Proof.azr ℝ q5 q727)
                         have q1750 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1747 q1749 (@RankCircuits.Cash.Proof.azl ℝ q5 q727)
                         have q1752 := fun (q1746 : RankCircuits.Cash.L.D q256 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q205 q220 q222 q1750 _ _ _ 2 (@RankCircuits.Cash.L.topD ℝ q5 q204) q226 q248
                           (RankCircuits.Cash.L.negD _ _ _ q254 q1746) (@Eq.refl Bool true)
                         have q1753 := RankCircuits.Cash.L.negD _ _ _ q254 (RankCircuits.Cash.L.refute _ _ q1752)
                         have q1754 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q727 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                           (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) RankCircuits.Cash.Proof.Kind.ge q1753
                         have q1755 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨999999900000, 0, 0⟩) (⟨0, 999999900000, 0⟩) q1223 rfl
                         have q1756 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999999900000, 0, 0⟩) (⟨999999900000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q251) rfl
                         have q1757 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨999999900000, 0, 0⟩) (⟨0, 5999999400000, 0⟩) q554 rfl
                         have q1758 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1756 q1757 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         let q1759 := RankCircuits.Cash.Proof.leaf ⟨999999900000, 0, 0⟩ q251
                         have q1760 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 999999900000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q1759 (RankCircuits.Cash.Proof.leaf ⟨0, 5999999400000, 0⟩ (RankCircuits.Cash.Proof.pre
                           (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                         have q1761 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1755 q1758 q1760
                         have q1762 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1754 q1229 q1761
                         let q1764 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q51) 1 RankCircuits.Cash.Proof.eps
                         let q1765 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q702 q412) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1764)
                         have q1766 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q51
                         have q1767 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q701 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q1768 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1767 q643 q234
                         let q1769 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1764
                         have q1770 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1768 (@RankCircuits.Cash.Proof.azl ℝ q5 q1769)
                         have q1771 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q698 q76 q1766 q52 (@RankCircuits.Cash.Proof.aj ℝ q5 q702 q412) q1770
                         have q1772 := @RankCircuits.Cash.L.weaken ℝ _ q51 1 3 rfl (RankCircuits.Cash.L.refute _ _ q432)
                         have q1773 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1764 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q1774 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q411 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q1775 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q705 q1774 q234
                         have q1776 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1775 q1773 q234
                         have q1778 := fun (q1763 : RankCircuits.Cash.L.D q1765 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1771 q1772 (RankCircuits.Cash.L.negD _ _ _ q1776 q1763)
                         have q1779 := @RankCircuits.Cash.L.unpackD ℝ q5 q1765 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1778)
                         have q1780 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1764) rfl
                         have q1781 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q701) rfl
                         have q1782 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q411) rfl
                         have q1783 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1781 q1782 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         let q1784 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q701
                         let q1785 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q411
                         let q1786 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q1764
                         have q1787 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1784 q1785) q1786
                         have q1788 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1783 q1780 q1787
                         have q1789 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q1762 (RankCircuits.Cash.Proof.heqMul _ _ _ q1779 q1788) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q1786 _ _ _
                           (@RankCircuits.Cash.Proof.right1 ℝ _ q1784 q1785 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q1785) (@RankCircuits.Cash.Proof.aj ℝ _ q1784 _)) (@RankCircuits.Cash.Proof.left0 ℝ _ q1759 _ q1786 _ _
                           (@RankCircuits.Cash.Proof.aj ℝ _ q1759 q1786) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         have q1790 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q111
                         have q1791 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q107
                         let q1792 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q111) 1 RankCircuits.Cash.Proof.eps
                         have q1793 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1792 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1794 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1792 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q1795 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q107) 1 RankCircuits.Cash.Proof.eps
                         let q1796 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1795
                         have q1797 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1794 (@RankCircuits.Cash.Proof.azr ℝ q5 q1796)
                         have q1798 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1790 q1791 q109 q1793 q1797
                         have q1799 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1798)
                         have q1800 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨320000, 0, 0⟩) (⟨320000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1795) (@Eq.refl Bool true)
                         have q1801 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨320000, 0, 0⟩) (⟨0, 640000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1792) (@Eq.refl Bool true)
                         let q1802 := RankCircuits.Cash.Proof.leaf ⟨320000, 0, 0⟩ q1795
                         let q1803 := RankCircuits.Cash.Proof.leaf ⟨0, 640000, 0⟩ q1792
                         have q1804 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1800 q1801 (@RankCircuits.Cash.Proof.aj ℝ q5 q1802 q1803)
                         have q1805 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q69
                         have q1806 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q949 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1807 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q949 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q1808 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q69) 1 RankCircuits.Cash.Proof.eps
                         let q1809 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1808
                         have q1810 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1807 (@RankCircuits.Cash.Proof.azl ℝ q5 q1809)
                         have q1811 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q946 q1805 q70 q1806 q1810
                         have q1812 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1808 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q1813 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1807 q1812 q234
                         have q1814 := RankCircuits.Cash.L.negD _ _ 4 q1813 (RankCircuits.Cash.L.packD _ _ q1811)
                         have q1815 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q949) rfl
                         have q1816 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1808) rfl
                         let q1817 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1808
                         have q1818 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1815 q1816 (@RankCircuits.Cash.Proof.aj ℝ q5 q950 q1817)
                         have q1819 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q1818 q1814
                         have q1820 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q950 q1817) RankCircuits.Cash.Proof.Kind.eq q1819
                         have q1821 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4096, 0⟩) (⟨0, 4096, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q949) rfl
                         have q1822 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4096, 0⟩) (⟨2048, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1808) rfl
                         let q1823 := RankCircuits.Cash.Proof.leaf ⟨0, 4096, 0⟩ q949
                         let q1824 := RankCircuits.Cash.Proof.leaf ⟨2048, 0, 0⟩ q1808
                         have q1825 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1821 q1822 (@RankCircuits.Cash.Proof.aj ℝ q5 q1823 q1824)
                         have q1826 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1799 q1804) (RankCircuits.Cash.Proof.heqMul _ _ _ q1820 q1825) (@RankCircuits.Cash.Proof.right1 ℝ _ q1823 q1824 _ _ _
                           (@RankCircuits.Cash.Proof.left0 ℝ _ q1802 q1803 q1824 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1802 q1824) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1803)) (@RankCircuits.Cash.Proof.aj ℝ _ q1823 _))
                         have q1827 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q861
                         have q1828 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1300 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1829 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1300 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q1830 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q861) 1 RankCircuits.Cash.Proof.eps
                         let q1831 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1830
                         have q1832 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1829 (@RankCircuits.Cash.Proof.azl ℝ q5 q1831)
                         have q1833 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1297 q1827 q516 q1828 q1832
                         have q1834 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1830 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q1835 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1829 q1834 q234
                         have q1836 := RankCircuits.Cash.L.negD _ _ 4 q1835 (RankCircuits.Cash.L.packD _ _ q1833)
                         have q1837 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1300) rfl
                         have q1838 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1830) rfl
                         have q1839 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1837 q1838 (@RankCircuits.Cash.Proof.aj ℝ _ q1301 _)
                         have q1840 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q1839 q1836
                         have q1841 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1301 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1830)) RankCircuits.Cash.Proof.Kind.eq q1840
                         have q1842 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1300) rfl
                         have q1843 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨256, 0, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1830) rfl
                         have q1844 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1842 q1843 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q1845 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1826 (RankCircuits.Cash.Proof.heqMul _ _ _ q1841 q1844) (@RankCircuits.Cash.Proof.both ℝ _ q1823 _ _ _ _ _ _
                           (@RankCircuits.Cash.Proof.aj ℝ _ q1823 _) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q1803 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1803)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         let q1846 := RankCircuits.Cash.Proof.node q1785 (RankCircuits.Cash.Proof.leaf ⟨0, 999999900000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         let q1847 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q1300
                         let q1848 := RankCircuits.Cash.Proof.node q1784 q1823
                         let q1849 := RankCircuits.Cash.Proof.node q1846 q1847
                         have q1850 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1784 q1823) (@RankCircuits.Cash.Proof.aj ℝ q5 q1846 q1847) (@RankCircuits.Cash.Proof.aj ℝ q5 q1848 q1849)
                         let q1851 := RankCircuits.Cash.Proof.node q1759 q1786
                         let q1852 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1802 q1824) (RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q1830)
                         let q1853 := RankCircuits.Cash.Proof.node q1851 q1852
                         have q1854 := @RankCircuits.Cash.Proof.aj ℝ q5 q1853 (RankCircuits.Cash.Proof.leaf ⟨0, 5999999400000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q1855 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1851 q1852) q1854
                         let q1856 := RankCircuits.Cash.Proof.node q1853 (RankCircuits.Cash.Proof.leaf ⟨0, 5999999400000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q1857 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1855 (@RankCircuits.Cash.Proof.aj ℝ q5 q1856 q1803)
                         have q1858 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1848 q1849) (RankCircuits.Cash.Proof.node q1856 q1803)
                         have q1859 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1850 q1857 q1858
                         have q1860 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1789 q1845 q1859
                         have q1861 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q783 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1862 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q783 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1863 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q783) q1576 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q783) RankCircuits.Cash.Proof.z q1576 q1862
                           (@RankCircuits.Cash.Proof.azl ℝ q5 q1576)
                         have q1864 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q788 q1578 q127 q1861 q1863
                         have q1865 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1862 q1586 q234
                         have q1866 := RankCircuits.Cash.L.negD _ _ 4 q1865 (RankCircuits.Cash.L.packD _ _ q1864)
                         have q1867 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q783) rfl
                         have q1868 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1575) rfl
                         have q1869 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1867 q1868 (@RankCircuits.Cash.Proof.aj ℝ _ q791 _)
                         have q1870 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q1869 q1866
                         have q1871 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q791 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1575)) RankCircuits.Cash.Proof.Kind.eq q1870
                         have q1872 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10240000, 0⟩) (⟨0, 10240000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q783) rfl
                         have q1873 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 10240000, 0⟩) (⟨5120000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1575) rfl
                         have q1874 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1872 q1873 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q1875 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1202 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1876 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1202 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q1877 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1422)
                         have q1878 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1876 q1877
                         have q1879 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1198 q1421 q538 q1875 q1878
                         have q1880 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1422 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q1881 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1202) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1422) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1202)
                           (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1422) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1876 q1880 q234
                         have q1882 := RankCircuits.Cash.L.negD _ _ 4 q1881 (RankCircuits.Cash.L.packD _ _ q1879)
                         have q1883 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1202) rfl
                         have q1884 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1422) rfl
                         let q1885 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1422
                         have q1886 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1883 q1884 (@RankCircuits.Cash.Proof.aj ℝ q5 q1203 q1885)
                         have q1887 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q1886 q1882
                         have q1888 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1203 q1885) RankCircuits.Cash.Proof.Kind.eq q1887
                         have q1889 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1202) rfl
                         have q1890 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1422) rfl
                         let q1891 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q1202
                         have q1892 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1889 q1890 (@RankCircuits.Cash.Proof.aj ℝ q5 q1891 q1425)
                         have q1893 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1871 q1874) (RankCircuits.Cash.Proof.heqMul _ _ _ q1888 q1892) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1891 q1425 _ _ _
                           (@RankCircuits.Cash.Proof.aj ℝ _ _ q1891) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1425) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         let q1894 := RankCircuits.Cash.Proof.leaf ⟨0, 10240000, 0⟩ q783
                         let q1895 := RankCircuits.Cash.Proof.node q1894 q1823
                         have q1896 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1823 q1894) (@RankCircuits.Cash.Proof.aj ℝ q5 q1784 q1895)
                         let q1897 := RankCircuits.Cash.Proof.node q1785 q1891
                         have q1898 := @RankCircuits.Cash.Proof.aj ℝ q5 q1897 (RankCircuits.Cash.Proof.leaf ⟨0, 999999900000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q1899 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1785 q1891) q1898
                         let q1900 := RankCircuits.Cash.Proof.node q1897 (RankCircuits.Cash.Proof.leaf ⟨0, 999999900000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q1901 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1899 (@RankCircuits.Cash.Proof.aj ℝ q5 q1900 q1847)
                         let q1902 := RankCircuits.Cash.Proof.node q1784 q1895
                         let q1903 := RankCircuits.Cash.Proof.node q1900 q1847
                         have q1904 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1896 q1901 (@RankCircuits.Cash.Proof.aj ℝ q5 q1902 q1903)
                         let q1905 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨5120000, 0, 0⟩ q1575) q1425
                         let q1906 := RankCircuits.Cash.Proof.node q1853 q1905
                         have q1907 := @RankCircuits.Cash.Proof.aj ℝ q5 q1906 (RankCircuits.Cash.Proof.leaf ⟨0, 5999999400000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q1908 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1853 q1905) q1907
                         let q1909 := RankCircuits.Cash.Proof.node q1906 (RankCircuits.Cash.Proof.leaf ⟨0, 5999999400000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q1910 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1908 (@RankCircuits.Cash.Proof.aj ℝ q5 q1909 q1803)
                         have q1911 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1902 q1903) (RankCircuits.Cash.Proof.node q1909 q1803)
                         have q1912 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1904 q1910 q1911
                         have q1913 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1860 q1893 q1912
                         let q1915 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q103) 1 RankCircuits.Cash.Proof.eps
                         let q1916 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1915
                         let q1917 := RankCircuits.Cash.Proof.node q326 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q621) q1916)
                         have q1918 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q103
                         have q1919 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1915 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         let q1920 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q621
                         have q1921 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1919 (@RankCircuits.Cash.Proof.azr ℝ q5 q1920)
                         have q1922 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q790 q1921 (@RankCircuits.Cash.Proof.azl ℝ q5 q1920)
                         have q1923 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1918 q143 q619 q101 (@RankCircuits.Cash.Proof.ajs ℝ q5 q1916 q326) q1922
                         have q1924 := @RankCircuits.Cash.L.weaken ℝ _ q100 1 3 rfl (RankCircuits.Cash.L.refute _ _ q356)
                         have q1925 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q621 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q1926 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1915 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q1927 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q621) q1916 q1920 (RankCircuits.Cash.Proof.leaf
                           ⟨0, 1, 0⟩ q1915) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1925 q1926 q234
                         have q1928 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q797 q1927 q234
                         have q1930 := fun (q1914 : RankCircuits.Cash.L.D q1917 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1923 q1924 (RankCircuits.Cash.L.negD _ _ _ q1928 q1914)
                         have q1931 := @RankCircuits.Cash.L.unpackD ℝ q5 q1917 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1930)
                         have q1932 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 160000, 0⟩) (⟨0, 160000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q325) rfl
                         have q1933 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 160000, 0⟩) (⟨160000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q621) rfl
                         have q1934 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 160000, 0⟩) (⟨0, 160000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1915) rfl
                         let q1935 := RankCircuits.Cash.Proof.leaf ⟨160000, 0, 0⟩ q621
                         let q1936 := RankCircuits.Cash.Proof.leaf ⟨0, 160000, 0⟩ q1915
                         have q1937 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1933 q1934 (@RankCircuits.Cash.Proof.aj ℝ q5 q1935 q1936)
                         let q1938 := RankCircuits.Cash.Proof.leaf ⟨0, 160000, 0⟩ q325
                         have q1939 := @RankCircuits.Cash.Proof.aj ℝ q5 q1938 (RankCircuits.Cash.Proof.node q1935 q1936)
                         have q1940 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1932 q1937 q1939
                         let q1942 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q727 q1831) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1275)
                         have q1943 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1830 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q1944 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q252 q1943 q234
                         have q1945 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1275)
                         have q1946 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1944 q1945
                         have q1947 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1827 q205 q1273 q518 (@RankCircuits.Cash.Proof.ajs ℝ q5 q1831 q727) q1946
                         have q1948 := @RankCircuits.Cash.L.weaken ℝ _ q859 1 3 rfl (RankCircuits.Cash.L.refute _ _ q903)
                         have q1950 := fun (q1941 : RankCircuits.Cash.L.D q1942 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1947 q1948 (@RankCircuits.Cash.L.negD ℝ _ q1942 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                           (@RankCircuits.Cash.Proof.both ℝ _ q727 q1831 q255 _ _ _ _ q1371 q1834 q234) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q1275 _ _ (@Eq.refl Bool true)) q234) q1941)
                         have q1951 := @RankCircuits.Cash.L.unpackD ℝ q5 q1942 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1950)
                         have q1952 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1275) rfl
                         have q1953 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q251) rfl
                         have q1954 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1830) rfl
                         have q1955 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1953 q1954 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         let q1956 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q1830
                         let q1957 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q251) q1956
                         let q1958 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q1275
                         have q1959 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1955 q1952 (@RankCircuits.Cash.Proof.aj ℝ q5 q1957 q1958)
                         let q1960 := RankCircuits.Cash.Proof.node q1935 q1958
                         have q1961 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1935 q1958) (@RankCircuits.Cash.Proof.aj ℝ q5 q1957 q1960)
                         let q1962 := RankCircuits.Cash.Proof.node q1957 q1960
                         have q1963 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1961 (@RankCircuits.Cash.Proof.aj ℝ q5 q1962 q1936)
                         have q1964 := @RankCircuits.Cash.Proof.aj ℝ q5 q1938 (RankCircuits.Cash.Proof.node q1962 q1936)
                         have q1965 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1963 q1964
                         have q1966 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1931 q1940) (RankCircuits.Cash.Proof.heqMul _ _ _ q1951 q1959) q1965
                         let q1968 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q185) 1 RankCircuits.Cash.Proof.eps
                         let q1969 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q188) 1 RankCircuits.Cash.Proof.eps
                         let q1970 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1969
                         let q1971 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q727 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1968)) q1970
                         have q1972 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q188
                         have q1973 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q185
                         have q1974 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1969 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         let q1975 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1968
                         have q1976 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q252 (@RankCircuits.Cash.Proof.azl ℝ q5 q1975)
                         have q1977 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1976 q1974 (@RankCircuits.Cash.Proof.azr ℝ q5 q1975)
                         have q1978 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1972 q205 q1973 q186 (@RankCircuits.Cash.Proof.ajs ℝ q5 q1970 q727) q1977
                         have q1979 := @RankCircuits.Cash.L.weaken ℝ _ q185 1 3 rfl (RankCircuits.Cash.L.refute _ _ q271)
                         have q1980 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1969 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q1981 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1968 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q1982 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1371 q1981 q234
                         have q1983 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1982 q1980 q234
                         have q1985 := fun (q1967 : RankCircuits.Cash.L.D q1971 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1978 q1979 (RankCircuits.Cash.L.negD _ _ _ q1983 q1967)
                         have q1986 := @RankCircuits.Cash.L.unpackD ℝ q5 q1971 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1985)
                         have q1987 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 51200000000, 0⟩) (⟨0, 51200000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1969) rfl
                         have q1988 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 51200000000, 0⟩) (⟨0, 51200000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q251) rfl
                         have q1989 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 51200000000, 0⟩) (⟨51200000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1968) rfl
                         have q1990 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1988 q1989 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         let q1991 := RankCircuits.Cash.Proof.leaf ⟨51200000000, 0, 0⟩ q1968
                         let q1992 := RankCircuits.Cash.Proof.leaf ⟨0, 51200000000, 0⟩ q1969
                         have q1993 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 51200000000, 0⟩ q251) q1991) q1992
                         have q1994 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1990 q1987 q1993
                         have q1995 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q251 (⟨128, 0, 0⟩) (⟨0, 51200000000, 0⟩) (⟨0, 51199999872, 0⟩) rfl
                         let q1996 := RankCircuits.Cash.Proof.leaf ⟨0, 51199999872, 0⟩ q251
                         have q1997 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1995 (@RankCircuits.Cash.Proof.aj ℝ q5 q1996 q1956)
                         let q1998 := RankCircuits.Cash.Proof.node q1996 q1956
                         let q1999 := RankCircuits.Cash.Proof.node q1960 q1991
                         have q2000 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1997 (@RankCircuits.Cash.Proof.aj ℝ q5 q1960 q1991) (@RankCircuits.Cash.Proof.aj ℝ q5 q1998 q1999)
                         let q2001 := RankCircuits.Cash.Proof.node q1998 q1999
                         let q2002 := RankCircuits.Cash.Proof.node q1992 q1936
                         have q2003 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2000 (@RankCircuits.Cash.Proof.ajs ℝ q5 q1936 q1992) (@RankCircuits.Cash.Proof.aj ℝ q5 q2001 q2002)
                         have q2004 := @RankCircuits.Cash.Proof.aj ℝ q5 q1938 (RankCircuits.Cash.Proof.node q2001 q2002)
                         have q2005 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2003 q2004
                         have q2006 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1966 (RankCircuits.Cash.Proof.heqMul _ _ _ q1986 q1994) q2005
                         have q2007 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q624 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2008 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q624 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2009 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1389)
                         have q2010 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2008 q2009
                         have q2011 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q620 q1388 q94 q2007 q2010
                         have q2012 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1389 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q2013 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q624) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1389) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q624)
                           (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1389) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2008 q2012 q234
                         have q2014 := RankCircuits.Cash.L.negD _ _ 4 q2013 (RankCircuits.Cash.L.packD _ _ q2011)
                         have q2015 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q624) rfl
                         have q2016 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1389) rfl
                         let q2017 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1389
                         have q2018 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2015 q2016 (@RankCircuits.Cash.Proof.aj ℝ q5 q625 q2017)
                         have q2019 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q2018 q2014
                         have q2020 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q625 q2017) RankCircuits.Cash.Proof.Kind.eq q2019
                         have q2021 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 80000, 0⟩) (⟨0, 80000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q624) rfl
                         have q2022 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 80000, 0⟩) (⟨40000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1389) rfl
                         let q2023 := RankCircuits.Cash.Proof.leaf ⟨0, 80000, 0⟩ q624
                         let q2024 := RankCircuits.Cash.Proof.leaf ⟨40000, 0, 0⟩ q1389
                         have q2025 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2021 q2022 (@RankCircuits.Cash.Proof.aj ℝ q5 q2023 q2024)
                         have q2026 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q63
                         let q2027 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q63) 1 RankCircuits.Cash.Proof.eps
                         have q2028 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2027 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2029 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2027 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2030 := @RankCircuits.Cash.Proof.left1 ℝ _ q641 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2027) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2027) RankCircuits.Cash.Proof.z q641 q2029
                           (@RankCircuits.Cash.Proof.azr ℝ q5 q641)
                         have q2031 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2026 q639 q61 q2028 q2030
                         have q2032 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2031)
                         have q2033 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q637) rfl
                         have q2034 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨512, 0, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2027) (@Eq.refl Bool true)
                         let q2035 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q637
                         let q2036 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q2027
                         have q2037 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2033 q2034 (@RankCircuits.Cash.Proof.aj ℝ q5 q2035 q2036)
                         have q2038 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2020 q2025) (RankCircuits.Cash.Proof.heqMul _ _ _ q2032 q2037) (@RankCircuits.Cash.Proof.left1 ℝ _ q2023 q2024 _ _ _
                           (@RankCircuits.Cash.Proof.right0 ℝ _ q2035 q2036 q2024 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2024 q2035) (@RankCircuits.Cash.Proof.aj ℝ _ _ q2036)) (@RankCircuits.Cash.Proof.aj ℝ _ q2023 _))
                         have q2039 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q679 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2040 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q679 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2041 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1030)
                         have q2042 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2040 q2041
                         have q2043 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q676 q1029 q136 q2039 q2042
                         have q2044 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1030 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q2045 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q679) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1030) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q679)
                           (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1030) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2040 q2044 q234
                         have q2046 := RankCircuits.Cash.L.negD _ _ 4 q2045 (RankCircuits.Cash.L.packD _ _ q2043)
                         have q2047 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q679) rfl
                         have q2048 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1030) rfl
                         let q2049 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1030
                         have q2050 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2047 q2048 (@RankCircuits.Cash.Proof.aj ℝ q5 q680 q2049)
                         have q2051 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q2050 q2046
                         have q2052 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q680 q2049) RankCircuits.Cash.Proof.Kind.eq q2051
                         have q2053 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40960000, 0⟩) (⟨0, 40960000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q679) rfl
                         have q2054 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 40960000, 0⟩) (⟨20480000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1030) rfl
                         let q2055 := RankCircuits.Cash.Proof.leaf ⟨0, 40960000, 0⟩ q679
                         let q2056 := RankCircuits.Cash.Proof.leaf ⟨20480000, 0, 0⟩ q1030
                         have q2057 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2053 q2054 (@RankCircuits.Cash.Proof.aj ℝ q5 q2055 q2056)
                         have q2058 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q2038 (RankCircuits.Cash.Proof.heqMul _ _ _ q2052 q2057) (@RankCircuits.Cash.Proof.both ℝ _ q2023 _ q2055 q2056 _ _ _
                           (@RankCircuits.Cash.Proof.aj ℝ _ q2023 q2055) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q2036 q2056 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q2056) (@RankCircuits.Cash.Proof.aj ℝ _ _ q2036))
                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         have q2059 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q34
                         have q2060 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q30
                         let q2061 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q34) 1 RankCircuits.Cash.Proof.eps
                         have q2062 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2061 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2063 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2061 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q2064 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q30) 1 RankCircuits.Cash.Proof.eps
                         let q2065 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2064
                         have q2066 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2063 (@RankCircuits.Cash.Proof.azr ℝ q5 q2065)
                         have q2067 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2059 q2060 q32 q2062 q2066
                         have q2068 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2067)
                         have q2069 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2064) (@Eq.refl Bool true)
                         have q2070 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2061) (@Eq.refl Bool true)
                         let q2071 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q2064
                         let q2072 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q2061
                         have q2073 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2069 q2070 (@RankCircuits.Cash.Proof.aj ℝ q5 q2071 q2072)
                         let q2075 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q117) 1 RankCircuits.Cash.Proof.eps
                         let q2076 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q120) 1 RankCircuits.Cash.Proof.eps
                         let q2077 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2076
                         let q2078 := RankCircuits.Cash.Proof.node q326 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2075) q2077)
                         have q2079 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q120
                         have q2080 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q117
                         have q2081 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2076 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         let q2082 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2075
                         have q2083 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2081 (@RankCircuits.Cash.Proof.azr ℝ q5 q2082)
                         have q2084 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q790 q2083 (@RankCircuits.Cash.Proof.azl ℝ q5 q2082)
                         have q2085 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q2079 q143 q2080 q118 (@RankCircuits.Cash.Proof.ajs ℝ q5 q2077 q326) q2084
                         have q2086 := @RankCircuits.Cash.L.weaken ℝ _ q117 1 3 rfl (RankCircuits.Cash.L.refute _ _ q346)
                         have q2087 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2075 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q2088 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2076 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q2089 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2087 q2088 q234
                         have q2090 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q797 q2089 q234
                         have q2092 := fun (q2074 : RankCircuits.Cash.L.D q2078 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2085 q2086 (RankCircuits.Cash.L.negD _ _ _ q2090 q2074)
                         have q2093 := @RankCircuits.Cash.L.unpackD ℝ q5 q2078 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2092)
                         have q2094 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2560000, 0⟩) (⟨0, 2560000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q325) rfl
                         have q2095 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2560000, 0⟩) (⟨2560000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2075) rfl
                         have q2096 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2560000, 0⟩) (⟨0, 2560000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2076) rfl
                         have q2097 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2095 q2096 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         let q2098 := RankCircuits.Cash.Proof.leaf ⟨0, 2560000, 0⟩ q325
                         let q2099 := RankCircuits.Cash.Proof.leaf ⟨2560000, 0, 0⟩ q2075
                         let q2100 := RankCircuits.Cash.Proof.leaf ⟨0, 2560000, 0⟩ q2076
                         have q2101 := @RankCircuits.Cash.Proof.aj ℝ q5 q2098 (RankCircuits.Cash.Proof.node q2099 q2100)
                         have q2102 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2094 q2097 q2101
                         have q2103 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2068 q2073) (RankCircuits.Cash.Proof.heqMul _ _ _ q2093 q2102) (@RankCircuits.Cash.Proof.right1 ℝ _ q2098 _ _ _ _
                           (@RankCircuits.Cash.Proof.both ℝ _ q2071 q2072 q2099 q2100 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2071 q2099) (@RankCircuits.Cash.Proof.aj ℝ _ q2072 q2100) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                           (@RankCircuits.Cash.Proof.aj ℝ _ q2098 _))
                         let q2104 := RankCircuits.Cash.Proof.node q2023 q2055
                         let q2105 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q2024 q2035) q2056
                         let q2106 := RankCircuits.Cash.Proof.node q2071 q2099
                         let q2107 := RankCircuits.Cash.Proof.node q2036 q2100
                         have q2108 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2036 q2100) (@RankCircuits.Cash.Proof.aj ℝ q5 q2072 q2107)
                         let q2109 := RankCircuits.Cash.Proof.node q2105 q2106
                         let q2110 := RankCircuits.Cash.Proof.node q2072 q2107
                         have q2111 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2105 q2106) q2108 (@RankCircuits.Cash.Proof.aj ℝ q5 q2109 q2110)
                         have q2112 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2104 q2098) (RankCircuits.Cash.Proof.node q2109 q2110)
                         have q2113 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2104 q2098) q2111 q2112
                         have q2114 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q2058 q2103 q2113
                         have q2115 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q197
                         let q2116 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q197) 1 RankCircuits.Cash.Proof.eps
                         have q2117 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2116 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2118 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2116 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2119 := @RankCircuits.Cash.Proof.left1 ℝ _ q726 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2116) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2116) RankCircuits.Cash.Proof.z q726 q2118
                           (@RankCircuits.Cash.Proof.azr ℝ q5 q726)
                         have q2120 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2115 q724 q195 q2117 q2119
                         have q2121 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2120)
                         have q2122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨102400000000, 0, 0⟩) (⟨102400000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q722) rfl
                         have q2123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨102400000000, 0, 0⟩) (⟨0, 204800000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2116) (@Eq.refl Bool true)
                         let q2124 := RankCircuits.Cash.Proof.leaf ⟨102400000000, 0, 0⟩ q722
                         let q2125 := RankCircuits.Cash.Proof.leaf ⟨0, 204800000000, 0⟩ q2116
                         have q2126 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2122 q2123 (@RankCircuits.Cash.Proof.aj ℝ q5 q2124 q2125)
                         have q2127 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q66
                         have q2128 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1808 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2129 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1808 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q2130 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q66) 1 RankCircuits.Cash.Proof.eps
                         let q2131 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2130
                         have q2132 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2129 (@RankCircuits.Cash.Proof.azl ℝ q5 q2131)
                         have q2133 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1805 q2127 q67 q2128 q2132
                         have q2134 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2130 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q2135 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2129 q2134 q234
                         have q2136 := RankCircuits.Cash.L.negD _ _ 4 q2135 (RankCircuits.Cash.L.packD _ _ q2133)
                         have q2137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1808) rfl
                         have q2138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2130) rfl
                         have q2139 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2137 q2138 (@RankCircuits.Cash.Proof.aj ℝ _ q1809 _)
                         have q2140 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q2139 q2136
                         have q2141 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1809 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2130)) RankCircuits.Cash.Proof.Kind.eq q2140
                         have q2142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1808) rfl
                         have q2143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2048, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2130) rfl
                         have q2144 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2142 q2143 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q2145 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2121 q2126) (RankCircuits.Cash.Proof.heqMul _ _ _ q2141 q2144) (@RankCircuits.Cash.Proof.left0 ℝ _ q2124 q2125 _ _ _
                           (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q2124 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2124 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q2125))
                         have q2146 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                         have q2147 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                         have q2148 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q2149 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2147 q2148
                         have q2150 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q209 q2149)
                         have q2151 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                           (⟨0, 1, 0⟩) rfl
                         have q2152 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2147 q2151 q234
                         have q2153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q18 rfl
                         have q2154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q554 rfl
                         have q2155 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2153 q2154 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q2156 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q2146 q2155 (RankCircuits.Cash.L.negD _ _ 1 q2152 q2150)
                         have q2157 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                           (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                         have q2158 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q241 q2157 q234
                         have q2159 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                           (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                           (RankCircuits.Cash.L.negD _ _ _ q2158 q2156)
                         have q2160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4275046522457629864157513961, 0, 4464249⟩) (⟨0, 4275046522457629864157513961, 4464249⟩) q18 rfl
                         have q2161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨4275046522457629864157513961, 0, 4464249⟩) (⟨24670353690006384295800000, 0, 17856⟩) q554 rfl
                         have q2162 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2160 q2161 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q2163 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q2159 q559 q2162
                         let q2164 := RankCircuits.Cash.Proof.node q2124 (RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q2130)
                         have q2165 := @RankCircuits.Cash.Proof.aj ℝ q5 q2164 (RankCircuits.Cash.Proof.leaf ⟨24670353690006384295800000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         let q2166 := RankCircuits.Cash.Proof.leaf ⟨0, 2048, 0⟩ q1808
                         let q2167 := RankCircuits.Cash.Proof.node q2164 (RankCircuits.Cash.Proof.leaf ⟨24670353690006384295800000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q2168 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2165 (@RankCircuits.Cash.Proof.aj ℝ q5 q2166 q2167)
                         let q2169 := RankCircuits.Cash.Proof.node q2166 q2167
                         have q2170 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2168 (@RankCircuits.Cash.Proof.aj ℝ q5 q2169 q2125)
                         have q2171 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 4275046522457629864157513961, 4464249⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q2169 q2125)
                         have q2172 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2170 q2171
                         have q2173 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q2145 q2163 q2172
                         have q2174 := @RankCircuits.Cash.Proof.ajs ℝ q5 q2023 (RankCircuits.Cash.Proof.leaf ⟨0, 4275046522457629864157513961, 4464249⟩ RankCircuits.Cash.Proof.eps)
                         let q2175 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4275046522457629864157513961, 4464249⟩ RankCircuits.Cash.Proof.eps) q2023
                         have q2176 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2174 (@RankCircuits.Cash.Proof.aj ℝ q5 q2175 q2055)
                         let q2177 := RankCircuits.Cash.Proof.node q2175 q2055
                         have q2178 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2176 (@RankCircuits.Cash.Proof.aj ℝ q5 q2177 q2098)
                         let q2179 := RankCircuits.Cash.Proof.node q2109 q2167
                         have q2180 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2109 q2167) (@RankCircuits.Cash.Proof.aj ℝ q5 q2166 q2179)
                         let q2181 := RankCircuits.Cash.Proof.node q2166 q2179
                         let q2182 := RankCircuits.Cash.Proof.node q2125 q2110
                         have q2183 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2180 (@RankCircuits.Cash.Proof.ajs ℝ q5 q2110 q2125) (@RankCircuits.Cash.Proof.aj ℝ q5 q2181 q2182)
                         have q2184 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2177 q2098) (RankCircuits.Cash.Proof.node q2181 q2182)
                         have q2185 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2178 q2183 q2184
                         have q2186 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q2114 q2173 q2185
                         let q2187 := RankCircuits.Cash.Proof.node q2166 q1956
                         have q2188 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1956 q2166) (@RankCircuits.Cash.Proof.aj ℝ q5 q1996 q2187)
                         let q2189 := RankCircuits.Cash.Proof.node q1996 q2187
                         let q2190 := RankCircuits.Cash.Proof.node q1999 q2179
                         have q2191 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2188 (@RankCircuits.Cash.Proof.aj ℝ q5 q1999 q2179) (@RankCircuits.Cash.Proof.aj ℝ q5 q2189 q2190)
                         let q2192 := RankCircuits.Cash.Proof.node q1992 q2125
                         have q2193 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1992 q2125) (@RankCircuits.Cash.Proof.aj ℝ q5 q2192 q2110)
                         let q2194 := RankCircuits.Cash.Proof.node q2192 q2110
                         have q2195 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2193 (@RankCircuits.Cash.Proof.aj ℝ q5 q2194 q1936)
                         let q2196 := RankCircuits.Cash.Proof.node q2189 q2190
                         let q2197 := RankCircuits.Cash.Proof.node q2194 q1936
                         have q2198 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2191 q2195 (@RankCircuits.Cash.Proof.aj ℝ q5 q2196 q2197)
                         have q2199 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q325 (⟨0, 160000, 0⟩) (⟨0, 2560000, 0⟩) (⟨0, 2720000, 0⟩) rfl
                         let q2200 := RankCircuits.Cash.Proof.leaf ⟨0, 2720000, 0⟩ q325
                         have q2201 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2199 (@RankCircuits.Cash.Proof.aj ℝ q5 q2177 q2200)
                         have q2202 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2177 q2200) (RankCircuits.Cash.Proof.node q2196 q2197)
                         have q2203 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2201 q2198 q2202
                         have q2204 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q2006 q2186 q2203
                         let q2205 := RankCircuits.Cash.Proof.node q2200 q1894
                         have q2206 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1894 q2200) (@RankCircuits.Cash.Proof.aj ℝ q5 q2205 q1823)
                         let q2207 := RankCircuits.Cash.Proof.node q2205 q1823
                         have q2208 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2206 (@RankCircuits.Cash.Proof.aj ℝ q5 q1784 q2207)
                         let q2209 := RankCircuits.Cash.Proof.node q1784 q2207
                         have q2210 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2208 (@RankCircuits.Cash.Proof.aj ℝ q5 q2177 q2209)
                         have q2211 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2177 q2209) q1903
                         have q2212 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2210 q2211
                         have q2213 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q251 (⟨999999900000, 0, 0⟩) (⟨0, 51199999872, 0⟩) (⟨948799900128, 0, 0⟩) rfl
                         let q2214 := RankCircuits.Cash.Proof.leaf ⟨948799900128, 0, 0⟩ q251
                         have q2215 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2213 (@RankCircuits.Cash.Proof.aj ℝ q5 q2214 q1786)
                         have q2216 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1808 (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
                         have q2217 := @RankCircuits.Cash.Proof.left1 ℝ _ q1802 q1824 q2166 RankCircuits.Cash.Proof.z q1802 q2216 (@RankCircuits.Cash.Proof.azr ℝ q5 q1802)
                         have q2218 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1830 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
                         have q2219 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q1802 q1824) (RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q1830) q2166 q1956 q1802 RankCircuits.Cash.Proof.z q1802 q2217 q2218
                           (@RankCircuits.Cash.Proof.azr ℝ q5 q1802)
                         let q2220 := RankCircuits.Cash.Proof.node q2214 q1786
                         have q2221 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2215 q2219 (@RankCircuits.Cash.Proof.aj ℝ q5 q2220 q1802)
                         have q2222 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2220 q1802) q1905
                         have q2223 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2221 q2222
                         have q2224 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                           (⟨0, 5999999400000, 0⟩) (⟨24670353690006384295800000, 0, 17856⟩) (⟨24670353582864395010000000, 0, 17856⟩) rfl
                         have q2225 := @RankCircuits.Cash.Proof.aj ℝ q5 q2164 (RankCircuits.Cash.Proof.leaf ⟨24670353582864395010000000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q2226 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2224 q2225
                         let q2227 := RankCircuits.Cash.Proof.node q2164 (RankCircuits.Cash.Proof.leaf ⟨24670353582864395010000000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q2228 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2226 (@RankCircuits.Cash.Proof.aj ℝ q5 q2109 q2227)
                         have q2229 := @RankCircuits.Cash.Proof.aj ℝ q5 q1999 (RankCircuits.Cash.Proof.node q2109 q2227)
                         have q2230 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2228 q2229
                         have q2231 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2223 q2230 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         let q2232 := RankCircuits.Cash.Proof.node q1803 q2072
                         have q2233 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1803 q2072) (@RankCircuits.Cash.Proof.aj ℝ q5 q2232 q2107)
                         let q2234 := RankCircuits.Cash.Proof.node q2232 q2107
                         have q2235 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2233 (@RankCircuits.Cash.Proof.aj ℝ q5 q2192 q2234)
                         have q2236 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2192 q2234) q1936
                         have q2237 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2235 q2236
                         have q2238 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2231 q2237 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q2239 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2212 q2238 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q2240 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q1913 q2204 q2239
                         have q2241 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q720 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2242 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q720 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2243 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q720) q1970 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q720) RankCircuits.Cash.Proof.z q1970 q2242
                           (@RankCircuits.Cash.Proof.azl ℝ q5 q1970)
                         have q2244 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q725 q1972 q189 q2241 q2243
                         have q2245 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2242 q1980 q234
                         have q2246 := RankCircuits.Cash.L.negD _ _ 4 q2245 (RankCircuits.Cash.L.packD _ _ q2244)
                         have q2247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q720) rfl
                         have q2248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1969) rfl
                         let q2249 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1969
                         have q2250 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2247 q2248 (@RankCircuits.Cash.Proof.aj ℝ q5 q721 q2249)
                         have q2251 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q2250 q2246
                         have q2252 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q721 q2249) RankCircuits.Cash.Proof.Kind.eq q2251
                         have q2253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 102400000000, 0⟩) (⟨0, 102400000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q720) rfl
                         have q2254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 102400000000, 0⟩) (⟨51200000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1969) rfl
                         let q2255 := RankCircuits.Cash.Proof.leaf ⟨0, 102400000000, 0⟩ q720
                         let q2256 := RankCircuits.Cash.Proof.leaf ⟨51200000000, 0, 0⟩ q1969
                         have q2257 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2253 q2254 (@RankCircuits.Cash.Proof.aj ℝ q5 q2255 q2256)
                         have q2258 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q873
                         have q2259 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1455 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2260 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1455 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q2261 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q873) 1 RankCircuits.Cash.Proof.eps
                         let q2262 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2261
                         have q2263 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2260 (@RankCircuits.Cash.Proof.azl ℝ q5 q2262)
                         have q2264 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1452 q2258 q502 q2259 q2263
                         have q2265 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2261 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q2266 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2260 q2265 q234
                         have q2267 := RankCircuits.Cash.L.negD _ _ 4 q2266 (RankCircuits.Cash.L.packD _ _ q2264)
                         have q2268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1455) rfl
                         have q2269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2261) rfl
                         have q2270 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2268 q2269 (@RankCircuits.Cash.Proof.aj ℝ _ q1456 _)
                         have q2271 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q2270 q2267
                         have q2272 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1456 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2261)) RankCircuits.Cash.Proof.Kind.eq q2271
                         have q2273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1455) rfl
                         have q2274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4096, 0, 0⟩) (⟨0, 2048, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2261) rfl
                         have q2275 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2273 q2274 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q2276 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1563 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2277 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1563 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2278 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2116)
                         have q2279 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2277 q2278
                         have q2280 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1560 q2115 q198 q2276 q2279
                         have q2281 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2116 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q2282 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1563) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2116) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1563)
                           (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2116) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2277 q2281 q234
                         have q2283 := RankCircuits.Cash.L.negD _ _ 4 q2282 (RankCircuits.Cash.L.packD _ _ q2280)
                         have q2284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1563) rfl
                         have q2285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2116) rfl
                         let q2286 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2116
                         have q2287 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2284 q2285 (@RankCircuits.Cash.Proof.aj ℝ q5 q1564 q2286)
                         have q2288 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q2287 q2283
                         have q2289 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1564 q2286) RankCircuits.Cash.Proof.Kind.eq q2288
                         have q2290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 409600000000, 0⟩) (⟨0, 409600000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1563) rfl
                         have q2291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 409600000000, 0⟩) (⟨204800000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2116) rfl
                         let q2292 := RankCircuits.Cash.Proof.leaf ⟨0, 409600000000, 0⟩ q1563
                         let q2293 := RankCircuits.Cash.Proof.leaf ⟨204800000000, 0, 0⟩ q2116
                         have q2294 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2290 q2291 (@RankCircuits.Cash.Proof.aj ℝ q5 q2292 q2293)
                         have q2295 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2261 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2296 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2261 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2297 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2261) q1528 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2261) RankCircuits.Cash.Proof.z q1528 q2296
                           (@RankCircuits.Cash.Proof.azl ℝ q5 q1528)
                         have q2298 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2258 q1527 q504 q2295 q2297
                         have q2299 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1525 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q2300 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2296 q2299 q234
                         have q2301 := RankCircuits.Cash.L.negD _ _ 4 q2300 (RankCircuits.Cash.L.packD _ _ q2298)
                         have q2302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2261) rfl
                         have q2303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1525) rfl
                         have q2304 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2302 q2303 (@RankCircuits.Cash.Proof.aj ℝ _ q2262 _)
                         have q2305 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q2304 q2301
                         have q2306 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q2262 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1525)) RankCircuits.Cash.Proof.Kind.eq q2305
                         have q2307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2048, 0, 0⟩) (⟨2048, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2261) rfl
                         have q2308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2048, 0, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1525) rfl
                         have q2309 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2307 q2308 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q2310 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2289 q2294) (RankCircuits.Cash.Proof.heqMul _ _ _ q2306 q2309) (@RankCircuits.Cash.Proof.left1 ℝ _ q2292 q2293 _ _ _
                           (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q2293 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2293 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q2292 _))
                         have q2311 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2272 q2275) q2310 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q2292 _ _ _ _
                           (@RankCircuits.Cash.Proof.aj ℝ _ _ q2292) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q2261 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         have q2312 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2252 q2257) q2311 (@RankCircuits.Cash.Proof.both ℝ _ q2255 q2256 _ _ _ _ _
                           (@RankCircuits.Cash.Proof.aj ℝ _ q2255 _) (@RankCircuits.Cash.Proof.aj ℝ _ q2256 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         have q2315 := fun (q2313 : RankCircuits.Cash.L.D q490 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q476 q478 q480 q484 _ _ 6 1 (RankCircuits.Cash.L.refute _ _ q450) (@RankCircuits.Cash.L.topD ℝ _ _) q475
                           (@RankCircuits.Cash.L.negD ℝ _ q490 _ 2 q487 q2313) rfl
                         have q2316 := @RankCircuits.Cash.L.unpackD ℝ q5 q490 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q2315)
                         have q2317 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q2312 q2316 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q490 _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q488 q489 _ _ _
                           (@RankCircuits.Cash.Proof.aj ℝ _ _ q488) (@RankCircuits.Cash.Proof.aj ℝ _ _ q489)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         have q2318 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q114
                         let q2319 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q114) 1 RankCircuits.Cash.Proof.eps
                         have q2320 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2319 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2321 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2319 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2322 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1792)
                         have q2323 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2321 q2322
                         have q2324 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2318 q1790 q112 q2320 q2323
                         have q2325 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2324)
                         have q2326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨640000, 0, 0⟩) (⟨640000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1792) rfl
                         have q2327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨640000, 0, 0⟩) (⟨0, 1280000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2319) (@Eq.refl Bool true)
                         let q2328 := RankCircuits.Cash.Proof.leaf ⟨640000, 0, 0⟩ q1792
                         let q2329 := RankCircuits.Cash.Proof.leaf ⟨0, 1280000, 0⟩ q2319
                         have q2330 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2326 q2327 (@RankCircuits.Cash.Proof.aj ℝ q5 q2328 q2329)
                         have q2331 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q48
                         have q2332 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1764 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2333 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1764 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q2334 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q48) 1 RankCircuits.Cash.Proof.eps
                         let q2335 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2334
                         have q2336 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2333 (@RankCircuits.Cash.Proof.azl ℝ q5 q2335)
                         have q2337 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1766 q2331 q49 q2332 q2336
                         have q2338 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2334 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q2339 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2333 q2338 q234
                         have q2340 := RankCircuits.Cash.L.negD _ _ 4 q2339 (RankCircuits.Cash.L.packD _ _ q2337)
                         have q2341 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1764) rfl
                         have q2342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2334) rfl
                         have q2343 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2341 q2342 (@RankCircuits.Cash.Proof.aj ℝ _ q1769 _)
                         have q2344 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q2343 q2340
                         have q2345 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1769 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2334)) RankCircuits.Cash.Proof.Kind.eq q2344
                         have q2346 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1764) rfl
                         have q2347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 256, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2334) rfl
                         have q2348 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2346 q2347 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q2349 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2325 q2330) (RankCircuits.Cash.Proof.heqMul _ _ _ q2345 q2348) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                           (@RankCircuits.Cash.Proof.left0 ℝ _ q2328 q2329 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2328 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q2329)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         let q2351 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q602 q412) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2061)
                         have q2352 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q601 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q2353 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q601) (RankCircuits.Cash.Proof.leaf
                           ⟨0, 1, 0⟩ q411) q602 q412 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2352 q643 q234
                         have q2354 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2061)
                         have q2355 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2353 q2354
                         have q2356 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q597 q76 q2059 q35 (@RankCircuits.Cash.Proof.aj ℝ q5 q602 q412) q2355
                         have q2357 := @RankCircuits.Cash.L.weaken ℝ _ q34 1 3 rfl (RankCircuits.Cash.L.refute _ _ q442)
                         have q2358 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2061 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q2359 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q601 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q2360 := @RankCircuits.Cash.Proof.both ℝ _ q602 q412 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q601) (RankCircuits.Cash.Proof.leaf
                           ⟨0, 1, 0⟩ q411) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2359 q1774 q234
                         have q2361 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2360 q2358 q234
                         have q2363 := fun (q2350 : RankCircuits.Cash.L.D q2351 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2356 q2357 (RankCircuits.Cash.L.negD _ _ _ q2361 q2350)
                         have q2364 := @RankCircuits.Cash.L.unpackD ℝ q5 q2351 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2363)
                         have q2365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2061) rfl
                         have q2366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q601) rfl
                         have q2367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q411) rfl
                         let q2368 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q601
                         let q2369 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q411
                         have q2370 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2366 q2367 (@RankCircuits.Cash.Proof.aj ℝ q5 q2368 q2369)
                         let q2371 := RankCircuits.Cash.Proof.node q2368 q2369
                         let q2372 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q2061
                         have q2373 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2370 q2365 (@RankCircuits.Cash.Proof.aj ℝ q5 q2371 q2372)
                         let q2374 := RankCircuits.Cash.Proof.node q2328 (RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q2334)
                         let q2375 := RankCircuits.Cash.Proof.node q2374 q2372
                         have q2376 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2374 q2372) (@RankCircuits.Cash.Proof.aj ℝ q5 q2375 q2329)
                         let q2377 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q1764
                         let q2378 := RankCircuits.Cash.Proof.node q2375 q2329
                         have q2379 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2376 (@RankCircuits.Cash.Proof.aj ℝ q5 q2377 q2378)
                         have q2380 := @RankCircuits.Cash.Proof.aj ℝ q5 q2371 (RankCircuits.Cash.Proof.node q2377 q2378)
                         have q2381 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2379 q2380
                         have q2382 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q2349 (RankCircuits.Cash.Proof.heqMul _ _ _ q2364 q2373) q2381
                         let q2384 := RankCircuits.Cash.Proof.node q412 (RankCircuits.Cash.Proof.node q2131 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2027))
                         have q2385 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2130 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q2386 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2027)
                         have q2387 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2385 q2386
                         have q2388 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q643 q2387 q2386
                         have q2389 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q2127 q76 q2026 q64 (@RankCircuits.Cash.Proof.ajs ℝ q5 q2131 q412) q2388
                         have q2390 := @RankCircuits.Cash.L.weaken ℝ _ q63 1 3 rfl (RankCircuits.Cash.L.refute _ _ q424)
                         have q2391 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2027 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q2392 := @RankCircuits.Cash.Proof.both ℝ _ q2131 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2027) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2130) (RankCircuits.Cash.Proof.leaf
                           ⟨1, 0, 0⟩ q2027) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2134 q2391 q234
                         have q2393 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1774 q2392 q234
                         have q2395 := fun (q2383 : RankCircuits.Cash.L.D q2384 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2389 q2390 (RankCircuits.Cash.L.negD _ _ _ q2393 q2383)
                         have q2396 := @RankCircuits.Cash.L.unpackD ℝ q5 q2384 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2395)
                         have q2397 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q411) rfl
                         have q2398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2130) rfl
                         have q2399 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2027) rfl
                         let q2400 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q2130
                         let q2401 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q2027
                         have q2402 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2398 q2399 (@RankCircuits.Cash.Proof.aj ℝ q5 q2400 q2401)
                         have q2403 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q411) (RankCircuits.Cash.Proof.node q2400 q2401)
                         have q2404 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2397 q2402 q2403
                         have q2405 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1574 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2406 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1574 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2407 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1574) q2077 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1574) RankCircuits.Cash.Proof.z q2077 q2406
                           (@RankCircuits.Cash.Proof.azl ℝ q5 q2077)
                         have q2408 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1579 q2079 q121 q2405 q2407
                         have q2409 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2406 q2088 q234
                         have q2410 := RankCircuits.Cash.L.negD _ _ 4 q2409 (RankCircuits.Cash.L.packD _ _ q2408)
                         have q2411 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1574) rfl
                         have q2412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2076) rfl
                         have q2413 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2411 q2412 (@RankCircuits.Cash.Proof.aj ℝ _ q1581 _)
                         have q2414 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q2413 q2410
                         have q2415 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1581 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2076)) RankCircuits.Cash.Proof.Kind.eq q2414
                         have q2416 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5120000, 0⟩) (⟨0, 5120000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1574) rfl
                         have q2417 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 5120000, 0⟩) (⟨2560000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2076) rfl
                         have q2418 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2416 q2417 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q2419 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2396 q2404) (RankCircuits.Cash.Proof.heqMul _ _ _ q2415 q2418) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.left1 ℝ _ q2400 q2401 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2401 _) (@RankCircuits.Cash.Proof.aj ℝ _ q2400 _))
                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         have q2420 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q411 (⟨0, 16, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1040, 0⟩) rfl
                         let q2421 := RankCircuits.Cash.Proof.leaf ⟨0, 1040, 0⟩ q411
                         let q2422 := RankCircuits.Cash.Proof.leaf ⟨0, 5120000, 0⟩ q1574
                         have q2423 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2420 (@RankCircuits.Cash.Proof.aj ℝ q5 q2421 q2422)
                         let q2424 := RankCircuits.Cash.Proof.node q2421 q2422
                         have q2425 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2423 (@RankCircuits.Cash.Proof.aj ℝ q5 q2368 q2424)
                         let q2426 := RankCircuits.Cash.Proof.node q2401 (RankCircuits.Cash.Proof.leaf ⟨2560000, 0, 0⟩ q2076)
                         let q2427 := RankCircuits.Cash.Proof.node q2375 q2426
                         have q2428 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2375 q2426) (@RankCircuits.Cash.Proof.aj ℝ q5 q2427 q2329)
                         let q2429 := RankCircuits.Cash.Proof.node q2377 q2400
                         let q2430 := RankCircuits.Cash.Proof.node q2427 q2329
                         have q2431 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2377 q2400) q2428 (@RankCircuits.Cash.Proof.aj ℝ q5 q2429 q2430)
                         have q2432 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2368 q2424) (RankCircuits.Cash.Proof.node q2429 q2430)
                         have q2433 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2425 q2431 q2432
                         have q2434 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q2382 q2419 q2433
                         let q2435 := RankCircuits.Cash.Proof.leaf ⟨4096, 0, 0⟩ q1455
                         let q2436 := RankCircuits.Cash.Proof.node q2292 q2422
                         have q2437 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2292 q2422) (@RankCircuits.Cash.Proof.aj ℝ q5 q2435 q2436)
                         let q2438 := RankCircuits.Cash.Proof.node q2435 q2436
                         have q2439 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2437 (@RankCircuits.Cash.Proof.aj ℝ q5 q2421 q2438)
                         let q2440 := RankCircuits.Cash.Proof.node q2368 q2255
                         let q2441 := RankCircuits.Cash.Proof.node q2421 q2438
                         have q2442 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q2255 q2368) q2439 (@RankCircuits.Cash.Proof.aj ℝ q5 q2440 q2441)
                         let q2443 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q1525
                         let q2444 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q2256 (RankCircuits.Cash.Proof.node q2293 q2443)) q488
                         let q2445 := RankCircuits.Cash.Proof.node q2444 q2427
                         let q2446 := RankCircuits.Cash.Proof.node q489 q2329
                         have q2447 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2444 q2427) (@RankCircuits.Cash.Proof.aj ℝ q5 q489 q2329) (@RankCircuits.Cash.Proof.aj ℝ q5 q2445 q2446)
                         let q2448 := RankCircuits.Cash.Proof.node q2445 q2446
                         have q2449 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2447 (@RankCircuits.Cash.Proof.aj ℝ q5 q2429 q2448)
                         have q2450 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2440 q2441) (RankCircuits.Cash.Proof.node q2429 q2448)
                         have q2451 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2442 q2449 q2450
                         have q2452 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q2317 q2434 q2451
                         have q2453 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q584 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2454 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q584 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q2455 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q584
                         have q2456 := @RankCircuits.Cash.Proof.left0 ℝ _ q2455 q483 q591 RankCircuits.Cash.Proof.z q483 q2454 (@RankCircuits.Cash.Proof.azl ℝ q5 q483)
                         have q2457 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q580 q476 q20 q2453 q2456
                         have q2458 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q482 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q2459 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2454 q2458 q234
                         have q2460 := RankCircuits.Cash.L.negD _ _ 4 q2459 (RankCircuits.Cash.L.packD _ _ q2457)
                         have q2461 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q584) rfl
                         have q2462 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q482) rfl
                         let q2463 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q482
                         have q2464 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2461 q2462 (@RankCircuits.Cash.Proof.aj ℝ q5 q585 q2463)
                         have q2465 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q2464 q2460
                         have q2466 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q585 q2463) RankCircuits.Cash.Proof.Kind.eq q2465
                         have q2467 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q584) rfl
                         have q2468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q482) rfl
                         have q2469 := @RankCircuits.Cash.Proof.mulL ℝ _ q585 q2463 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q2455 q483 (RankCircuits.Cash.Proof.node q2455 q483) q2467 q2468
                           (@RankCircuits.Cash.Proof.aj ℝ q5 q2455 q483)
                         have q2470 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1240 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2471 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1240 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2472 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1199)
                         have q2473 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2471 q2472
                         have q2474 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1238 q1196 q532 q2470 q2473
                         have q2475 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1199 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q2476 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1240) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1199) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1240)
                           (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1199) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2471 q2475 q234
                         have q2477 := RankCircuits.Cash.L.negD _ _ 4 q2476 (RankCircuits.Cash.L.packD _ _ q2474)
                         have q2478 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1240) rfl
                         have q2479 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1199) rfl
                         let q2480 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1199
                         have q2481 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2478 q2479 (@RankCircuits.Cash.Proof.aj ℝ q5 q1241 q2480)
                         have q2482 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q2481 q2477
                         have q2483 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1241 q2480) RankCircuits.Cash.Proof.Kind.eq q2482
                         have q2484 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1240) rfl
                         have q2485 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1199) rfl
                         let q2486 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q1240
                         let q2487 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q1199
                         have q2488 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2484 q2485 (@RankCircuits.Cash.Proof.aj ℝ q5 q2486 q2487)
                         have q2489 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1795 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2490 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1795 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2491 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1795) q1916 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1795) RankCircuits.Cash.Proof.z q1916 q2490
                           (@RankCircuits.Cash.Proof.azl ℝ q5 q1916)
                         have q2492 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1791 q1918 q105 q2489 q2491
                         have q2493 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2490 q1926 q234
                         have q2494 := RankCircuits.Cash.L.negD _ _ 4 q2493 (RankCircuits.Cash.L.packD _ _ q2492)
                         have q2495 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1795) rfl
                         have q2496 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1915) rfl
                         let q2497 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1915
                         have q2498 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2495 q2496 (@RankCircuits.Cash.Proof.aj ℝ q5 q1796 q2497)
                         have q2499 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q2498 q2494
                         have q2500 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1796 q2497) RankCircuits.Cash.Proof.Kind.eq q2499
                         have q2501 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320000, 0⟩) (⟨0, 320000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1795) rfl
                         have q2502 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 320000, 0⟩) (⟨160000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1915) rfl
                         let q2503 := RankCircuits.Cash.Proof.leaf ⟨0, 320000, 0⟩ q1795
                         let q2504 := RankCircuits.Cash.Proof.leaf ⟨160000, 0, 0⟩ q1915
                         have q2505 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2501 q2502 (@RankCircuits.Cash.Proof.aj ℝ q5 q2503 q2504)
                         let q2507 := RankCircuits.Cash.Proof.node q1564 (RankCircuits.Cash.Proof.node q727 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1547))
                         have q2508 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1563 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q2509 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1547)
                         have q2510 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q252 q2509
                         have q2511 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2508 q2510 q2509
                         have q2512 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1560 q205 q1546 q495 (@RankCircuits.Cash.Proof.aj ℝ q5 q1564 q727) q2511
                         have q2513 := @RankCircuits.Cash.L.weaken ℝ _ q879 1 3 rfl (RankCircuits.Cash.L.refute _ _ q881)
                         have q2514 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1563 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q2515 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1547 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q2516 := @RankCircuits.Cash.Proof.both ℝ _ q727 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1547) q255 (RankCircuits.Cash.Proof.leaf
                           ⟨1, 0, 0⟩ q1547) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1371 q2515 q234
                         have q2517 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2514 q2516 q234
                         have q2519 := fun (q2506 : RankCircuits.Cash.L.D q2507 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2512 q2513 (RankCircuits.Cash.L.negD _ _ _ q2517 q2506)
                         have q2520 := @RankCircuits.Cash.L.unpackD ℝ q5 q2507 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2519)
                         have q2521 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32768, 0, 0⟩) (⟨32768, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1563) rfl
                         have q2522 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32768, 0, 0⟩) (⟨32768, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q251) rfl
                         have q2523 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32768, 0, 0⟩) (⟨0, 32768, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1547) rfl
                         let q2524 := RankCircuits.Cash.Proof.leaf ⟨32768, 0, 0⟩ q251
                         let q2525 := RankCircuits.Cash.Proof.leaf ⟨0, 32768, 0⟩ q1547
                         have q2526 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2522 q2523 (@RankCircuits.Cash.Proof.aj ℝ q5 q2524 q2525)
                         let q2527 := RankCircuits.Cash.Proof.leaf ⟨32768, 0, 0⟩ q1563
                         have q2528 := @RankCircuits.Cash.Proof.aj ℝ q5 q2527 (RankCircuits.Cash.Proof.node q2524 q2525)
                         have q2529 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2521 q2526 q2528
                         have q2530 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2500 q2505) (RankCircuits.Cash.Proof.heqMul _ _ _ q2520 q2529) (@RankCircuits.Cash.Proof.right1 ℝ _ q2527 _ _ _ _
                           (@RankCircuits.Cash.Proof.both ℝ _ q2503 q2504 q2524 q2525 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q2503 q2524) (@RankCircuits.Cash.Proof.aj ℝ _ q2504 q2525) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                           (@RankCircuits.Cash.Proof.aj ℝ _ q2527 _))
                         have q2531 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2483 q2488) q2530 (@RankCircuits.Cash.Proof.both ℝ _ q2486 q2487 q2527 _ _ _ _
                           (@RankCircuits.Cash.Proof.aj ℝ _ q2486 q2527) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q2487 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2487 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         have q2532 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2466 q2469) q2531 (@RankCircuits.Cash.Proof.both ℝ _ q2455 q483 _ _ _ _ _
                           (@RankCircuits.Cash.Proof.aj ℝ _ q2455 _) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q483 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q483 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         have q2533 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2334 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2534 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2334 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2535 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q992)
                         have q2536 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2534 q2535
                         have q2537 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2331 q991 q46 q2533 q2536
                         have q2538 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q992 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q2539 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2334) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q992) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2334)
                           (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q992) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2534 q2538 q234
                         have q2540 := RankCircuits.Cash.L.negD _ _ 4 q2539 (RankCircuits.Cash.L.packD _ _ q2537)
                         have q2541 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2334) rfl
                         have q2542 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q992) rfl
                         let q2543 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q992
                         have q2544 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2541 q2542 (@RankCircuits.Cash.Proof.aj ℝ q5 q2335 q2543)
                         have q2545 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q2544 q2540
                         have q2546 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q2335 q2543) RankCircuits.Cash.Proof.Kind.eq q2545
                         have q2547 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2334) rfl
                         have q2548 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 128, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q992) rfl
                         let q2549 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q2334
                         let q2550 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q992
                         have q2551 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2547 q2548 (@RankCircuits.Cash.Proof.aj ℝ q5 q2549 q2550)
                         have q2552 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2075 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2553 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2075 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2554 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2319)
                         have q2555 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2553 q2554
                         have q2556 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2080 q2318 q115 q2552 q2555
                         have q2557 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2319 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q2558 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2075) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2319) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2075)
                           (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2319) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2553 q2557 q234
                         have q2559 := RankCircuits.Cash.L.negD _ _ 4 q2558 (RankCircuits.Cash.L.packD _ _ q2556)
                         have q2560 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2075) rfl
                         have q2561 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2319) rfl
                         let q2562 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2319
                         have q2563 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2560 q2561 (@RankCircuits.Cash.Proof.aj ℝ q5 q2082 q2562)
                         have q2564 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q2563 q2559
                         have q2565 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q2082 q2562) RankCircuits.Cash.Proof.Kind.eq q2564
                         have q2566 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2560000, 0⟩) (⟨0, 2560000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2075) rfl
                         have q2567 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2560000, 0⟩) (⟨1280000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2319) rfl
                         let q2568 := RankCircuits.Cash.Proof.leaf ⟨0, 2560000, 0⟩ q2075
                         let q2569 := RankCircuits.Cash.Proof.leaf ⟨1280000, 0, 0⟩ q2319
                         have q2570 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2566 q2567 (@RankCircuits.Cash.Proof.aj ℝ q5 q2568 q2569)
                         have q2571 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2064 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2572 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2064 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2573 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q581)
                         have q2574 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2572 q2573
                         have q2575 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2060 q579 q28 q2571 q2574
                         have q2576 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q581 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q2577 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2064) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q581) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2064)
                           (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q581) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2572 q2576 q234
                         have q2578 := RankCircuits.Cash.L.negD _ _ 4 q2577 (RankCircuits.Cash.L.packD _ _ q2575)
                         have q2579 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2064) rfl
                         have q2580 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q581) rfl
                         let q2581 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q581
                         have q2582 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2579 q2580 (@RankCircuits.Cash.Proof.aj ℝ q5 q2065 q2581)
                         have q2583 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q2582 q2578
                         have q2584 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q2065 q2581) RankCircuits.Cash.Proof.Kind.eq q2583
                         have q2585 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2064) rfl
                         have q2586 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q581) rfl
                         let q2587 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q2064
                         let q2588 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q581
                         have q2589 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2585 q2586 (@RankCircuits.Cash.Proof.aj ℝ q5 q2587 q2588)
                         have q2590 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2565 q2570) (RankCircuits.Cash.Proof.heqMul _ _ _ q2584 q2589)
                           (@RankCircuits.Cash.Proof.both ℝ _ q2568 q2569 q2587 q2588 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q2568 q2587) (@RankCircuits.Cash.Proof.aj ℝ _ q2569 q2588) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         have q2591 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2546 q2551) q2590 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                           (@RankCircuits.Cash.Proof.left1 ℝ _ q2549 q2550 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2550 _) (@RankCircuits.Cash.Proof.aj ℝ _ q2549 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         have q2594 := fun (q2592 : RankCircuits.Cash.L.D q405 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q80 q393 q394 q399 _ _ 5 2 (@RankCircuits.Cash.L.topD ℝ q5 q79) (RankCircuits.Cash.L.refute _ _ q364)
                           (RankCircuits.Cash.L.negD _ _ 6 q392 q390) (@RankCircuits.Cash.L.negD ℝ _ q405 _ 1 q402 q2592) rfl
                         have q2595 := RankCircuits.Cash.L.negD _ _ _ q402 (RankCircuits.Cash.L.refute _ _ q2594)
                         have q2596 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q395) q398) RankCircuits.Cash.Proof.Kind.ge q2595
                         have q2597 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q395) rfl
                         have q2598 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q397) rfl
                         have q2599 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2597 q2598 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q2600 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q2596 q1190 q2599
                         have q2601 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q569 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2602 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q569 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2603 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1088)
                         have q2604 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2602 q2603
                         have q2605 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q565 q1086 q171 q2601 q2604
                         have q2606 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1088 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q2607 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q569) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1088) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q569)
                           (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1088) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2602 q2606 q234
                         have q2608 := RankCircuits.Cash.L.negD _ _ 4 q2607 (RankCircuits.Cash.L.packD _ _ q2605)
                         have q2609 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q569) rfl
                         have q2610 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1088) rfl
                         let q2611 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1088
                         have q2612 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2609 q2610 (@RankCircuits.Cash.Proof.aj ℝ q5 q570 q2611)
                         have q2613 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q2612 q2608
                         have q2614 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q570 q2611) RankCircuits.Cash.Proof.Kind.eq q2613
                         have q2615 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 6400000000, 0⟩) (⟨0, 6400000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q569) rfl
                         have q2616 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 6400000000, 0⟩) (⟨3200000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1088) rfl
                         let q2617 := RankCircuits.Cash.Proof.leaf ⟨0, 6400000000, 0⟩ q569
                         let q2618 := RankCircuits.Cash.Proof.leaf ⟨3200000000, 0, 0⟩ q1088
                         have q2619 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2615 q2616 (@RankCircuits.Cash.Proof.aj ℝ q5 q2617 q2618)
                         have q2620 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1968 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2621 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1968 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q2622 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1968) q1011 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1968) RankCircuits.Cash.Proof.z q1011 q2621
                           (@RankCircuits.Cash.Proof.azl ℝ q5 q1011)
                         have q2623 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1973 q1009 q183 q2620 q2622
                         have q2624 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1007 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q2625 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2621 q2624 q234
                         have q2626 := RankCircuits.Cash.L.negD _ _ 4 q2625 (RankCircuits.Cash.L.packD _ _ q2623)
                         have q2627 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1968) rfl
                         have q2628 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1007) rfl
                         have q2629 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2627 q2628 (@RankCircuits.Cash.Proof.aj ℝ _ q1975 _)
                         have q2630 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q697 q2629 q2626
                         have q2631 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1975 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1007)) RankCircuits.Cash.Proof.Kind.eq q2630
                         have q2632 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 51200000000, 0⟩) (⟨0, 51200000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1968) rfl
                         have q2633 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 51200000000, 0⟩) (⟨25600000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1007) rfl
                         have q2634 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2632 q2633 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q2635 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2614 q2619) (RankCircuits.Cash.Proof.heqMul _ _ _ q2631 q2634) (@RankCircuits.Cash.Proof.left1 ℝ _ q2617 q2618 _ _ _
                           (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q2618 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2618 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q2617 _))
                         have q2636 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q2600 q2635 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q2617 _ _ _ _
                           (@RankCircuits.Cash.Proof.ajs ℝ _ _ q2617) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         let q2637 := RankCircuits.Cash.Proof.node q2587 q2568
                         let q2638 := RankCircuits.Cash.Proof.leaf ⟨0, 51200000000, 0⟩ q1968
                         let q2639 := RankCircuits.Cash.Proof.node q2550 (RankCircuits.Cash.Proof.node q2569 q2588)
                         let q2640 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨10000, 0, 0⟩ q397) (RankCircuits.Cash.Proof.node q2618 (RankCircuits.Cash.Proof.leaf ⟨25600000000, 0, 0⟩ q1007))
                         let q2641 := RankCircuits.Cash.Proof.node q2639 q2640
                         have q2642 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2639 q2640) (@RankCircuits.Cash.Proof.aj ℝ q5 q2549 q2641)
                         let q2643 := RankCircuits.Cash.Proof.node q2638 q2637
                         let q2644 := RankCircuits.Cash.Proof.node q2549 q2641
                         have q2645 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q2637 q2638) q2642 (@RankCircuits.Cash.Proof.aj ℝ q5 q2643 q2644)
                         let q2646 := RankCircuits.Cash.Proof.leaf ⟨0, 10000, 0⟩ q395
                         have q2647 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2617 q2646) (RankCircuits.Cash.Proof.node q2643 q2644)
                         have q2648 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2645 q2647
                         have q2649 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q2591 q2636 q2648
                         let q2650 := RankCircuits.Cash.Proof.node q2617 q2455
                         have q2651 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q2455 q2617) (@RankCircuits.Cash.Proof.aj ℝ q5 q2650 q2646)
                         let q2652 := RankCircuits.Cash.Proof.node q2650 q2646
                         let q2653 := RankCircuits.Cash.Proof.node q2486 q2527
                         have q2654 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2651 (@RankCircuits.Cash.Proof.aj ℝ q5 q2652 q2653)
                         let q2655 := RankCircuits.Cash.Proof.node q2524 q2503
                         let q2656 := RankCircuits.Cash.Proof.node q2487 (RankCircuits.Cash.Proof.node q2504 q2525)
                         let q2657 := RankCircuits.Cash.Proof.node q483 q2656
                         let q2658 := RankCircuits.Cash.Proof.node q2657 q2641
                         have q2659 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2657 q2641) (@RankCircuits.Cash.Proof.aj ℝ q5 q2549 q2658)
                         let q2660 := RankCircuits.Cash.Proof.node q2655 q2643
                         let q2661 := RankCircuits.Cash.Proof.node q2549 q2658
                         have q2662 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2655 q2643) q2659 (@RankCircuits.Cash.Proof.aj ℝ q5 q2660 q2661)
                         have q2663 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2652 q2653) (RankCircuits.Cash.Proof.node q2660 q2661)
                         have q2664 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2654 q2662 q2663
                         have q2665 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q2532 q2649 q2664
                         have q2666 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1563 (⟨0, 409600000000, 0⟩) (⟨32768, 0, 0⟩) (⟨0, 409599967232, 0⟩) rfl
                         let q2667 := RankCircuits.Cash.Proof.leaf ⟨0, 409599967232, 0⟩ q1563
                         have q2668 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2666 (@RankCircuits.Cash.Proof.aj ℝ q5 q2667 q2422)
                         let q2669 := RankCircuits.Cash.Proof.node q2667 q2422
                         have q2670 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2668 (@RankCircuits.Cash.Proof.aj ℝ q5 q2435 q2669)
                         let q2671 := RankCircuits.Cash.Proof.node q2421 q2486
                         let q2672 := RankCircuits.Cash.Proof.node q2435 q2669
                         have q2673 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2421 q2486) q2670 (@RankCircuits.Cash.Proof.aj ℝ q5 q2671 q2672)
                         let q2674 := RankCircuits.Cash.Proof.node q2650 q2368
                         let q2675 := RankCircuits.Cash.Proof.node q2255 q2646
                         have q2676 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q2368 q2650) (@RankCircuits.Cash.Proof.aj ℝ q5 q2255 q2646) (@RankCircuits.Cash.Proof.aj ℝ q5 q2674 q2675)
                         have q2677 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2674 q2675) (RankCircuits.Cash.Proof.node q2671 q2672)
                         have q2678 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2676 q2673 q2677
                         have q2679 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2334 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
                         have q2680 := @RankCircuits.Cash.Proof.left1 ℝ _ q2328 (RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q2334) q2549 RankCircuits.Cash.Proof.z q2328 q2679 (@RankCircuits.Cash.Proof.azr ℝ q5 q2328)
                         have q2681 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2680 (@RankCircuits.Cash.Proof.aj ℝ q5 q2328 q2372)
                         let q2682 := RankCircuits.Cash.Proof.node q2328 q2372
                         have q2683 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2681 (@RankCircuits.Cash.Proof.aj ℝ q5 q2682 q2426)
                         let q2684 := RankCircuits.Cash.Proof.node q2682 q2426
                         have q2685 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2683 (@RankCircuits.Cash.Proof.aj ℝ q5 q2444 q2684)
                         have q2686 := @RankCircuits.Cash.Proof.right0 ℝ _ q483 q2656 q489 RankCircuits.Cash.Proof.z q2656 q486 (@RankCircuits.Cash.Proof.azl ℝ q5 q2656)
                         have q2687 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2319 (⟨0, 1280000, 0⟩) (⟨1280000, 0, 0⟩) rfl
                         have q2688 := @RankCircuits.Cash.Proof.right0 ℝ _ q2569 q2588 q2329 RankCircuits.Cash.Proof.z q2588 q2687 (@RankCircuits.Cash.Proof.azl ℝ q5 q2588)
                         let q2689 := RankCircuits.Cash.Proof.node q2550 q2588
                         have q2690 := @RankCircuits.Cash.Proof.right1 ℝ _ q2550 (RankCircuits.Cash.Proof.node q2569 q2588) q2329 q2588 q2689 q2688 (@RankCircuits.Cash.Proof.aj ℝ q5 q2550 q2588)
                         have q2691 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2690 (@RankCircuits.Cash.Proof.aj ℝ q5 q2689 q2640)
                         let q2692 := RankCircuits.Cash.Proof.node q2689 q2640
                         have q2693 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2686 q2691 (@RankCircuits.Cash.Proof.aj ℝ q5 q2656 q2692)
                         have q2694 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2685 q2693 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         let q2695 := RankCircuits.Cash.Proof.node q2524 q2377
                         have q2696 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q2377 q2524) (@RankCircuits.Cash.Proof.aj ℝ q5 q2695 q2503)
                         let q2697 := RankCircuits.Cash.Proof.node q2637 q2400
                         have q2698 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q2400 q2637) (@RankCircuits.Cash.Proof.aj ℝ q5 q2638 q2697)
                         let q2699 := RankCircuits.Cash.Proof.node q2695 q2503
                         let q2700 := RankCircuits.Cash.Proof.node q2638 q2697
                         have q2701 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2696 q2698 (@RankCircuits.Cash.Proof.aj ℝ q5 q2699 q2700)
                         have q2702 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2699 q2700) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q2444 q2684) (RankCircuits.Cash.Proof.node q2656 q2692))
                         have q2703 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2701 q2694 q2702
                         have q2704 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2678 q2703 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q2705 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q2452 q2665 q2704
                         have q2706 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 4275046522457629864157513961, 4464249⟩ RankCircuits.Cash.Proof.eps) q2650
                         let q2707 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4275046522457629864157513961, 4464249⟩ RankCircuits.Cash.Proof.eps) q2650
                         have q2708 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2706 (@RankCircuits.Cash.Proof.aj ℝ q5 q2707 q2368)
                         let q2709 := RankCircuits.Cash.Proof.node q2707 q2368
                         have q2710 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2708 (@RankCircuits.Cash.Proof.aj ℝ q5 q2709 q2023)
                         let q2711 := RankCircuits.Cash.Proof.node q2709 q2023
                         have q2712 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2710 (@RankCircuits.Cash.Proof.aj ℝ q5 q2711 q2055)
                         let q2713 := RankCircuits.Cash.Proof.node q2205 q2646
                         have q2714 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2205 q2646) (@RankCircuits.Cash.Proof.aj ℝ q5 q2713 q1823)
                         let q2715 := RankCircuits.Cash.Proof.node q1784 q2255
                         let q2716 := RankCircuits.Cash.Proof.node q2713 q1823
                         have q2717 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1784 q2255) q2714 (@RankCircuits.Cash.Proof.aj ℝ q5 q2715 q2716)
                         have q2718 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2711 q2055) (RankCircuits.Cash.Proof.node q2715 q2716)
                         have q2719 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2712 q2717 q2718
                         have q2720 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q411 (⟨0, 256, 0⟩) (⟨0, 1040, 0⟩) (⟨0, 1296, 0⟩) rfl
                         let q2721 := RankCircuits.Cash.Proof.leaf ⟨0, 1296, 0⟩ q411
                         have q2722 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2720 (@RankCircuits.Cash.Proof.aj ℝ q5 q2721 q1891)
                         let q2723 := RankCircuits.Cash.Proof.node q2721 q1891
                         have q2724 := @RankCircuits.Cash.Proof.aj ℝ q5 q2723 (RankCircuits.Cash.Proof.leaf ⟨0, 999999900000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q2725 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2722 q2724
                         let q2726 := RankCircuits.Cash.Proof.node q2723 (RankCircuits.Cash.Proof.leaf ⟨0, 999999900000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         let q2727 := RankCircuits.Cash.Proof.node q2486 q1847
                         have q2728 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2725 (@RankCircuits.Cash.Proof.ajs ℝ q5 q1847 q2486) (@RankCircuits.Cash.Proof.aj ℝ q5 q2726 q2727)
                         have q2729 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2726 q2727) q2672
                         have q2730 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2728 q2729
                         have q2731 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2719 q2730 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q2732 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1795 (⟨320000, 0, 0⟩) (⟨0, 320000, 0⟩) rfl
                         have q2733 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q251 (⟨948799900128, 0, 0⟩) (⟨32768, 0, 0⟩) (⟨948799932896, 0, 0⟩) rfl
                         have q2734 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1764 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
                         have q2735 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2733 q2734 (@RankCircuits.Cash.Proof.azr ℝ _ _)
                         let q2736 := RankCircuits.Cash.Proof.leaf ⟨948799932896, 0, 0⟩ q251
                         have q2737 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2735 q2732 (@RankCircuits.Cash.Proof.azr ℝ q5 q2736)
                         have q2738 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2737 (@RankCircuits.Cash.Proof.aj ℝ q5 q2736 q1905)
                         have q2739 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1968 (⟨51200000000, 0, 0⟩) (⟨0, 51200000000, 0⟩) rfl
                         have q2740 := @RankCircuits.Cash.Proof.left1 ℝ _ q1960 q1991 q2638 RankCircuits.Cash.Proof.z q1960 q2739 (@RankCircuits.Cash.Proof.azr ℝ q5 q1960)
                         have q2741 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2064 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                         have q2742 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2075 (⟨2560000, 0, 0⟩) (⟨0, 2560000, 0⟩) rfl
                         have q2743 := @RankCircuits.Cash.Proof.both ℝ _ q2071 q2099 q2587 q2568 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2741 q2742 q234
                         have q2744 := @RankCircuits.Cash.Proof.left1 ℝ _ q2105 q2106 q2637 RankCircuits.Cash.Proof.z q2105 q2743 (@RankCircuits.Cash.Proof.azr ℝ q5 q2105)
                         have q2745 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2130 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
                         have q2746 := @RankCircuits.Cash.Proof.left1 ℝ _ q2124 (RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q2130) q2400 RankCircuits.Cash.Proof.z q2124 q2745 (@RankCircuits.Cash.Proof.azr ℝ q5 q2124)
                         have q2747 := @RankCircuits.Cash.Proof.aj ℝ q5 q2124 (RankCircuits.Cash.Proof.leaf ⟨24670353582864395010000000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q2748 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2746 q2747
                         let q2749 := RankCircuits.Cash.Proof.node q2124 (RankCircuits.Cash.Proof.leaf ⟨24670353582864395010000000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                         have q2750 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2744 q2748 (@RankCircuits.Cash.Proof.aj ℝ q5 q2105 q2749)
                         have q2751 := @RankCircuits.Cash.Proof.aj ℝ q5 q1960 (RankCircuits.Cash.Proof.node q2105 q2749)
                         have q2752 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2740 q2750 q2751
                         have q2753 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2738 q2752 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q2754 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1969 (⟨0, 51200000000, 0⟩) (⟨51200000000, 0, 0⟩) rfl
                         have q2755 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2116 (⟨0, 204800000000, 0⟩) (⟨204800000000, 0, 0⟩) rfl
                         have q2756 := @RankCircuits.Cash.Proof.right0 ℝ _ q2293 q2443 q2125 RankCircuits.Cash.Proof.z q2443 q2755 (@RankCircuits.Cash.Proof.azl ℝ q5 q2443)
                         have q2757 := @RankCircuits.Cash.Proof.both ℝ _ q1992 q2125 q2256 (RankCircuits.Cash.Proof.node q2293 q2443) RankCircuits.Cash.Proof.z q2443 q2443 q2754 q2756 (@RankCircuits.Cash.Proof.azl ℝ q5 q2443)
                         have q2758 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2757 (@RankCircuits.Cash.Proof.aj ℝ q5 q2443 q488)
                         have q2759 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1792 (⟨0, 640000, 0⟩) (⟨640000, 0, 0⟩) rfl
                         have q2760 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2061 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                         have q2761 := @RankCircuits.Cash.Proof.both ℝ _ q1803 q2072 q2328 q2372 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2759 q2760 q234
                         have q2762 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2027 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
                         have q2763 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2076 (⟨0, 2560000, 0⟩) (⟨2560000, 0, 0⟩) rfl
                         have q2764 := @RankCircuits.Cash.Proof.both ℝ _ q2036 q2100 q2401 (RankCircuits.Cash.Proof.leaf ⟨2560000, 0, 0⟩ q2076) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2762 q2763 q234
                         have q2765 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2761 q2764 q234
                         have q2766 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.node q2443 q488)
                         have q2767 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2758 q2765 q2766
                         have q2768 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1915 (⟨0, 160000, 0⟩) (⟨160000, 0, 0⟩) rfl
                         have q2769 := @RankCircuits.Cash.Proof.right0 ℝ _ q2504 q2525 q1936 RankCircuits.Cash.Proof.z q2525 q2768 (@RankCircuits.Cash.Proof.azl ℝ q5 q2525)
                         have q2770 := @RankCircuits.Cash.Proof.right1 ℝ _ q2487 (RankCircuits.Cash.Proof.node q2504 q2525) q1936 q2525 (RankCircuits.Cash.Proof.node q2487 q2525) q2769 (@RankCircuits.Cash.Proof.aj ℝ q5 q2487 q2525)
                         have q2771 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2487 q2525) q2692
                         have q2772 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2770 q2771
                         have q2773 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2767 q2772 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q2774 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2753 q2773 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q2775 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2731 q2774 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q2776 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q2240 q2705 q2775
                         have q2777 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q601 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                         have q2778 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨4275046522457629864157513961, 0, 4464249⟩) (⟨0, 4275046522457629864157513961, 4464249⟩) rfl
                         have q2779 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q569 (⟨6400000000, 0, 0⟩) (⟨0, 6400000000, 0⟩) rfl
                         have q2780 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q584 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                         have q2781 := @RankCircuits.Cash.Proof.both ℝ _ q576 q591 q2617 q2455 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2779 q2780 q234
                         have q2782 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨4275046522457629864157513961, 0, 4464249⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q576 q591)
                           (RankCircuits.Cash.Proof.leaf ⟨0, 4275046522457629864157513961, 4464249⟩ RankCircuits.Cash.Proof.eps) q2650 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2778 q2781 q234
                         have q2783 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2782 q2777 q234
                         have q2784 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q624 (⟨80000, 0, 0⟩) (⟨0, 80000, 0⟩) rfl
                         have q2785 := @RankCircuits.Cash.Proof.both ℝ _ q612 q631 q2709 q2023 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2783 q2784 q234
                         have q2786 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q679 (⟨40960000, 0, 0⟩) (⟨0, 40960000, 0⟩) rfl
                         have q2787 := @RankCircuits.Cash.Proof.both ℝ _ q1144 q686 q2711 q2055 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2785 q2786 q234
                         have q2788 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q701 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
                         have q2789 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q720 (⟨102400000000, 0, 0⟩) (⟨0, 102400000000, 0⟩) rfl
                         have q2790 := @RankCircuits.Cash.Proof.both ℝ _ q717 q742 q1784 q2255 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2788 q2789 q234
                         have q2791 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q325 (⟨2720000, 0, 0⟩) (⟨0, 2720000, 0⟩) rfl
                         have q2792 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q783 (⟨10240000, 0, 0⟩) (⟨0, 10240000, 0⟩) rfl
                         have q2793 := @RankCircuits.Cash.Proof.both ℝ _ q1671 q808 q2200 q1894 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2791 q2792 q234
                         have q2794 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q395 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
                         have q2795 := @RankCircuits.Cash.Proof.both ℝ _ q1673 q830 q2205 q2646 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2793 q2794 q234
                         have q2796 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q949 (⟨4096, 0, 0⟩) (⟨0, 4096, 0⟩) rfl
                         have q2797 := @RankCircuits.Cash.Proof.both ℝ _ q1675 q956 q2713 q1823 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2795 q2796 q234
                         have q2798 := @RankCircuits.Cash.Proof.both ℝ _ q1681 q1677 q2715 q2716 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2790 q2797 q234
                         have q2799 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2787 q2798 q234
                         have q2800 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1240 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                         have q2801 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1300 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                         have q2802 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2800 q2801 q234
                         have q2803 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q411 (⟨1296, 0, 0⟩) (⟨0, 1296, 0⟩) rfl
                         have q2804 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1202 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                         have q2805 := @RankCircuits.Cash.Proof.both ℝ _ q1694 q1209 q2721 q1891 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2803 q2804 q234
                         have q2806 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                           (⟨999999900000, 0, 0⟩) (⟨0, 999999900000, 0⟩) rfl
                         have q2807 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2805 q2806 q234
                         have q2808 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2807 q2802 q234
                         have q2809 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1455 (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) rfl
                         have q2810 := @RankCircuits.Cash.Proof.left1 ℝ _ q1432 q1471 q2435 RankCircuits.Cash.Proof.z q1432 q2809 (@RankCircuits.Cash.Proof.azr ℝ q5 q1432)
                         have q2811 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1563 (⟨409599967232, 0, 0⟩) (⟨0, 409599967232, 0⟩) rfl
                         have q2812 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1574 (⟨5120000, 0, 0⟩) (⟨0, 5120000, 0⟩) rfl
                         have q2813 := @RankCircuits.Cash.Proof.both ℝ _ q1570 q1597 q2667 q2422 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2811 q2812 q234
                         have q2814 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q1432 q1471) q1604 q2435 q2669 q1432 RankCircuits.Cash.Proof.z q1432 q2810 q2813 (@RankCircuits.Cash.Proof.azr ℝ q5 q1432)
                         have q2815 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2808 q2814 (@RankCircuits.Cash.Proof.azl ℝ q5 q1432)
                         have q2816 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2799 q2815 (@RankCircuits.Cash.Proof.azl ℝ q5 q1432)
                         have q2817 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q251 (⟨0, 948799932896, 0⟩) (⟨948799932896, 0, 0⟩) rfl
                         have q2818 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1575 (⟨0, 5120000, 0⟩) (⟨5120000, 0, 0⟩) rfl
                         have q2819 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1422 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                         have q2820 := @RankCircuits.Cash.Proof.both ℝ _ q1599 q1426 (RankCircuits.Cash.Proof.leaf ⟨5120000, 0, 0⟩ q1575) q1425 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2818 q2819 q234
                         have q2821 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2817 q2820 q234
                         have q2822 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q621 (⟨0, 160000, 0⟩) (⟨160000, 0, 0⟩) rfl
                         have q2823 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1275 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
                         have q2824 := @RankCircuits.Cash.Proof.both ℝ _ q632 q1286 q1935 q1958 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2822 q2823 q234
                         have q2825 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1389 (⟨0, 40000, 0⟩) (⟨40000, 0, 0⟩) rfl
                         have q2826 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q637 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
                         have q2827 := @RankCircuits.Cash.Proof.both ℝ _ q1399 q657 q2024 q2035 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2825 q2826 q234
                         have q2828 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1030 (⟨0, 20480000, 0⟩) (⟨20480000, 0, 0⟩) rfl
                         have q2829 := @RankCircuits.Cash.Proof.both ℝ _ q1721 q1039 (RankCircuits.Cash.Proof.node q2024 q2035) q2056 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2827 q2828 q234
                         have q2830 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q722 (⟨0, 102400000000, 0⟩) (⟨102400000000, 0, 0⟩) rfl
                         have q2831 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                           (⟨0, 24670353582864395010000000, 17856⟩) (⟨24670353582864395010000000, 0, 17856⟩) rfl
                         have q2832 := @RankCircuits.Cash.Proof.both ℝ _ q740 (RankCircuits.Cash.Proof.leaf ⟨0, 24670353582864395010000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q2124 (RankCircuits.Cash.Proof.leaf ⟨24670353582864395010000000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                           (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2830 q2831 q234
                         have q2833 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2829 q2832 q234
                         have q2834 := @RankCircuits.Cash.Proof.both ℝ _ q1729 q1730 q1960 (RankCircuits.Cash.Proof.node q2105 q2749) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2824 q2833 q234
                         have q2835 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q1733 q1626) (RankCircuits.Cash.Proof.node q1729 q1730) (RankCircuits.Cash.Proof.node q2736 q1905) (RankCircuits.Cash.Proof.node q1960
                           (RankCircuits.Cash.Proof.node q2105 q2749)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2821 q2834 q234
                         have q2836 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1525 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
                         have q2837 := @RankCircuits.Cash.Proof.right0 ℝ _ q2443 q488 q1542 RankCircuits.Cash.Proof.z q488 q2836 (@RankCircuits.Cash.Proof.azl ℝ q5 q488)
                         have q2838 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1199 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                         have q2839 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1547 (⟨32768, 0, 0⟩) (⟨0, 32768, 0⟩) rfl
                         have q2840 := @RankCircuits.Cash.Proof.both ℝ _ q1210 q1557 q2487 q2525 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2838 q2839 q234
                         have q2841 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q992 (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
                         have q2842 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q581 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                         have q2843 := @RankCircuits.Cash.Proof.both ℝ _ q1002 q592 q2550 q2588 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2841 q2842 q234
                         have q2844 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q397 (⟨0, 10000, 0⟩) (⟨10000, 0, 0⟩) rfl
                         have q2845 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1088 (⟨0, 3200000000, 0⟩) (⟨3200000000, 0, 0⟩) rfl
                         have q2846 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1007 (⟨0, 25600000000, 0⟩) (⟨25600000000, 0, 0⟩) rfl
                         have q2847 := @RankCircuits.Cash.Proof.both ℝ _ q1099 q1025 q2618 (RankCircuits.Cash.Proof.leaf
                           ⟨25600000000, 0, 0⟩ q1007) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2845 q2846 q234
                         have q2848 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2844 q2847 q234
                         have q2849 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2843 q2848 q234
                         have q2850 := @RankCircuits.Cash.Proof.both ℝ _ q1661 q1739 (RankCircuits.Cash.Proof.node q2487 q2525) q2692 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2840 q2849 q234
                         have q2851 := @RankCircuits.Cash.Proof.both ℝ _ q1542 (RankCircuits.Cash.Proof.node q1661 q1739) (RankCircuits.Cash.Proof.node q2443 q488) (RankCircuits.Cash.Proof.node
                           (RankCircuits.Cash.Proof.node q2487 q2525) q2692) q488 RankCircuits.Cash.Proof.z q488 q2837 q2850 (@RankCircuits.Cash.Proof.azr ℝ q5 q488)
                         have q2852 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2835 q2851 (@RankCircuits.Cash.Proof.azl ℝ q5 q488)
                         have q2853 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2816 q2852 (@RankCircuits.Cash.Proof.aj ℝ q5 q1432 q488)
                         have q2854 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1745 q2776 q2853
                         have q2856 := fun (q1 : (¬q2 ^ 100000 ≤ q3 :)) => have q544 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q543 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q546 := (fun
                           (q4 : RankCircuits.Cash.L.D q10 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q11 (@RankCircuits.Cash.L.linkGiven ℝ _ _ q3 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)
                           (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ q6 _ _ _ q6 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q6))
                           (@RankCircuits.Cash.Proof.left1 ℝ _ q8 _ _ _ q8 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q8)) _ _ 1 _ (@RankCircuits.Cash.L.topD ℝ q5 q6)
                           (RankCircuits.Cash.L.refute _ _ q493) (RankCircuits.Cash.L.packD _ _ q544) q4 rfl :); have q547 := (@RankCircuits.Cash.L.unpackD ℝ q5 q10 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q546) :);
                           have q2855 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q547 q2854 (@RankCircuits.Cash.Proof.both ℝ _ q8 _ q1432 q488 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q7 _ _
                           (@Eq.refl Bool true)) q481 q234) :); (RankCircuits.Cash.Proof.hfalse q2855 :)
                         exact Classical.byContradiction q2856),
    d.s_z,d.z_M,d.M_eps',d.eps_pos⟩

theorem pay :
    1000000 ≤ d.I.L ∧
    d.I.L^32 ≤ d.I.G ∧ (d.I.G:ℝ)^64 ≤ d.I.M ∧
    (d.I.G:ℝ)^10000 ≤ d.N ∧
    (d.N:ℝ)^10000 ≤ d.n ∧
    (d.n:ℝ) ≤ d.I.H ∧
    (d.I.M:ℝ)^100000 ≤ d.I.H ∧
    d.I.H^10000 ≤ d.s⁻¹ ∧ d.s > 0 :=
  ⟨by (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
       let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       let q5 := RankCircuits.Cash.Proof.pre d.I.L 1 RankCircuits.Cash.Proof.eps
       let q6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5
       let q7 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q6) 1 RankCircuits.Cash.Proof.eps
       let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
       have q9 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q6
       have q10 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
       have q11 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
       have q12 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
       have q13 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
       have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q13 rfl
       have q15 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
         (⟨3, 0, 0⟩) rfl
       have q16 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl)
         (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.epsL ℝ _ _) rfl) (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q10 q11 q12 q14 q15
       have q17 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl
       have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q13 rfl
       have q19 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
         (⟨6, 0, 0⟩) rfl
       have q20 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q16 q16 q17 q17 q18 q19
       have q21 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨125, 0, 0⟩) rfl
       have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨125, 0, 0⟩) (⟨125, 0, 0⟩) (⟨15625, 0, 0⟩) q13 rfl
       have q23 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
         (⟨6, 0, 0⟩) rfl
       have q24 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)
       have q25 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨25, 0, 0⟩) rfl
       have q26 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl
       have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨5, 0, 0⟩) (⟨125, 0, 0⟩) q13 rfl
       have q28 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
         (⟨3, 0, 0⟩) rfl
       have q29 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl)
         (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q13 rfl) (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q24 q25 q26 q27 q28
       have q30 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q29 q29 q21 q21 q22 q23
       have q31 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨64, 0, 0⟩) rfl
       have q32 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨15625, 0, 0⟩) rfl
       have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q13 rfl
       have q34 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q20 q30 q31 q32 q33 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
       have q36 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q35 (@RankCircuits.Cash.Proof.azl ℝ q4 q6)
       let q39 : ℝ := Nat.cast d.I.l
       let q40 := RankCircuits.Cash.Proof.pre q39 32 RankCircuits.Cash.Proof.eps
       let q41 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q40
       have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q39 _ _ _ 16 16 q13) rfl
       let q44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 16 RankCircuits.Cash.Proof.eps)
       have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q39 _ _ _ 8 8 q13) rfl
       let q47 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 8 RankCircuits.Cash.Proof.eps)
       have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q39 _ _ _ 4 4 q13) rfl
       let q50 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 4 RankCircuits.Cash.Proof.eps)
       have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q39 _ _ _ 2 2 q13) rfl
       let q53 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 2 RankCircuits.Cash.Proof.eps)
       have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q39 _ _ _ 1 1 q13) rfl
       let q56 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 1 RankCircuits.Cash.Proof.eps)
       have q57 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q56
       let q59 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast d.I.J) 1 RankCircuits.Cash.Proof.eps
       let q60 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q59
       have q61 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q60
       have q62 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q35 (@RankCircuits.Cash.Proof.azl ℝ q4 q60)
       have q63 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
       have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) q13 rfl
       have q65 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
       have q66 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q63 q64 (RankCircuits.Cash.L.packD _ _ q65)
       have q67 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999⟩) rfl
       have q68 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast d.I.J)
       have q69 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 10)
       have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q13 rfl
       have q71 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q69 q70
       have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q13 rfl
       have q73 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q71 (@RankCircuits.Cash.Proof.normNat ℝ q4 10) q72
       have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q13 rfl
       have q75 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q73 q74
       have q76 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 10 6) q75
       have q77 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
       have q78 := @RankCircuits.Cash.Proof.ajs ℝ q4 q60 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps)
       have q79 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q68 (RankCircuits.Cash.Proof.normNeg _ _ _ q76 q77) q78
       have q80 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (10 ^ 6 :) d.I.J (Inv.Scale.large d.I)
       have q81 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q79 q80)
       have q82 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q83 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
       have q84 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q35 q82 q83
       have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q13 rfl
       have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q59) rfl
       have q87 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q85 q86 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q88 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q67 q87 (RankCircuits.Cash.L.negD _ _ 5 q84 q81)
       have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q90 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q59 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
       have q91 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q89 q90 q83
       have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) q13 rfl
       have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q59) rfl
       have q94 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) q60
       have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q93 q94
       have q96 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q63 q95 (RankCircuits.Cash.L.negD _ _ _ q91 q88)
       have q97 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
       have q98 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
       have q99 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q97 q98 q83
       let q100 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q60) 1 RankCircuits.Cash.Proof.eps
       let q101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q100
       have q102 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q99 (@RankCircuits.Cash.Proof.azr ℝ q4 q101)
       let q103 := RankCircuits.Cash.Proof.node q101 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
       have q105 := fun (q58 : RankCircuits.Cash.L.D q60 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q61 q34 q62 q102 _ _ _ _ q58 q66 q96 (@RankCircuits.Cash.L.topD ℝ q4 q103) (@Eq.refl Bool true)
       have q106 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge d.I.J d.I.l (Inv.Scale.J_le d.I)
       have q107 := RankCircuits.Cash.Proof.certify _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q39 _ q56 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q39) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q60 _ q68 q82)
         (@RankCircuits.Cash.Proof.aj ℝ _ q56 _)) q106
       have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q109 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q108 (@RankCircuits.Cash.Proof.azr ℝ q4 q56)
       have q110 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q100 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q111 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q56) 1 RankCircuits.Cash.Proof.eps
       let q112 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q111
       have q113 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q110 (@RankCircuits.Cash.Proof.azr ℝ q4 q112)
       let q114 := RankCircuits.Cash.Proof.node q112 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q100)
       have q116 := fun (q55 : RankCircuits.Cash.L.D q56 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q57 q61 q109 q113 _ _ 5 _ q55 (RankCircuits.Cash.L.refute _ _ q105) (RankCircuits.Cash.L.packD _ _ q107)
         (@RankCircuits.Cash.L.topD ℝ q4 q114) (@Eq.refl Bool true)
       have q118 := fun (q52 : RankCircuits.Cash.L.D q53 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q54 _ _ _ (RankCircuits.Cash.L.refute _ _ q116) (RankCircuits.Cash.L.refute _ _ q116) q52 rfl
       have q120 := fun (q49 : RankCircuits.Cash.L.D q50 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q51 _ _ _ (RankCircuits.Cash.L.refute _ _ q118) (RankCircuits.Cash.L.refute _ _ q118) q49 rfl
       have q122 := fun (q46 : RankCircuits.Cash.L.D q47 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q48 _ _ _ (RankCircuits.Cash.L.refute _ _ q120) (RankCircuits.Cash.L.refute _ _ q120) q46 rfl
       have q124 := fun (q43 : RankCircuits.Cash.L.D q44 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q45 _ _ _ (RankCircuits.Cash.L.refute _ _ q122) (RankCircuits.Cash.L.refute _ _ q122) q43 rfl
       have q126 := fun (q38 : RankCircuits.Cash.L.D q41 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q42 _ _ _ (RankCircuits.Cash.L.refute _ _ q124) (RankCircuits.Cash.L.refute _ _ q124) q38 rfl
       have q127 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q39)
       have q128 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q127 q54
       have q129 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q128 q51
       have q130 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q129 q48
       have q131 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q130 q45
       have q132 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q131 q42
       have q133 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q134 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 d.I.L) (RankCircuits.Cash.Proof.normNeg _ _ _ q132 q133) (@RankCircuits.Cash.Proof.ajs ℝ _ q6 _)
       have q135 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q134 (Inv.Scale.l_le d.I)
       have q136 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q137 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q138 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q136 q137 q83
       have q139 := RankCircuits.Cash.L.negD _ _ 5 q138 (RankCircuits.Cash.L.packD _ _ q135)
       have q140 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q41
       have q141 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q142 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q141 (@RankCircuits.Cash.Proof.azr ℝ q4 q41)
       have q143 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q144 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q41) 1 RankCircuits.Cash.Proof.eps
       let q145 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q144
       have q146 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q143 (@RankCircuits.Cash.Proof.azl ℝ q4 q145)
       have q147 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q148 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q144 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q149 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q147 q148 q83
       let q150 := RankCircuits.Cash.Proof.node q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q144)
       have q151 := RankCircuits.Cash.L.negD _ _ _ q149 (@RankCircuits.Cash.L.topD ℝ q4 q150)
       have q153 := fun (q37 : RankCircuits.Cash.L.D q6 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q140 q9 q142 q146 _ _ 6 7 (RankCircuits.Cash.L.refute _ _ q126) q37 q139 q151 (@Eq.refl Bool true)
       have q154 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
       have q155 := RankCircuits.Cash.L.posScaleD _ _ _ _ q63 q64 q154
       have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q5) rfl
       have q158 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q85 q157 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q160 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
       have q161 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q89 q160 q83
       have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q5) rfl
       have q163 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) q6
       have q164 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q162 q163
       have q168 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q147 q99 q83
       have q171 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
       have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q173 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
       have q174 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q172 q173
       have q175 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q10 q174)
       have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q13 rfl
       have q177 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
       have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q177 rfl
       have q179 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q176 q178 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q180 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q171 q179 q175
       have q181 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
         (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q180
       have q182 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨30922938898351631664489, 0, 1041662499999⟩) rfl
       have q183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30922938898351631664489, 0, 1041662499999⟩) (⟨30922938898351631664489, 0, 1041662499999⟩) q13 rfl
       have q184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨30922938898351631664489, 0, 1041662499999⟩) (⟨0, 3568989599262648, 83332⟩) q177 rfl
       have q185 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q183 q184 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q186 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q181 q182 q185
       have q187 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q53
       have q188 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q50
       let q189 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q53) 1 RankCircuits.Cash.Proof.eps
       have q190 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q189 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
       have q191 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q189 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       let q192 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q50) 1 RankCircuits.Cash.Proof.eps
       let q193 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q192
       have q194 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q191 (@RankCircuits.Cash.Proof.azr ℝ q4 q193)
       have q195 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q187 q188 q51 q190 q194
       have q196 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q195)
       have q197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q192) (@Eq.refl Bool true)
       have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q189) (@Eq.refl Bool true)
       have q199 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q192) (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q189)
       have q200 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q197 q198 q199
       have q203 := fun (q201 : RankCircuits.Cash.L.D q150 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q140 q9 q142 q146 _ _ 6 1 (RankCircuits.Cash.L.refute _ _ q126) (@RankCircuits.Cash.L.topD ℝ q4 q6) q139
         (@RankCircuits.Cash.L.negD ℝ _ q150 _ 2 q149 q201) rfl
       have q204 := @RankCircuits.Cash.L.unpackD ℝ q4 q150 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q203)
       have q205 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q196 q200) q204 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q8 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q8) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have q206 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q47
       have q207 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q44
       let q208 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q47) 1 RankCircuits.Cash.Proof.eps
       have q209 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q208 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
       have q210 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q208 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       let q211 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q44) 1 RankCircuits.Cash.Proof.eps
       let q212 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q211
       have q213 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q210 (@RankCircuits.Cash.Proof.azr ℝ q4 q212)
       have q214 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q206 q207 q45 q209 q213
       have q215 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q214)
       have q216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q211) (@Eq.refl Bool true)
       have q217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q208) (@Eq.refl Bool true)
       have q218 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q211) (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q208)
       have q219 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q216 q217 q218
       have q220 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q205 (RankCircuits.Cash.Proof.heqMul _ _ _ q215 q219) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
         (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have q221 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q186 q220 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
         (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have q222 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
       have q223 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q192 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
       have q224 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q192 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q225 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q208)
       have q226 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q224 q225
       have q227 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q188 q206 q48 q223 q226
       have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q208 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q229 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q192) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q208) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q192) (RankCircuits.Cash.Proof.leaf
         ⟨0, 1, 0⟩ q208) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q224 q228 q83
       have q230 := RankCircuits.Cash.L.negD _ _ 4 q229 (RankCircuits.Cash.L.packD _ _ q227)
       have q231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q192) rfl
       have q232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q208) rfl
       let q233 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q208
       have q234 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q231 q232 (@RankCircuits.Cash.Proof.aj ℝ q4 q193 q233)
       have q235 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q222 q234 q230
       have q236 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q193 q233) RankCircuits.Cash.Proof.Kind.eq q235
       have q237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q192) rfl
       have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q208) rfl
       let q239 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q192
       let q240 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q208
       have q241 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q237 q238 (@RankCircuits.Cash.Proof.aj ℝ q4 q239 q240)
       have q244 := fun (q242 : RankCircuits.Cash.L.D q114 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q57 q61 q109 q113 _ _ 5 _ (@RankCircuits.Cash.L.topD ℝ q4 q56) (RankCircuits.Cash.L.refute _ _ q105)
         (RankCircuits.Cash.L.packD _ _ q107) q242 rfl
       have q245 := @RankCircuits.Cash.L.unpackD ℝ q4 q114 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q244)
       have q246 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨32, 0, 0⟩) rfl
       have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q111) (@Eq.refl Bool true)
       have q248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q100) rfl
       have q249 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q111) (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q100)
       have q250 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q247 q248 q249
       have q251 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q245 q246 q250
       have q252 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q111 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
       have q253 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q111 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q254 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q189)
       have q255 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q253 q254
       have q256 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q57 q187 q54 q252 q255
       have q257 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q189 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q258 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q111) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q189) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q111) (RankCircuits.Cash.Proof.leaf
         ⟨0, 1, 0⟩ q189) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q253 q257 q83
       have q259 := RankCircuits.Cash.L.negD _ _ 4 q258 (RankCircuits.Cash.L.packD _ _ q256)
       have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q111) rfl
       have q261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q189) rfl
       let q262 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q189
       have q263 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q260 q261 (@RankCircuits.Cash.Proof.aj ℝ q4 q112 q262)
       have q264 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q222 q263 q259
       have q265 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q112 q262) RankCircuits.Cash.Proof.Kind.eq q264
       have q266 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q111) rfl
       have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q189) rfl
       let q268 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q189
       have q269 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q111) q268
       have q270 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q266 q267 q269
       have q271 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q251 (RankCircuits.Cash.Proof.heqMul _ _ _ q265 q270) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ q268 _
         (@RankCircuits.Cash.Proof.right0 ℝ _ _ q268 _ _ q268 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q111 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q268)) (@RankCircuits.Cash.Proof.aj ℝ _ q268 _))
       have q272 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q236 q241) q271 (@RankCircuits.Cash.Proof.left1 ℝ _ q239 q240 _ _ _
         (@RankCircuits.Cash.Proof.right0 ℝ _ q268 _ q240 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q240 q268) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q239 _))
       have q275 := fun (q273 : RankCircuits.Cash.L.D q103 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q61 q34 q62 q102 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q4 q60) q66 q96 q273 rfl
       have q276 := @RankCircuits.Cash.L.unpackD ℝ q4 q103 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q275)
       have q277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q100) rfl
       have q278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨32, 0, 0⟩) (⟨0, 192, 0⟩) q177 rfl
       have q279 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
       have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨32, 0, 0⟩) (⟨0, 192, 0⟩) q279 rfl
       have q281 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q278 q280 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       let q282 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q100
       have q283 := @RankCircuits.Cash.Proof.aj ℝ q4 q282 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 192, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 192, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
       have q284 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q277 q281 q283
       have q285 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q276 q246 q284
       have q286 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
       have q287 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
       have q288 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
       have q289 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q287 q288
       have q290 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q10 q289)
       have q291 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q292 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q287 q291 q83
       have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q13 rfl
       have q294 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q177 rfl
       have q295 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q293 q294 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q296 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q286 q295 (RankCircuits.Cash.L.negD _ _ 1 q292 q290)
       have q297 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
         (⟨50000000, 0, 34657358⟩) rfl
       have q298 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q89 q297 q83
       have q299 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
         (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q298 q296)
       have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨30922938898351631664489, 0, 1041662499999⟩) (⟨0, 30922938898351631664489, 1041662499999⟩) q13 rfl
       have q301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨30922938898351631664489, 0, 1041662499999⟩) (⟨3568989650752284, 0, 83332⟩) q177 rfl
       have q302 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q300 q301 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q303 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q299 q182 q302
       have q304 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 193492⟩) rfl
       have q305 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
       have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) q305 rfl
       have q307 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
       have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q307 rfl
       have q309 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 193493, 0⟩)
         (⟨193493, 0, 0⟩) rfl
       have q310 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨83333, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
       have q311 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q309 q310
       have q312 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q10 q24 q12 q26 q306 q308 q311 (@Eq.refl Bool true)
       have q313 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨83333, 0, 0⟩)
         (⟨0, 83333, 0⟩) rfl
       have q314 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q309 q313 q83
       have q315 := RankCircuits.Cash.L.negD _ _ 1 q314 (RankCircuits.Cash.L.packD _ _ q312)
       have q316 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 193492⟩) (⟨1, 0, 0⟩) q177 rfl
       have q317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193492⟩) (⟨0, 83333, 193492⟩) q279 rfl
       have q318 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q316 q317 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q319 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q304 q318 q315
       have q320 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 83333, 193492⟩)
         (⟨83333, 0, 193492⟩) rfl
       have q321 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q291 q320 q83
       have q322 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨83333, 0, 193492⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q321 q319)
       have q323 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨35989698, 0, 83332⟩) rfl
       have q324 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨35989698, 0, 83332⟩) (⟨0, 35989698, 83332⟩) q177 rfl
       have q325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 193492⟩) (⟨35989698, 0, 83332⟩) (⟨186, 0, 0⟩) q279 rfl
       have q326 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q324 q325 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q327 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q322 q323 q326
       have q328 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3568989650752284, 0, 83332⟩)
         (⟨0, 35989698, 83332⟩) (⟨3568989614762586, 0, 83332⟩) rfl
       have q329 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨3568989614762586, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨186, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
       have q330 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q328 q329
       have q331 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 30922938898351631664489, 1041662499999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
         ⟨3568989614762586, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨186, 0, 0⟩
         (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
       have q332 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q330 q331
       have q333 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q303 q327 q332
       have q334 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q211 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
       have q335 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q211 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       let q336 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q211
       have q337 := @RankCircuits.Cash.Proof.left0 ℝ _ q336 q145 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q211) RankCircuits.Cash.Proof.z q145 q335 (@RankCircuits.Cash.Proof.azl ℝ q4 q145)
       have q338 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q207 q140 q42 q334 q337
       have q339 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q144 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q340 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q335 q339 q83
       have q341 := RankCircuits.Cash.L.negD _ _ 4 q340 (RankCircuits.Cash.L.packD _ _ q338)
       have q342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q211) rfl
       have q343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q144) rfl
       let q344 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q144
       have q345 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q342 q343 (@RankCircuits.Cash.Proof.aj ℝ q4 q212 q344)
       have q346 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q222 q345 q341
       have q347 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q212 q344) RankCircuits.Cash.Proof.Kind.eq q346
       have q348 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q211) rfl
       have q349 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q144) rfl
       have q350 := @RankCircuits.Cash.Proof.mulL ℝ _ q212 q344 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q336 q145 (RankCircuits.Cash.Proof.node q336 q145) q348 q349 (@RankCircuits.Cash.Proof.aj ℝ q4 q336 q145)
       have q351 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q333 (RankCircuits.Cash.Proof.heqMul _ _ _ q347 q350) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q336 q145 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q336)
         (@RankCircuits.Cash.Proof.aj ℝ _ _ q145) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have q352 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 192, 0⟩)
         (⟨3568989614762586, 0, 83332⟩) (⟨3568989598762650, 0, 83332⟩) rfl
       have q353 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 192, 0⟩) (⟨186, 0, 0⟩)
         (⟨0, 6, 0⟩) rfl
       have q354 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q352 q353 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q355 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨3568989598762650, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q145
       have q356 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q354 q355
       let q357 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨3568989598762650, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q145
       have q358 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q356 (@RankCircuits.Cash.Proof.aj ℝ q4 q282 q357)
       have q359 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 30922938898351631664489, 1041662499999⟩ RankCircuits.Cash.Proof.eps) q336) (RankCircuits.Cash.Proof.node q282 q357)
       have q360 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q358 q359
       have q361 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q285 q351 q360
       let q362 := RankCircuits.Cash.Proof.node q239 q336
       have q363 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 30922938898351631664489, 1041662499999⟩ RankCircuits.Cash.Proof.eps) q362
       have q364 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q239 q336) q363
       have q365 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q100 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
       have q366 := @RankCircuits.Cash.Proof.right0 ℝ _ q282 q357 (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q100) RankCircuits.Cash.Proof.z q357 q365 (@RankCircuits.Cash.Proof.azl ℝ q4 q357)
       let q367 := RankCircuits.Cash.Proof.node q240 q268
       have q368 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q366 (@RankCircuits.Cash.Proof.aj ℝ q4 q367 q357)
       have q369 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 30922938898351631664489, 1041662499999⟩ RankCircuits.Cash.Proof.eps) q362) (RankCircuits.Cash.Proof.node q367 q357)
       have q370 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q364 q368 q369
       have q371 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q272 q361 q370
       have q372 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨30922938898351631664489, 0, 1041662499999⟩) (⟨0, 30922938898351631664489, 1041662499999⟩) rfl
       have q373 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q211 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q374 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q192 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
       have q375 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q192) q8 q239 RankCircuits.Cash.Proof.z q8 q374 (@RankCircuits.Cash.Proof.azl ℝ q4 q8)
       have q376 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q375 q373 (@RankCircuits.Cash.Proof.azr ℝ q4 q8)
       have q377 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q372 q376 (@RankCircuits.Cash.Proof.azl ℝ q4 q8)
       have q378 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q208 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
       have q379 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q189 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
       have q380 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q208) (RankCircuits.Cash.Proof.leaf
         ⟨0, 16, 0⟩ q189) q240 q268 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q378 q379 q83
       have q381 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 3568989599262648, 83332⟩)
         (⟨3568989598762650, 0, 83332⟩) (⟨0, 6, 0⟩) rfl
       have q382 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
       have q383 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q381 q382
       have q384 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
       have q385 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q383 q148 q384
       have q386 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
       have q387 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q380 q385 q386
       have q388 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q377 q387 (@RankCircuits.Cash.Proof.aj ℝ _ q8 _)
       have q389 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q221 q371 q388
       have q391 := fun (q1 : ¬1000000 ≤ d.I.L) => have q156 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ _ 1000000)
         (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q6 _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 d.I.L) q137) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
         have q159 := (RankCircuits.Cash.L.posScaleD _ _ _ 1 q67 q158 (RankCircuits.Cash.L.packD _ _ q156) :); have q165 := (RankCircuits.Cash.L.posScaleD _ _ _ 2 q63 q164 (RankCircuits.Cash.L.negD _ _ _ q161 q159) :); have q167 := (fun
         (q3 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q8 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) 5) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q9 q34 q36 (@RankCircuits.Cash.Proof.left1 ℝ _ q8 _ _ _ q8
         (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ q8)) _ _ _ _
         (RankCircuits.Cash.L.refute _ _ q153) q155 q165 q3 rfl :); have q169 := (RankCircuits.Cash.L.negD _ _ _ q168 (RankCircuits.Cash.L.refute _ _ q167) :); have q170 := (@RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node
         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) RankCircuits.Cash.Proof.Kind.gt q169 :); have q390 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q170 q389
         (@RankCircuits.Cash.Proof.both ℝ _ _ _ q8 _ _ _ _ q143 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
         (@Eq.refl Bool true)) q83) q83) :); (RankCircuits.Cash.Proof.hfalse q390 :)
       exact Classical.byContradiction q391),d.I.L_le,d.I.G_le,d.G_N,d.N_n,
    d.n_H,d.M_H,d.H_s,d.s_pos⟩





set_option maxHeartbeats 4000000 in
example : d.v ≤ d.s * d.half := by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := d.s
                                    let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                    let q5 := d.M
                                    let q6 := RankCircuits.Cash.Proof.pre q5 10000 RankCircuits.Cash.Proof.eps
                                    let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                    let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
                                    let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                    let q10 := d.eps
                                    let q11 := q10⁻¹
                                    let q12 := RankCircuits.Cash.Proof.pre (Real.log q11) 1 RankCircuits.Cash.Proof.eps
                                    let q13 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                    have q14 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q7
                                    have q16 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                    have q17 := RankCircuits.Cash.Proof.preB q5 _ _ _ 5000 5000 q16
                                    have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                                    let q20 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 5000 RankCircuits.Cash.Proof.eps)
                                    have q21 := RankCircuits.Cash.Proof.preB q5 _ _ _ 2500 2500 q16
                                    have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
                                    let q24 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 2500 RankCircuits.Cash.Proof.eps)
                                    have q25 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1250 1250 q16
                                    have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                    let q28 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1250 RankCircuits.Cash.Proof.eps)
                                    have q29 := RankCircuits.Cash.Proof.preB q5 _ _ _ 625 625 q16
                                    have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                                    let q32 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 625 RankCircuits.Cash.Proof.eps)
                                    have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 624 1 q16) rfl
                                    let q35 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 624 RankCircuits.Cash.Proof.eps)
                                    have q36 := RankCircuits.Cash.Proof.preB q5 _ _ _ 312 312 q16
                                    have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                                    let q39 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 312 RankCircuits.Cash.Proof.eps)
                                    have q40 := RankCircuits.Cash.Proof.preB q5 _ _ _ 156 156 q16
                                    have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                                    let q43 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 156 RankCircuits.Cash.Proof.eps)
                                    have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 78 78 q16) rfl
                                    let q46 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 78 RankCircuits.Cash.Proof.eps)
                                    have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 39 39 q16) rfl
                                    let q49 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 39 RankCircuits.Cash.Proof.eps)
                                    have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 38 1 q16) rfl
                                    let q52 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 38 RankCircuits.Cash.Proof.eps)
                                    have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 19 19 q16) rfl
                                    let q55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 19 RankCircuits.Cash.Proof.eps)
                                    have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 18 1 q16) rfl
                                    let q58 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 18 RankCircuits.Cash.Proof.eps)
                                    have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 9 9 q16) rfl
                                    let q61 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 9 RankCircuits.Cash.Proof.eps)
                                    have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 8 1 q16) rfl
                                    let q64 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 8 RankCircuits.Cash.Proof.eps)
                                    have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 4 4 q16) rfl
                                    let q67 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 4 RankCircuits.Cash.Proof.eps)
                                    have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q16) rfl
                                    let q70 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 2 RankCircuits.Cash.Proof.eps)
                                    have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q16) rfl
                                    let q73 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
                                    let q74 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q73
                                    have q75 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q74
                                    let q77 := RankCircuits.Cash.Proof.pre d.zmin 1 RankCircuits.Cash.Proof.eps
                                    let q78 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q77
                                    have q79 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q78
                                    let q81 := q2⁻¹
                                    let q82 := RankCircuits.Cash.Proof.pre q81 1000 RankCircuits.Cash.Proof.eps
                                    let q83 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q82
                                    have q84 := RankCircuits.Cash.Proof.preB q81 _ _ _ 500 500 q16
                                    have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
                                    let q87 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q81 500 RankCircuits.Cash.Proof.eps)
                                    have q88 := RankCircuits.Cash.Proof.preB q81 _ _ _ 250 250 q16
                                    have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 rfl
                                    let q91 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q81 250 RankCircuits.Cash.Proof.eps)
                                    have q92 := RankCircuits.Cash.Proof.preB q81 _ _ _ 125 125 q16
                                    have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
                                    let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q81 125 RankCircuits.Cash.Proof.eps)
                                    have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q81 _ _ _ 124 1 q16) rfl
                                    let q98 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q81 124 RankCircuits.Cash.Proof.eps)
                                    have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q81 _ _ _ 62 62 q16) rfl
                                    let q101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q81 62 RankCircuits.Cash.Proof.eps)
                                    have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q81 _ _ _ 31 31 q16) rfl
                                    let q104 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q81 31 RankCircuits.Cash.Proof.eps)
                                    have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q81 _ _ _ 30 1 q16) rfl
                                    let q107 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q81 30 RankCircuits.Cash.Proof.eps)
                                    have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q81 _ _ _ 15 15 q16) rfl
                                    let q110 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q81 15 RankCircuits.Cash.Proof.eps)
                                    have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q81 _ _ _ 14 1 q16) rfl
                                    let q113 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q81 14 RankCircuits.Cash.Proof.eps)
                                    have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q81 _ _ _ 7 7 q16) rfl
                                    let q116 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q81 7 RankCircuits.Cash.Proof.eps)
                                    have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q81 _ _ _ 6 1 q16) rfl
                                    let q119 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q81 6 RankCircuits.Cash.Proof.eps)
                                    have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q81 _ _ _ 3 3 q16) rfl
                                    let q122 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q81 3 RankCircuits.Cash.Proof.eps)
                                    have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q81 _ _ _ 2 1 q16) rfl
                                    let q125 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q81 2 RankCircuits.Cash.Proof.eps)
                                    have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q81 _ _ _ 1 1 q16) rfl
                                    let q128 := RankCircuits.Cash.Proof.pre q81 1 RankCircuits.Cash.Proof.eps
                                    let q129 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q128
                                    have q130 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q4 q2)
                                    have q132 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                    have q133 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q132
                                    have q134 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q2 q2 _ q129 (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)
                                      (@RankCircuits.Cash.Proof.normAtom ℝ _ q81)) q133 (@RankCircuits.Cash.Proof.azr ℝ q4 q129)
                                    have q139 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q140 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q139
                                    have q141 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps))
                                    have q142 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q140 q141
                                    have q144 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2)
                                      (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q132) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (And.right (geo d)))
                                    have q145 := RankCircuits.Cash.L.negD _ _ 1 q139 (RankCircuits.Cash.L.packD _ _ q144)
                                    have q147 := fun (q138 : q2 ≤ 0) => have q143 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q142 q138 :); have q146 := (RankCircuits.Cash.L.intersect _ 5 2
                                      (RankCircuits.Cash.L.packD _ _ q143) q145 :); (RankCircuits.Cash.L.botD _ q146 :)
                                    have q148 := fun (q127 : RankCircuits.Cash.L.D q129 6) => have q137 := (fun (q131 : 0 < q2⁻¹) => have q135 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q134 q131 :);
                                      have q136 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q135) q127 :); (RankCircuits.Cash.L.botD _ q136 :) :); (Or.elim (And.left (And.right q130)) q137 q147 :)
                                    have q150 := fun (q124 : RankCircuits.Cash.L.D q125 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q126 _ _ _ (RankCircuits.Cash.L.refute _ _ q148) (RankCircuits.Cash.L.refute _ _ q148) q124 rfl
                                    have q152 := fun (q121 : RankCircuits.Cash.L.D q122 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q123 _ _ _ (RankCircuits.Cash.L.refute _ _ q150) (RankCircuits.Cash.L.refute _ _ q148) q121 rfl
                                    have q154 := fun (q118 : RankCircuits.Cash.L.D q119 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q120 _ _ _ (RankCircuits.Cash.L.refute _ _ q152) (RankCircuits.Cash.L.refute _ _ q152) q118 rfl
                                    have q156 := fun (q115 : RankCircuits.Cash.L.D q116 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q117 _ _ _ (RankCircuits.Cash.L.refute _ _ q154) (RankCircuits.Cash.L.refute _ _ q148) q115 rfl
                                    have q158 := fun (q112 : RankCircuits.Cash.L.D q113 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q114 _ _ _ (RankCircuits.Cash.L.refute _ _ q156) (RankCircuits.Cash.L.refute _ _ q156) q112 rfl
                                    have q160 := fun (q109 : RankCircuits.Cash.L.D q110 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q111 _ _ _ (RankCircuits.Cash.L.refute _ _ q158) (RankCircuits.Cash.L.refute _ _ q148) q109 rfl
                                    have q162 := fun (q106 : RankCircuits.Cash.L.D q107 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q108 _ _ _ (RankCircuits.Cash.L.refute _ _ q160) (RankCircuits.Cash.L.refute _ _ q160) q106 rfl
                                    have q164 := fun (q103 : RankCircuits.Cash.L.D q104 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q105 _ _ _ (RankCircuits.Cash.L.refute _ _ q162) (RankCircuits.Cash.L.refute _ _ q148) q103 rfl
                                    have q166 := fun (q100 : RankCircuits.Cash.L.D q101 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q102 _ _ _ (RankCircuits.Cash.L.refute _ _ q164) (RankCircuits.Cash.L.refute _ _ q164) q100 rfl
                                    have q168 := fun (q97 : RankCircuits.Cash.L.D q98 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q99 _ _ _ (RankCircuits.Cash.L.refute _ _ q166) (RankCircuits.Cash.L.refute _ _ q166) q97 rfl
                                    have q170 := fun (q94 : RankCircuits.Cash.L.D q95 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q96 _ _ _ (RankCircuits.Cash.L.refute _ _ q168) (RankCircuits.Cash.L.refute _ _ q148) q94 rfl
                                    have q172 := fun (q90 : RankCircuits.Cash.L.D q91 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q93 _ _ _ (RankCircuits.Cash.L.refute _ _ q170) (RankCircuits.Cash.L.refute _ _ q170) q90 rfl
                                    have q174 := fun (q86 : RankCircuits.Cash.L.D q87 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q89 _ _ _ (RankCircuits.Cash.L.refute _ _ q172) (RankCircuits.Cash.L.refute _ _ q172) q86 rfl
                                    have q176 := fun (q80 : RankCircuits.Cash.L.D q83 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q85 _ _ _ (RankCircuits.Cash.L.refute _ _ q174) (RankCircuits.Cash.L.refute _ _ q174) q80 rfl
                                    have q177 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q81)
                                    have q178 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q177 q126
                                    have q179 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q178 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q81) q123
                                    have q180 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q179 q120
                                    have q181 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q180 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q81) q117
                                    have q182 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q181 q114
                                    have q183 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q182 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q81) q111
                                    have q184 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q183 q108
                                    have q185 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q184 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q81) q105
                                    have q186 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q185 q102
                                    have q187 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q186 q99
                                    have q188 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q187 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q81) q96
                                    have q189 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q188 q93
                                    have q190 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q189 q89
                                    have q191 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q190 q85
                                    have q192 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q193 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 d.zmin) (RankCircuits.Cash.Proof.normNeg _ _ _ q191 q192) (@RankCircuits.Cash.Proof.ajs ℝ _ q78 _)
                                    have q194 := And.left (And.right (And.right (And.right (geo d))))
                                    have q195 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q193 q194
                                    have q196 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q197 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q198 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q196 q197 q132
                                    have q199 := RankCircuits.Cash.L.negD _ _ 5 q198 (RankCircuits.Cash.L.packD _ _ q195)
                                    have q200 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q201 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q192 q200 q132
                                    have q202 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q83
                                    have q203 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q82) q78 q83 RankCircuits.Cash.Proof.z q78 q196 (@RankCircuits.Cash.Proof.azl ℝ q4 q78)
                                    let q204 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q83) 1 RankCircuits.Cash.Proof.eps
                                    have q205 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q204 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let q206 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q78) 1 RankCircuits.Cash.Proof.eps
                                    let q207 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q206
                                    have q208 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q205 (@RankCircuits.Cash.Proof.azr ℝ q4 q207)
                                    let q209 := RankCircuits.Cash.Proof.node q207 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q204)
                                    have q211 := fun (q76 : RankCircuits.Cash.L.D q78 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q79 q202 q203 q208 _ _ 5 _ q76 (RankCircuits.Cash.L.refute _ _ q176)
                                      (RankCircuits.Cash.L.negD _ _ 6 q201 q199) (@RankCircuits.Cash.L.topD ℝ q4 q209) (@Eq.refl Bool true)
                                    have q212 := And.right (And.right (And.right (And.right (geo d))))
                                    have q213 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q5 _ q74 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5)
                                      (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q78 _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 d.zmin) q197) (@RankCircuits.Cash.Proof.ajs ℝ _ q74 _)) (And.left q212)
                                    have q214 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q215 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q200 q214 q132
                                    have q216 := RankCircuits.Cash.L.negD _ _ 5 q215 (RankCircuits.Cash.L.packD _ _ q213)
                                    have q217 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q218 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q197 q217 q132
                                    have q219 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q77) q74 q78 RankCircuits.Cash.Proof.z q74 q200 (@RankCircuits.Cash.Proof.azl ℝ q4 q74)
                                    have q220 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q206 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let q221 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q74) 1 RankCircuits.Cash.Proof.eps
                                    let q222 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q221
                                    have q223 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q220 (@RankCircuits.Cash.Proof.azl ℝ q4 q222)
                                    have q224 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q206 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q225 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q221 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q226 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q224 q225 q132
                                    let q227 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q221
                                    let q228 := RankCircuits.Cash.Proof.node q207 q227
                                    have q229 := RankCircuits.Cash.L.negD _ _ _ q226 (@RankCircuits.Cash.L.topD ℝ q4 q228)
                                    have q231 := fun (q72 : RankCircuits.Cash.L.D q74 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q75 q79 q219 q223 _ _ 5 7 q72 (RankCircuits.Cash.L.refute _ _ q211)
                                      (RankCircuits.Cash.L.negD _ _ 6 q218 q216) q229 (@Eq.refl Bool true)
                                    have q233 := fun (q69 : RankCircuits.Cash.L.D q70 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q71 _ _ _ (RankCircuits.Cash.L.refute _ _ q231) (RankCircuits.Cash.L.refute _ _ q231) q69 rfl
                                    have q235 := fun (q66 : RankCircuits.Cash.L.D q67 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q68 _ _ _ (RankCircuits.Cash.L.refute _ _ q233) (RankCircuits.Cash.L.refute _ _ q233) q66 rfl
                                    have q237 := fun (q63 : RankCircuits.Cash.L.D q64 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q65 _ _ _ (RankCircuits.Cash.L.refute _ _ q235) (RankCircuits.Cash.L.refute _ _ q235) q63 rfl
                                    have q239 := fun (q60 : RankCircuits.Cash.L.D q61 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q62 _ _ _ (RankCircuits.Cash.L.refute _ _ q237) (RankCircuits.Cash.L.refute _ _ q231) q60 rfl
                                    have q241 := fun (q57 : RankCircuits.Cash.L.D q58 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q59 _ _ _ (RankCircuits.Cash.L.refute _ _ q239) (RankCircuits.Cash.L.refute _ _ q239) q57 rfl
                                    have q243 := fun (q54 : RankCircuits.Cash.L.D q55 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q56 _ _ _ (RankCircuits.Cash.L.refute _ _ q241) (RankCircuits.Cash.L.refute _ _ q231) q54 rfl
                                    have q245 := fun (q51 : RankCircuits.Cash.L.D q52 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q53 _ _ _ (RankCircuits.Cash.L.refute _ _ q243) (RankCircuits.Cash.L.refute _ _ q243) q51 rfl
                                    have q247 := fun (q48 : RankCircuits.Cash.L.D q49 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q50 _ _ _ (RankCircuits.Cash.L.refute _ _ q245) (RankCircuits.Cash.L.refute _ _ q231) q48 rfl
                                    have q249 := fun (q45 : RankCircuits.Cash.L.D q46 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q47 _ _ _ (RankCircuits.Cash.L.refute _ _ q247) (RankCircuits.Cash.L.refute _ _ q247) q45 rfl
                                    have q251 := fun (q42 : RankCircuits.Cash.L.D q43 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q44 _ _ _ (RankCircuits.Cash.L.refute _ _ q249) (RankCircuits.Cash.L.refute _ _ q249) q42 rfl
                                    have q253 := fun (q38 : RankCircuits.Cash.L.D q39 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q41 _ _ _ (RankCircuits.Cash.L.refute _ _ q251) (RankCircuits.Cash.L.refute _ _ q251) q38 rfl
                                    have q255 := fun (q34 : RankCircuits.Cash.L.D q35 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q37 _ _ _ (RankCircuits.Cash.L.refute _ _ q253) (RankCircuits.Cash.L.refute _ _ q253) q34 rfl
                                    have q257 := fun (q31 : RankCircuits.Cash.L.D q32 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q33 _ _ _ (RankCircuits.Cash.L.refute _ _ q255) (RankCircuits.Cash.L.refute _ _ q231) q31 rfl
                                    have q259 := fun (q27 : RankCircuits.Cash.L.D q28 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ _ _ (RankCircuits.Cash.L.refute _ _ q257) (RankCircuits.Cash.L.refute _ _ q257) q27 rfl
                                    have q261 := fun (q23 : RankCircuits.Cash.L.D q24 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _ (RankCircuits.Cash.L.refute _ _ q259) (RankCircuits.Cash.L.refute _ _ q259) q23 rfl
                                    have q263 := fun (q19 : RankCircuits.Cash.L.D q20 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ _ _ (RankCircuits.Cash.L.refute _ _ q261) (RankCircuits.Cash.L.refute _ _ q261) q19 rfl
                                    have q265 := fun (q15 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q18 _ _ _ (RankCircuits.Cash.L.refute _ _ q263) (RankCircuits.Cash.L.refute _ _ q263) q15 rfl
                                    have q266 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5)
                                    have q267 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q266 q71
                                    have q268 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q267 q68
                                    have q269 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q268 q65
                                    have q270 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q269 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q62
                                    have q271 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q270 q59
                                    have q272 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q271 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q56
                                    have q273 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q272 q53
                                    have q274 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q273 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q50
                                    have q275 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q274 q47
                                    have q276 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q275 q44
                                    have q277 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q276 q41
                                    have q278 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q277 q37
                                    have q279 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q278 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q33
                                    have q280 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q279 q30
                                    have q281 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q280 q26
                                    have q282 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q281 q22
                                    have q283 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q282 q18
                                    have q284 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q285 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q11) (RankCircuits.Cash.Proof.normNeg _ _ _ q283 q284) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                    have q286 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q285 (And.left (And.right q212))
                                    have q287 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q288 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q11 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q289 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q287 q288 q132
                                    have q290 := RankCircuits.Cash.L.negD _ _ 5 q289 (RankCircuits.Cash.L.packD _ _ q286)
                                    have q292 := fun (q3 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q9 q13) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q14 (@RankCircuits.Cash.L.linkGiven ℝ _ _ q11 _ _
                                      (@RankCircuits.Cash.Proof.normAtom ℝ _ q11) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ q7 _ _ _ q7 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                      (@RankCircuits.Cash.Proof.azr ℝ _ q7)) (@RankCircuits.Cash.Proof.left1 ℝ _ q9 q13 _ _ q9 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q12 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q9)) _ _ 6 _
                                      (RankCircuits.Cash.L.refute _ _ q265) (@RankCircuits.Cash.L.topD ℝ _ _) q290 q3 rfl
                                    have q293 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q294 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let q295 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                    have q296 := @RankCircuits.Cash.Proof.both ℝ _ q9 q13 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q295 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q293 q294 q132
                                    have q297 := RankCircuits.Cash.L.negD _ _ _ q296 (RankCircuits.Cash.L.refute _ _ q292)
                                    have q298 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q295) RankCircuits.Cash.Proof.Kind.ge q297
                                    have q299 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                    have q300 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                    have q301 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q302 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                    have q303 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q301 q302
                                    have q304 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q300 q303)
                                    have q305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q16 rfl
                                    have q306 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    have q307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q306 rfl
                                    have q308 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q305 q307 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q309 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q299 q308 q304
                                    have q310 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                      (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q309
                                    have q311 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4275089272927129487406117861, 0, 4464249⟩) rfl
                                    have q312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4275089272927129487406117861, 0, 4464249⟩) (⟨4275089272927129487406117861, 0, 4464249⟩) q16 rfl
                                    have q313 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨4275089272927129487406117861, 0, 4464249⟩) (⟨0, 24670600037646431127600000, 17856⟩) q306 rfl
                                    have q314 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q312 q313 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q315 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q310 q311 q314
                                    let q316 : ℝ := Nat.cast d.d
                                    have q317 := RankCircuits.Cash.Proof.preB q316 _ _ _ 781 781 q16
                                    have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q317 rfl
                                    let q319 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q316 781 RankCircuits.Cash.Proof.eps)
                                    have q320 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q319
                                    let q321 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q316 1562 RankCircuits.Cash.Proof.eps)
                                    have q322 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q321
                                    let q323 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q319) 1 RankCircuits.Cash.Proof.eps
                                    have q324 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q323 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q325 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q323 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q326 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q321) 1 RankCircuits.Cash.Proof.eps
                                    let q327 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q326
                                    have q328 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q325 (@RankCircuits.Cash.Proof.azr ℝ q4 q327)
                                    have q329 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q320 q322 q318 q324 q328
                                    have q330 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q329)
                                    have q331 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨640006336, 0, 0⟩) (⟨640006336, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q326) (@Eq.refl Bool true)
                                    have q332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨640006336, 0, 0⟩) (⟨0, 1280012672, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q323) (@Eq.refl Bool true)
                                    let q333 := RankCircuits.Cash.Proof.leaf ⟨640006336, 0, 0⟩ q326
                                    let q334 := RankCircuits.Cash.Proof.leaf ⟨0, 1280012672, 0⟩ q323
                                    have q335 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q331 q332 (@RankCircuits.Cash.Proof.aj ℝ q4 q333 q334)
                                    have q336 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q315 (RankCircuits.Cash.Proof.heqMul _ _ _ q330 q335) (@RankCircuits.Cash.Proof.right0 ℝ _ q333 q334 _ _ _
                                      (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q333 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q333) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q334))
                                    have q337 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q24
                                    have q338 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q20
                                    let q339 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q24) 1 RankCircuits.Cash.Proof.eps
                                    have q340 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q339 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q341 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q339 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q342 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q20) 1 RankCircuits.Cash.Proof.eps
                                    let q343 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q342
                                    have q344 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q341 (@RankCircuits.Cash.Proof.azr ℝ q4 q343)
                                    have q345 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q337 q338 q22 q340 q344
                                    have q346 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q345)
                                    have q347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q342) (@Eq.refl Bool true)
                                    have q348 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q339) (@Eq.refl Bool true)
                                    let q349 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q342
                                    let q350 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q339
                                    have q351 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q347 q348 (@RankCircuits.Cash.Proof.aj ℝ q4 q349 q350)
                                    have q352 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q336 (RankCircuits.Cash.Proof.heqMul _ _ _ q346 q351) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q334 _ _ _
                                      (@RankCircuits.Cash.Proof.both ℝ _ _ _ q349 q350 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q349) (@RankCircuits.Cash.Proof.aj ℝ _ _ q350) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ q334))
                                    have q355 := fun (q353 : RankCircuits.Cash.L.D q209 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q79 q202 q203 q208 _ _ 5 _ (@RankCircuits.Cash.L.topD ℝ q4 q78)
                                      (RankCircuits.Cash.L.refute _ _ q176) (RankCircuits.Cash.L.negD _ _ 6 q201 q199) q353 rfl
                                    have q356 := @RankCircuits.Cash.L.unpackD ℝ q4 q209 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q355)
                                    have q357 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨10000, 0, 0⟩) rfl
                                    have q358 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q206) rfl
                                    have q359 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q204) (@Eq.refl Bool true)
                                    let q360 := RankCircuits.Cash.Proof.leaf ⟨10000, 0, 0⟩ q206
                                    let q361 := RankCircuits.Cash.Proof.leaf ⟨0, 10000, 0⟩ q204
                                    have q362 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q358 q359 (@RankCircuits.Cash.Proof.aj ℝ q4 q360 q361)
                                    have q363 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q356 q357 q362
                                    have q364 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q46
                                    have q365 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q43
                                    let q366 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q46) 1 RankCircuits.Cash.Proof.eps
                                    have q367 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q366 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q368 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q366 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q369 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q43) 1 RankCircuits.Cash.Proof.eps
                                    let q370 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q369
                                    have q371 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q368 (@RankCircuits.Cash.Proof.azr ℝ q4 q370)
                                    have q372 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q364 q365 q44 q367 q371
                                    have q373 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q372)
                                    have q374 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q369) (@Eq.refl Bool true)
                                    have q375 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q366) (@Eq.refl Bool true)
                                    let q376 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q369
                                    let q377 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q366
                                    have q378 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q374 q375 (@RankCircuits.Cash.Proof.aj ℝ q4 q376 q377)
                                    have q379 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q363 (RankCircuits.Cash.Proof.heqMul _ _ _ q373 q378) (@RankCircuits.Cash.Proof.both ℝ _ q360 q361 q376 q377 _ _ _
                                      (@RankCircuits.Cash.Proof.aj ℝ _ q360 q376) (@RankCircuits.Cash.Proof.aj ℝ _ q361 q377) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    let q380 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4275089272927129487406117861, 0, 4464249⟩ RankCircuits.Cash.Proof.eps) q333) q349
                                    let q381 := RankCircuits.Cash.Proof.node q360 q376
                                    let q382 := RankCircuits.Cash.Proof.node q380 q381
                                    let q383 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24670600037646431127600000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q350
                                    have q384 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q380 q381) (@RankCircuits.Cash.Proof.aj ℝ q4 q382 q383)
                                    let q385 := RankCircuits.Cash.Proof.node q382 q383
                                    have q386 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q384 (@RankCircuits.Cash.Proof.aj ℝ q4 q385 q334)
                                    let q387 := RankCircuits.Cash.Proof.node q361 q377
                                    have q388 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q385 q334) q387
                                    have q389 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q386 q388
                                    have q390 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q352 q379 q389
                                    let q392 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q122) 1 RankCircuits.Cash.Proof.eps
                                    let q393 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q392
                                    let q394 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q125) 1 RankCircuits.Cash.Proof.eps
                                    let q395 := RankCircuits.Cash.Proof.pre (Real.log q81) 1 RankCircuits.Cash.Proof.eps
                                    let q396 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q395
                                    let q397 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q393 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q394)) q396
                                    have q398 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q125
                                    have q399 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q122
                                    have q400 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q81)
                                    have q401 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q81) q400
                                    let q402 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q394
                                    let q403 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q395
                                    have q404 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q395 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q405 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q394 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q406 := @RankCircuits.Cash.Proof.left1 ℝ _ q393 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q394) q402 RankCircuits.Cash.Proof.z q393 q405 (@RankCircuits.Cash.Proof.azr ℝ q4 q393)
                                    have q407 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q406 q404 (@RankCircuits.Cash.Proof.azr ℝ q4 q393)
                                    have q408 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q398 q401 q399 q123 (@RankCircuits.Cash.Proof.aj ℝ q4 q402 q403) q407
                                    have q409 := @RankCircuits.Cash.L.weaken ℝ _ q122 1 3 rfl (RankCircuits.Cash.L.refute _ _ q152)
                                    have q411 := fun (q391 : RankCircuits.Cash.L.D q397 3) => RankCircuits.Cash.L.orClash _ _ _ _ q408 q409 q391
                                    have q412 := @RankCircuits.Cash.L.unpackD ℝ q4 q397 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q411)
                                    have q413 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2560000, 0, 0⟩) (⟨0, 2560000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q395) rfl
                                    have q414 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2560000, 0, 0⟩) (⟨2560000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q392) (@Eq.refl Bool true)
                                    have q415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2560000, 0, 0⟩) (⟨0, 2560000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q394) (@Eq.refl Bool true)
                                    let q416 := RankCircuits.Cash.Proof.leaf ⟨2560000, 0, 0⟩ q392
                                    let q417 := RankCircuits.Cash.Proof.leaf ⟨0, 2560000, 0⟩ q394
                                    have q418 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q414 q415 (@RankCircuits.Cash.Proof.aj ℝ q4 q416 q417)
                                    let q419 := RankCircuits.Cash.Proof.leaf ⟨0, 2560000, 0⟩ q395
                                    have q420 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q416 q417) q419
                                    have q421 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q418 q413 q420
                                    have q422 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 24670600037646431127600000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q417
                                    let q423 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24670600037646431127600000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q417
                                    have q424 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q422 (@RankCircuits.Cash.Proof.aj ℝ q4 q423 q350)
                                    let q425 := RankCircuits.Cash.Proof.node q382 q416
                                    let q426 := RankCircuits.Cash.Proof.node q423 q350
                                    have q427 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q382 q416) q424 (@RankCircuits.Cash.Proof.aj ℝ q4 q425 q426)
                                    let q428 := RankCircuits.Cash.Proof.node q425 q426
                                    have q429 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q427 (@RankCircuits.Cash.Proof.aj ℝ q4 q428 q334)
                                    have q430 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q428 q334) (RankCircuits.Cash.Proof.node q419 q387)
                                    have q431 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q429 (@RankCircuits.Cash.Proof.ajs ℝ q4 q387 q419) q430
                                    have q432 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q390 (RankCircuits.Cash.Proof.heqMul _ _ _ q412 q421) q431
                                    have q433 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
                                    have q434 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q39
                                    have q435 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q369 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q436 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q369 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q437 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q39) 1 RankCircuits.Cash.Proof.eps
                                    let q438 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q437
                                    have q439 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q436 (@RankCircuits.Cash.Proof.azl ℝ q4 q438)
                                    have q440 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q365 q434 q41 q435 q439
                                    have q441 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q437 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q442 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q436 q441 q132
                                    have q443 := RankCircuits.Cash.L.negD _ _ 4 q442 (RankCircuits.Cash.L.packD _ _ q440)
                                    have q444 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q369) rfl
                                    have q445 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q437) rfl
                                    let q446 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q437
                                    have q447 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q444 q445 (@RankCircuits.Cash.Proof.aj ℝ q4 q370 q446)
                                    have q448 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q433 q447 q443
                                    have q449 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q370 q446) RankCircuits.Cash.Proof.Kind.eq q448
                                    have q450 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q369) rfl
                                    have q451 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q437) rfl
                                    let q452 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q369
                                    let q453 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q437
                                    have q454 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q450 q451 (@RankCircuits.Cash.Proof.aj ℝ q4 q452 q453)
                                    let q456 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q316 97 RankCircuits.Cash.Proof.eps)
                                    let q457 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q456) 1 RankCircuits.Cash.Proof.eps
                                    let q458 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q457
                                    let q459 := RankCircuits.Cash.Proof.pre q316 1 RankCircuits.Cash.Proof.eps
                                    let q460 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q459
                                    let q461 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q460) 1 RankCircuits.Cash.Proof.eps
                                    let q462 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q316 96 RankCircuits.Cash.Proof.eps)
                                    let q463 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q462) 1 RankCircuits.Cash.Proof.eps
                                    let q464 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q458 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q461)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q463)
                                    have q465 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q462
                                    have q466 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q460
                                    have q467 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q456
                                    have q468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q316 _ _ _ 96 1 q16) rfl
                                    let q469 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q463
                                    let q470 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q461
                                    have q471 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q463 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q472 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q461 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q473 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q472 (@RankCircuits.Cash.Proof.azr ℝ q4 q458)
                                    have q474 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q473 q471 (@RankCircuits.Cash.Proof.azr ℝ q4 q458)
                                    have q475 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q465 q466 q467 q468 (@RankCircuits.Cash.Proof.ajs ℝ q4 q469 q470) q474
                                    have q478 := RankCircuits.Cash.Proof.preB q316 _ _ _ 48 48 q16
                                    have q479 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q478 rfl
                                    let q481 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q316 48 RankCircuits.Cash.Proof.eps)
                                    have q482 := RankCircuits.Cash.Proof.preB q316 _ _ _ 24 24 q16
                                    have q483 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q482 rfl
                                    let q485 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q316 24 RankCircuits.Cash.Proof.eps)
                                    have q486 := RankCircuits.Cash.Proof.preB q316 _ _ _ 12 12 q16
                                    have q487 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q486 rfl
                                    let q489 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q316 12 RankCircuits.Cash.Proof.eps)
                                    have q490 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q316 _ _ _ 6 6 q16) rfl
                                    let q492 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q316 6 RankCircuits.Cash.Proof.eps)
                                    have q493 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q316 _ _ _ 3 3 q16) rfl
                                    let q495 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q316 3 RankCircuits.Cash.Proof.eps)
                                    have q496 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q316 _ _ _ 2 1 q16) rfl
                                    let q498 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q316 2 RankCircuits.Cash.Proof.eps)
                                    have q499 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q316 _ _ _ 1 1 q16) rfl
                                    have q501 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl
                                    have q502 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q16 rfl
                                    have q503 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                    have q504 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
                                    have q505 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                                    have q506 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q16 rfl
                                    have q507 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                    have q508 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q16 rfl
                                    have q509 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q510 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q300 q300 q505 q505 q508 q509
                                    have q511 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q510 q300 q504 q505 q506 q507
                                    have q512 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q511 q511 q501 q501 q502 q503
                                    have q513 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                    have q514 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨64, 0, 0⟩) rfl
                                    have q515 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨15625, 0, 0⟩) rfl
                                    have q516 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q16 rfl
                                    have q517 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q512 q513 q514 q515 q516 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q518 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                    have q519 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q518 (@RankCircuits.Cash.Proof.azl ℝ q4 q460)
                                    have q520 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
                                    have q521 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) q16 rfl
                                    have q522 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
                                    have q523 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q520 q521 (RankCircuits.Cash.L.packD _ _ q522)
                                    have q524 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999⟩) rfl
                                    have q525 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                    have q526 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 1000000) q525
                                    have q527 := @RankCircuits.Cash.Proof.ajs ℝ q4 q460 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps)
                                    have q528 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q316) q526 q527
                                    have q529 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q528 (And.left (geo d))
                                    have q530 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q459 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q531 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q518 q530 q132
                                    have q532 := RankCircuits.Cash.L.negD _ _ 5 q531 (RankCircuits.Cash.L.packD _ _ q529)
                                    have q533 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q16 rfl
                                    have q534 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q459) rfl
                                    have q535 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q533 q534 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q536 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q524 q535 q532
                                    have q537 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q538 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q459 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                    have q539 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q537 q538 q132
                                    have q540 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) q16 rfl
                                    have q541 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q459) rfl
                                    have q542 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) q460
                                    have q543 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q540 q541 q542
                                    have q544 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q520 q543 (RankCircuits.Cash.L.negD _ _ _ q539 q536)
                                    have q545 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨6, 0, 0⟩) rfl
                                    have q546 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) q306 rfl
                                    have q547 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q461) rfl
                                    have q548 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q546 q547 (@RankCircuits.Cash.Proof.aj ℝ _ _ q470)
                                    have q549 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    have q550 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨6, 0, 0⟩) (⟨0, 1, 0⟩) q549 (@Eq.refl Bool true)
                                    have q551 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q470) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q552 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q548 q550 q551
                                    have q553 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q554 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q461 (⟨0, 1, 5⟩) (⟨1, 0, 5⟩) rfl
                                    have q555 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q553 q554 q132
                                    have q556 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                                    have q557 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q555 q556 q132
                                    let q558 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q461)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ (RankCircuits.Cash.Proof.pre
                                      (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q559 := RankCircuits.Cash.L.negD _ _ _ q557 (@RankCircuits.Cash.L.topD ℝ q4 q558)
                                    have q560 := RankCircuits.Cash.L.posScaleD _ _ _ 7 q545 q552 q559
                                    have q561 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                    have q562 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q561 (@RankCircuits.Cash.Proof.azl ℝ q4 q470)
                                    have q563 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q564 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q562 q563 (@RankCircuits.Cash.Proof.azr ℝ q4 q470)
                                    have q566 := fun (q500 : RankCircuits.Cash.L.D q460 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q466 q517 q519 q564 _ _ _ _ q500 q523 q544 q560 (@Eq.refl Bool true)
                                    have q568 := fun (q497 : RankCircuits.Cash.L.D q498 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q499 _ _ _ (RankCircuits.Cash.L.refute _ _ q566) (RankCircuits.Cash.L.refute _ _ q566) q497 rfl
                                    have q570 := fun (q494 : RankCircuits.Cash.L.D q495 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q496 _ _ _ (RankCircuits.Cash.L.refute _ _ q568) (RankCircuits.Cash.L.refute _ _ q566) q494 rfl
                                    have q572 := fun (q491 : RankCircuits.Cash.L.D q492 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q493 _ _ _ (RankCircuits.Cash.L.refute _ _ q570) (RankCircuits.Cash.L.refute _ _ q570) q491 rfl
                                    have q574 := fun (q488 : RankCircuits.Cash.L.D q489 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q490 _ _ _ (RankCircuits.Cash.L.refute _ _ q572) (RankCircuits.Cash.L.refute _ _ q572) q488 rfl
                                    have q576 := fun (q484 : RankCircuits.Cash.L.D q485 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q487 _ _ _ (RankCircuits.Cash.L.refute _ _ q574) (RankCircuits.Cash.L.refute _ _ q574) q484 rfl
                                    have q578 := fun (q480 : RankCircuits.Cash.L.D q481 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q483 _ _ _ (RankCircuits.Cash.L.refute _ _ q576) (RankCircuits.Cash.L.refute _ _ q576) q480 rfl
                                    have q580 := fun (q477 : RankCircuits.Cash.L.D q462 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q479 _ _ _ (RankCircuits.Cash.L.refute _ _ q578) (RankCircuits.Cash.L.refute _ _ q578) q477 rfl
                                    have q582 := fun (q476 : RankCircuits.Cash.L.D q456 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q468 _ _ _ (RankCircuits.Cash.L.refute _ _ q580) (RankCircuits.Cash.L.refute _ _ q566) q476 rfl
                                    have q583 := @RankCircuits.Cash.L.weaken ℝ _ q456 1 3 rfl (RankCircuits.Cash.L.refute _ _ q582)
                                    have q585 := fun (q455 : RankCircuits.Cash.L.D q464 3) => RankCircuits.Cash.L.orClash _ _ _ _ q475 q583 q455
                                    have q586 := @RankCircuits.Cash.L.unpackD ℝ q4 q464 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q585)
                                    have q587 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10240101376, 0, 0⟩) (⟨0, 10240101376, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q463) (@Eq.refl Bool true)
                                    have q588 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10240101376, 0, 0⟩) (⟨10240101376, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q457) (@Eq.refl Bool true)
                                    have q589 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10240101376, 0, 0⟩) (⟨0, 10240101376, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q461) rfl
                                    let q590 := RankCircuits.Cash.Proof.leaf ⟨10240101376, 0, 0⟩ q457
                                    let q591 := RankCircuits.Cash.Proof.leaf ⟨0, 10240101376, 0⟩ q461
                                    have q592 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q588 q589 (@RankCircuits.Cash.Proof.aj ℝ q4 q590 q591)
                                    let q593 := RankCircuits.Cash.Proof.leaf ⟨0, 10240101376, 0⟩ q463
                                    have q594 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q590 q591) q593
                                    have q595 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q592 q587 q594
                                    have q596 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                    have q597 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                    have q598 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q599 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q597 q598
                                    have q600 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q300 q599)
                                    have q601 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q597 q553 q132
                                    have q602 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q16 rfl
                                    have q603 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q306 rfl
                                    have q604 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q602 q603 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q605 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q596 q604 (RankCircuits.Cash.L.negD _ _ 1 q601 q600)
                                    have q606 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                    have q607 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q537 q606 q132
                                    have q608 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                      (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                      (RankCircuits.Cash.L.negD _ _ _ q607 q605)
                                    have q609 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4275089272927129487406117861, 0, 4464249⟩) (⟨0, 4275089272927129487406117861, 4464249⟩) q16 rfl
                                    have q610 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨4275089272927129487406117861, 0, 4464249⟩) (⟨24670600393567954715800000, 0, 17856⟩) q306 rfl
                                    have q611 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q609 q610 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q612 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q608 q311 q611
                                    have q613 := @RankCircuits.Cash.Proof.aj ℝ q4 q590 (RankCircuits.Cash.Proof.leaf ⟨24670600393567954715800000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    let q614 := RankCircuits.Cash.Proof.node q590 (RankCircuits.Cash.Proof.leaf ⟨24670600393567954715800000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q615 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q613 (@RankCircuits.Cash.Proof.aj ℝ q4 q614 q591)
                                    let q616 := RankCircuits.Cash.Proof.node q614 q591
                                    have q617 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 4275089272927129487406117861, 4464249⟩ RankCircuits.Cash.Proof.eps) q616
                                    have q618 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q615 q617
                                    have q619 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4275089272927129487406117861, 4464249⟩ RankCircuits.Cash.Proof.eps) q616) q593
                                    have q620 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q618 q619
                                    have q621 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q586 q595) q612 q620
                                    have q622 := @RankCircuits.Cash.Proof.ajs ℝ q4 q452 (RankCircuits.Cash.Proof.leaf ⟨0, 4275089272927129487406117861, 4464249⟩ RankCircuits.Cash.Proof.eps)
                                    let q623 := RankCircuits.Cash.Proof.node q453 q614
                                    have q624 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q453 q614) (@RankCircuits.Cash.Proof.aj ℝ q4 q623 q591)
                                    let q625 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4275089272927129487406117861, 4464249⟩ RankCircuits.Cash.Proof.eps) q452
                                    let q626 := RankCircuits.Cash.Proof.node q623 q591
                                    have q627 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q622 q624 (@RankCircuits.Cash.Proof.aj ℝ q4 q625 q626)
                                    have q628 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q625 q626) q593
                                    have q629 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q627 q628
                                    have q630 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q449 q454) q621 q629
                                    have q631 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q395 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q632 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q395 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q633 := @RankCircuits.Cash.Proof.left1 ℝ _ q402 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q395) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q395) RankCircuits.Cash.Proof.z q402 q632
                                      (@RankCircuits.Cash.Proof.azr ℝ q4 q402)
                                    have q634 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q401 q398 q126 q631 q633
                                    have q635 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q634)
                                    have q636 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2560000, 0, 0⟩) (⟨2560000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q394) rfl
                                    have q637 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2560000, 0, 0⟩) (⟨0, 5120000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q395) rfl
                                    let q638 := RankCircuits.Cash.Proof.leaf ⟨2560000, 0, 0⟩ q394
                                    let q639 := RankCircuits.Cash.Proof.leaf ⟨0, 5120000, 0⟩ q395
                                    have q640 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q636 q637 (@RankCircuits.Cash.Proof.aj ℝ q4 q638 q639)
                                    have q641 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q116
                                    have q642 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q113
                                    let q643 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q116) 1 RankCircuits.Cash.Proof.eps
                                    have q644 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q643 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q645 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q643 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q646 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q113) 1 RankCircuits.Cash.Proof.eps
                                    let q647 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q646
                                    have q648 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q645 (@RankCircuits.Cash.Proof.azr ℝ q4 q647)
                                    have q649 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q641 q642 q114 q644 q648
                                    have q650 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q649)
                                    have q651 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨640000, 0, 0⟩) (⟨640000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q646) (@Eq.refl Bool true)
                                    have q652 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨640000, 0, 0⟩) (⟨0, 1280000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q643) (@Eq.refl Bool true)
                                    let q653 := RankCircuits.Cash.Proof.leaf ⟨640000, 0, 0⟩ q646
                                    let q654 := RankCircuits.Cash.Proof.leaf ⟨0, 1280000, 0⟩ q643
                                    have q655 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q651 q652 (@RankCircuits.Cash.Proof.aj ℝ q4 q653 q654)
                                    have q656 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q635 q640) (RankCircuits.Cash.Proof.heqMul _ _ _ q650 q655) (@RankCircuits.Cash.Proof.left0 ℝ _ q638 q639 _ _ _
                                      (@RankCircuits.Cash.Proof.right0 ℝ _ q653 q654 q638 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q638 q653) (@RankCircuits.Cash.Proof.aj ℝ _ _ q654)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q639))
                                    have q657 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q70
                                    have q658 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q67
                                    let q659 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q70) 1 RankCircuits.Cash.Proof.eps
                                    have q660 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q659 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q661 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q659 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q662 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q67) 1 RankCircuits.Cash.Proof.eps
                                    let q663 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q662
                                    have q664 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q661 (@RankCircuits.Cash.Proof.azr ℝ q4 q663)
                                    have q665 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q657 q658 q68 q660 q664
                                    have q666 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q665)
                                    have q667 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2048, 0, 0⟩) (⟨2048, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q662) (@Eq.refl Bool true)
                                    have q668 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2048, 0, 0⟩) (⟨0, 4096, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q659) (@Eq.refl Bool true)
                                    let q669 := RankCircuits.Cash.Proof.leaf ⟨2048, 0, 0⟩ q662
                                    let q670 := RankCircuits.Cash.Proof.leaf ⟨0, 4096, 0⟩ q659
                                    have q671 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q667 q668 (@RankCircuits.Cash.Proof.aj ℝ q4 q669 q670)
                                    let q672 := RankCircuits.Cash.Proof.node q638 q653
                                    let q673 := RankCircuits.Cash.Proof.node q672 q669
                                    have q674 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q672 q669) (@RankCircuits.Cash.Proof.aj ℝ q4 q673 q654)
                                    let q675 := RankCircuits.Cash.Proof.node q673 q654
                                    have q676 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q674 (@RankCircuits.Cash.Proof.aj ℝ q4 q675 q670)
                                    have q677 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q675 q670) q639
                                    have q678 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q676 q677
                                    have q679 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q656 (RankCircuits.Cash.Proof.heqMul _ _ _ q666 q671) q678
                                    have q682 := fun (q680 : RankCircuits.Cash.L.D q558 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q466 q517 q519 q564 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q4 q460) q523 q544
                                      (@RankCircuits.Cash.L.posScaleD ℝ _ _ _ _ 2 q545 q552 (@RankCircuits.Cash.L.negD ℝ _ q558 _ 1 q557 q680)) rfl
                                    have q683 := RankCircuits.Cash.L.negD _ _ _ q557 (RankCircuits.Cash.L.refute _ _ q682)
                                    have q684 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q461)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩
                                      (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.ge q683
                                    have q685 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨6000059400000, 0, 0⟩) rfl
                                    have q686 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6000059400000, 0, 0⟩) (⟨0, 6000059400000, 0⟩) q306 rfl
                                    have q687 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6000059400000, 0, 0⟩) (⟨1000009900000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q461) rfl
                                    have q688 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q686 q687 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q689 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨6000059400000, 0, 0⟩) (⟨0, 1000009900000, 0⟩) q549 rfl
                                    let q690 := RankCircuits.Cash.Proof.leaf ⟨1000009900000, 0, 0⟩ q461
                                    have q691 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 6000059400000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q690) (RankCircuits.Cash.Proof.leaf ⟨0, 1000009900000, 0⟩ (RankCircuits.Cash.Proof.pre
                                      (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q692 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q688 q689 q691
                                    have q693 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q684 q685 q692
                                    let q694 := RankCircuits.Cash.Proof.node q673 q690
                                    have q695 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 6000059400000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q694
                                    have q696 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q673 q690) q695
                                    let q697 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 6000059400000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q694
                                    have q698 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q696 (@RankCircuits.Cash.Proof.aj ℝ q4 q697 q654)
                                    have q699 := @RankCircuits.Cash.Proof.aj ℝ q4 q670 (RankCircuits.Cash.Proof.leaf ⟨0, 1000009900000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    let q700 := RankCircuits.Cash.Proof.node q697 q654
                                    let q701 := RankCircuits.Cash.Proof.node q670 (RankCircuits.Cash.Proof.leaf ⟨0, 1000009900000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q702 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q698 q699 (@RankCircuits.Cash.Proof.aj ℝ q4 q700 q701)
                                    have q703 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q700 q701) q639
                                    have q704 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q702 q703
                                    have q705 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q679 q693 q704
                                    have q706 := RankCircuits.Cash.Proof.preB q316 _ _ _ 50000 50000 q16
                                    have q707 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q706 rfl
                                    let q708 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q316 50000 RankCircuits.Cash.Proof.eps)
                                    have q709 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q708
                                    let q710 := RankCircuits.Cash.Proof.pre q316 100000 RankCircuits.Cash.Proof.eps
                                    let q711 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q710
                                    have q712 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q711
                                    let q713 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q708) 1 RankCircuits.Cash.Proof.eps
                                    have q714 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q713 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q715 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q713 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q716 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q711) 1 RankCircuits.Cash.Proof.eps
                                    let q717 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q716
                                    have q718 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q715 (@RankCircuits.Cash.Proof.azr ℝ q4 q717)
                                    have q719 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q709 q712 q707 q714 q718
                                    have q720 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q719)
                                    have q721 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000099, 0, 0⟩) (⟨10000099, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q716) rfl
                                    have q722 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨10000099, 0, 0⟩) (⟨0, 20000198, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q713) (@Eq.refl Bool true)
                                    let q723 := RankCircuits.Cash.Proof.leaf ⟨10000099, 0, 0⟩ q716
                                    let q724 := RankCircuits.Cash.Proof.leaf ⟨0, 20000198, 0⟩ q713
                                    have q725 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q721 q722 (@RankCircuits.Cash.Proof.aj ℝ q4 q723 q724)
                                    have q726 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q61
                                    have q727 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q58
                                    let q728 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q61) 1 RankCircuits.Cash.Proof.eps
                                    have q729 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q728 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q730 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q728 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q731 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q58) 1 RankCircuits.Cash.Proof.eps
                                    let q732 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q731
                                    have q733 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q730 (@RankCircuits.Cash.Proof.azr ℝ q4 q732)
                                    have q734 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q726 q727 q59 q729 q733
                                    have q735 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q734)
                                    have q736 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q731) (@Eq.refl Bool true)
                                    have q737 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨512, 0, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q728) (@Eq.refl Bool true)
                                    let q738 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q731
                                    let q739 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q728
                                    have q740 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q736 q737 (@RankCircuits.Cash.Proof.aj ℝ q4 q738 q739)
                                    have q741 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q720 q725) (RankCircuits.Cash.Proof.heqMul _ _ _ q735 q740)
                                      (@RankCircuits.Cash.Proof.both ℝ _ q723 q724 q738 q739 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q723 q738) (@RankCircuits.Cash.Proof.ajs ℝ _ q724 q739) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    let q742 := RankCircuits.Cash.Proof.node q723 q738
                                    let q743 := RankCircuits.Cash.Proof.node q694 q742
                                    have q744 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 6000059400000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q743
                                    have q745 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q694 q742) q744
                                    let q746 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 6000059400000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q743
                                    have q747 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q745 (@RankCircuits.Cash.Proof.aj ℝ q4 q746 q654)
                                    have q748 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1000009900000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q724
                                    let q749 := RankCircuits.Cash.Proof.node q739 q670
                                    let q750 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000009900000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q724
                                    have q751 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q670 q739) q748 (@RankCircuits.Cash.Proof.aj ℝ q4 q749 q750)
                                    let q752 := RankCircuits.Cash.Proof.node q746 q654
                                    let q753 := RankCircuits.Cash.Proof.node q749 q750
                                    have q754 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q747 q751 (@RankCircuits.Cash.Proof.aj ℝ q4 q752 q753)
                                    have q755 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q752 q753) q639
                                    have q756 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q754 q755
                                    have q757 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q705 q741 q756
                                    have q758 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨24670600393567954715800000, 0, 17856⟩) (⟨0, 6000059400000, 0⟩) (⟨24670600286424894010000000, 0, 17856⟩) rfl
                                    have q759 := @RankCircuits.Cash.Proof.aj ℝ q4 q590 (RankCircuits.Cash.Proof.leaf ⟨24670600286424894010000000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q760 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q758 q759
                                    let q761 := RankCircuits.Cash.Proof.node q590 (RankCircuits.Cash.Proof.leaf ⟨24670600286424894010000000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q762 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q760 (@RankCircuits.Cash.Proof.aj ℝ q4 q453 q761)
                                    have q763 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q461 (⟨0, 10240101376, 0⟩) (⟨1000009900000, 0, 0⟩) (⟨989769798624, 0, 0⟩) rfl
                                    let q764 := RankCircuits.Cash.Proof.leaf ⟨989769798624, 0, 0⟩ q461
                                    have q765 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q763 (@RankCircuits.Cash.Proof.aj ℝ q4 q673 q764)
                                    let q766 := RankCircuits.Cash.Proof.node q673 q764
                                    have q767 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q765 (@RankCircuits.Cash.Proof.aj ℝ q4 q766 q742)
                                    let q768 := RankCircuits.Cash.Proof.node q453 q761
                                    let q769 := RankCircuits.Cash.Proof.node q766 q742
                                    have q770 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q762 q767 (@RankCircuits.Cash.Proof.aj ℝ q4 q768 q769)
                                    let q771 := RankCircuits.Cash.Proof.node q768 q769
                                    have q772 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q770 (@RankCircuits.Cash.Proof.aj ℝ q4 q771 q654)
                                    let q773 := RankCircuits.Cash.Proof.node q771 q654
                                    have q774 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q772 (@RankCircuits.Cash.Proof.aj ℝ q4 q625 q773)
                                    let q775 := RankCircuits.Cash.Proof.node q625 q773
                                    have q776 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q774 (@RankCircuits.Cash.Proof.aj ℝ q4 q775 q753)
                                    have q777 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q775 q753) (RankCircuits.Cash.Proof.node q639 q593)
                                    have q778 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q776 (@RankCircuits.Cash.Proof.ajs ℝ q4 q593 q639) q777
                                    have q779 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q630 q757 q778
                                    have q780 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q28
                                    let q781 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q28) 1 RankCircuits.Cash.Proof.eps
                                    have q782 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q781 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q783 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q781 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q784 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q339)
                                    have q785 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q783 q784
                                    have q786 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q780 q337 q26 q782 q785
                                    have q787 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q786)
                                    have q788 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q339) rfl
                                    have q789 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q781) (@Eq.refl Bool true)
                                    let q790 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q339
                                    let q791 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q781
                                    have q792 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q788 q789 (@RankCircuits.Cash.Proof.aj ℝ q4 q790 q791)
                                    have q793 := RankCircuits.Cash.Proof.preB q316 _ _ _ 390 390 q16
                                    have q794 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q793 rfl
                                    let q795 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q316 390 RankCircuits.Cash.Proof.eps)
                                    have q796 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q795
                                    let q797 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q316 780 RankCircuits.Cash.Proof.eps)
                                    have q798 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q797
                                    let q799 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q795) 1 RankCircuits.Cash.Proof.eps
                                    have q800 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q799 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q801 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q799 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q802 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q797) 1 RankCircuits.Cash.Proof.eps
                                    let q803 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q802
                                    have q804 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q801 (@RankCircuits.Cash.Proof.azr ℝ q4 q803)
                                    have q805 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q796 q798 q794 q800 q804
                                    have q806 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q805)
                                    have q807 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1280012672, 0, 0⟩) (⟨1280012672, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q802) (@Eq.refl Bool true)
                                    have q808 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1280012672, 0, 0⟩) (⟨0, 2560025344, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q799) (@Eq.refl Bool true)
                                    let q809 := RankCircuits.Cash.Proof.leaf ⟨1280012672, 0, 0⟩ q802
                                    let q810 := RankCircuits.Cash.Proof.leaf ⟨0, 2560025344, 0⟩ q799
                                    have q811 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q807 q808 (@RankCircuits.Cash.Proof.aj ℝ q4 q809 q810)
                                    have q812 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q787 q792) (RankCircuits.Cash.Proof.heqMul _ _ _ q806 q811)
                                      (@RankCircuits.Cash.Proof.both ℝ _ q790 q791 q809 q810 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q790 q809) (@RankCircuits.Cash.Proof.aj ℝ _ q791 q810) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    let q814 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q643
                                    let q815 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q119) 1 RankCircuits.Cash.Proof.eps
                                    let q816 := RankCircuits.Cash.Proof.node q814 (RankCircuits.Cash.Proof.node q396 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q815))
                                    have q817 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q119
                                    let q818 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q815
                                    have q819 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q815 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q820 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q404 q819 q132
                                    have q821 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q820 (@RankCircuits.Cash.Proof.azr ℝ q4 q814)
                                    have q822 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q817 q401 q641 q117 (@RankCircuits.Cash.Proof.ajs ℝ q4 q818 q403) q821
                                    have q823 := @RankCircuits.Cash.L.weaken ℝ _ q116 1 3 rfl (RankCircuits.Cash.L.refute _ _ q156)
                                    have q825 := fun (q813 : RankCircuits.Cash.L.D q816 3) => RankCircuits.Cash.L.orClash _ _ _ _ q822 q823 q813
                                    have q826 := @RankCircuits.Cash.L.unpackD ℝ q4 q816 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q825)
                                    have q827 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1280000, 0, 0⟩) (⟨1280000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q643) rfl
                                    have q828 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1280000, 0, 0⟩) (⟨0, 1280000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q395) rfl
                                    have q829 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1280000, 0, 0⟩) (⟨0, 1280000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q815) rfl
                                    have q830 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q828 q829 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    let q831 := RankCircuits.Cash.Proof.leaf ⟨1280000, 0, 0⟩ q643
                                    let q832 := RankCircuits.Cash.Proof.leaf ⟨0, 1280000, 0⟩ q815
                                    let q833 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1280000, 0⟩ q395) q832
                                    have q834 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q827 q830 (@RankCircuits.Cash.Proof.aj ℝ q4 q831 q833)
                                    have q835 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 12 12 q16) rfl
                                    let q836 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 12 RankCircuits.Cash.Proof.eps)
                                    have q837 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q836
                                    let q838 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 24 RankCircuits.Cash.Proof.eps)
                                    have q839 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q838
                                    let q840 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q836) 1 RankCircuits.Cash.Proof.eps
                                    have q841 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q840 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q842 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q840 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q843 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q838) 1 RankCircuits.Cash.Proof.eps
                                    let q844 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q843
                                    have q845 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q842 (@RankCircuits.Cash.Proof.azr ℝ q4 q844)
                                    have q846 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q837 q839 q835 q841 q845
                                    have q847 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q846)
                                    have q848 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q843) (@Eq.refl Bool true)
                                    have q849 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q840) (@Eq.refl Bool true)
                                    let q850 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q843
                                    have q851 := @RankCircuits.Cash.Proof.aj ℝ q4 q850 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q840)
                                    have q852 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q848 q849 q851
                                    have q853 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q826 q834) (RankCircuits.Cash.Proof.heqMul _ _ _ q847 q852) (@RankCircuits.Cash.Proof.left0 ℝ _ q831 q833 _ _ _
                                      (@RankCircuits.Cash.Proof.right0 ℝ _ q850 _ q831 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q831 q850) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q833))
                                    have q854 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 6 q16) rfl
                                    let q855 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 6 RankCircuits.Cash.Proof.eps)
                                    have q856 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q855
                                    let q857 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q855) 1 RankCircuits.Cash.Proof.eps
                                    have q858 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q857 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q859 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q857 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q860 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q840)
                                    have q861 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q859 q860
                                    have q862 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q856 q837 q854 q858 q861
                                    have q863 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q862)
                                    have q864 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q840) rfl
                                    have q865 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q857) (@Eq.refl Bool true)
                                    let q866 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q857
                                    have q867 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q840) q866
                                    have q868 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q864 q865 q867
                                    have q869 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q840 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                    let q870 := RankCircuits.Cash.Proof.node q831 q850
                                    have q871 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q869 (@RankCircuits.Cash.Proof.azr ℝ q4 q870)
                                    have q872 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q871 (@RankCircuits.Cash.Proof.aj ℝ q4 q870 q866)
                                    have q873 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q870 q866) q833
                                    have q874 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q872 q873
                                    have q875 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q853 (RankCircuits.Cash.Proof.heqMul _ _ _ q863 q868) q874
                                    let q877 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q316 3125 RankCircuits.Cash.Proof.eps)
                                    let q878 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q877) 1 RankCircuits.Cash.Proof.eps
                                    let q879 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q316 3124 RankCircuits.Cash.Proof.eps)
                                    let q880 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q879) 1 RankCircuits.Cash.Proof.eps
                                    let q881 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q880
                                    let q882 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q470 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q878)) q881
                                    have q883 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q879
                                    have q884 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q877
                                    have q885 := RankCircuits.Cash.Proof.preB q316 _ _ _ 3124 1 q16
                                    have q886 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q885 rfl
                                    have q887 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q880 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let q888 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q878
                                    have q889 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q472 (@RankCircuits.Cash.Proof.azl ℝ q4 q888)
                                    have q890 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q889 q887 (@RankCircuits.Cash.Proof.azr ℝ q4 q888)
                                    have q891 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q883 q466 q884 q886 (@RankCircuits.Cash.Proof.ajs ℝ q4 q881 q470) q890
                                    have q894 := RankCircuits.Cash.Proof.preB q316 _ _ _ 1562 1562 q16
                                    have q895 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q894 rfl
                                    have q898 := RankCircuits.Cash.Proof.preB q316 _ _ _ 780 1 q16
                                    have q899 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q898 rfl
                                    have q902 := RankCircuits.Cash.Proof.preB q316 _ _ _ 195 195 q16
                                    have q903 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q902 rfl
                                    let q905 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q316 195 RankCircuits.Cash.Proof.eps)
                                    have q906 := RankCircuits.Cash.Proof.preB q316 _ _ _ 194 1 q16
                                    have q907 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q906 rfl
                                    let q909 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q316 194 RankCircuits.Cash.Proof.eps)
                                    have q910 := RankCircuits.Cash.Proof.preB q316 _ _ _ 97 97 q16
                                    have q911 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q910 rfl
                                    have q913 := fun (q908 : RankCircuits.Cash.L.D q909 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q911 _ _ _ (RankCircuits.Cash.L.refute _ _ q582) (RankCircuits.Cash.L.refute _ _ q582) q908 rfl
                                    have q915 := fun (q904 : RankCircuits.Cash.L.D q905 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q907 _ _ _ (RankCircuits.Cash.L.refute _ _ q913) (RankCircuits.Cash.L.refute _ _ q566) q904 rfl
                                    have q917 := fun (q901 : RankCircuits.Cash.L.D q795 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q903 _ _ _ (RankCircuits.Cash.L.refute _ _ q915) (RankCircuits.Cash.L.refute _ _ q915) q901 rfl
                                    have q919 := fun (q900 : RankCircuits.Cash.L.D q797 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q794 _ _ _ (RankCircuits.Cash.L.refute _ _ q917) (RankCircuits.Cash.L.refute _ _ q917) q900 rfl
                                    have q921 := fun (q897 : RankCircuits.Cash.L.D q319 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q899 _ _ _ (RankCircuits.Cash.L.refute _ _ q919) (RankCircuits.Cash.L.refute _ _ q566) q897 rfl
                                    have q923 := fun (q896 : RankCircuits.Cash.L.D q321 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q318 _ _ _ (RankCircuits.Cash.L.refute _ _ q921) (RankCircuits.Cash.L.refute _ _ q921) q896 rfl
                                    have q925 := fun (q893 : RankCircuits.Cash.L.D q879 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q895 _ _ _ (RankCircuits.Cash.L.refute _ _ q923) (RankCircuits.Cash.L.refute _ _ q923) q893 rfl
                                    have q927 := fun (q892 : RankCircuits.Cash.L.D q877 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q886 _ _ _ (RankCircuits.Cash.L.refute _ _ q925) (RankCircuits.Cash.L.refute _ _ q566) q892 rfl
                                    have q928 := @RankCircuits.Cash.L.weaken ℝ _ q877 1 3 rfl (RankCircuits.Cash.L.refute _ _ q927)
                                    have q929 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q880 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q930 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q461 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q931 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q878 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q932 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q930 q931 q132
                                    have q933 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q932 q929 q132
                                    have q935 := fun (q876 : RankCircuits.Cash.L.D q882 3) => RankCircuits.Cash.L.orClash _ _ _ _ q891 q928 (RankCircuits.Cash.L.negD _ _ _ q933 q876)
                                    have q936 := @RankCircuits.Cash.L.unpackD ℝ q4 q882 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q935)
                                    have q937 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320003168, 0⟩) (⟨0, 320003168, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q880) rfl
                                    have q938 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320003168, 0⟩) (⟨0, 320003168, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q461) rfl
                                    have q939 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 320003168, 0⟩) (⟨320003168, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q878) rfl
                                    have q940 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q938 q939 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    let q941 := RankCircuits.Cash.Proof.leaf ⟨0, 320003168, 0⟩ q461
                                    let q942 := RankCircuits.Cash.Proof.leaf ⟨320003168, 0, 0⟩ q878
                                    let q943 := RankCircuits.Cash.Proof.leaf ⟨0, 320003168, 0⟩ q880
                                    have q944 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q941 q942) q943
                                    have q945 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q940 q937 q944
                                    let q946 := RankCircuits.Cash.Proof.node q870 q942
                                    have q947 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q870 q942) (@RankCircuits.Cash.Proof.aj ℝ q4 q941 q946)
                                    let q948 := RankCircuits.Cash.Proof.node q941 q946
                                    have q949 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q947 (@RankCircuits.Cash.Proof.aj ℝ q4 q948 q866)
                                    have q950 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q948 q866) (RankCircuits.Cash.Proof.node q833 q943)
                                    have q951 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q949 (@RankCircuits.Cash.Proof.aj ℝ q4 q833 q943) q950
                                    have q952 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q875 (RankCircuits.Cash.Proof.heqMul _ _ _ q936 q945) q951
                                    let q953 := RankCircuits.Cash.Proof.node q790 q809
                                    let q954 := RankCircuits.Cash.Proof.node q953 q946
                                    have q955 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q953 q946) (@RankCircuits.Cash.Proof.aj ℝ q4 q941 q954)
                                    let q956 := RankCircuits.Cash.Proof.node q941 q954
                                    have q957 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q955 (@RankCircuits.Cash.Proof.aj ℝ q4 q956 q866)
                                    let q958 := RankCircuits.Cash.Proof.node q943 q810
                                    have q959 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q810 q943) (@RankCircuits.Cash.Proof.aj ℝ q4 q791 q958)
                                    let q960 := RankCircuits.Cash.Proof.node q791 q958
                                    have q961 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q959 (@RankCircuits.Cash.Proof.aj ℝ q4 q833 q960)
                                    have q962 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q956 q866) (RankCircuits.Cash.Proof.node q833 q960)
                                    have q963 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q957 q961 q962
                                    have q964 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q812 q952 q963
                                    have q965 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q461 (⟨989769798624, 0, 0⟩) (⟨0, 320003168, 0⟩) (⟨989449795456, 0, 0⟩) rfl
                                    let q966 := RankCircuits.Cash.Proof.leaf ⟨989449795456, 0, 0⟩ q461
                                    have q967 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q965 (@RankCircuits.Cash.Proof.aj ℝ q4 q673 q966)
                                    let q968 := RankCircuits.Cash.Proof.node q673 q966
                                    have q969 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q967 (@RankCircuits.Cash.Proof.aj ℝ q4 q968 q742)
                                    let q970 := RankCircuits.Cash.Proof.node q968 q742
                                    have q971 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q969 (@RankCircuits.Cash.Proof.aj ℝ q4 q768 q970)
                                    have q972 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q643 (⟨0, 1280000, 0⟩) (⟨1280000, 0, 0⟩) rfl
                                    have q973 := @RankCircuits.Cash.Proof.right0 ℝ _ q831 q850 q654 RankCircuits.Cash.Proof.z q850 q972 (@RankCircuits.Cash.Proof.azl ℝ q4 q850)
                                    let q974 := RankCircuits.Cash.Proof.node q850 q942
                                    have q975 := @RankCircuits.Cash.Proof.right0 ℝ _ q870 q942 q654 q850 q974 q973 (@RankCircuits.Cash.Proof.aj ℝ q4 q850 q942)
                                    have q976 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q975 (@RankCircuits.Cash.Proof.aj ℝ q4 q953 q974)
                                    have q977 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q971 q976 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    let q978 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q768 q970) (RankCircuits.Cash.Proof.node q953 q974)
                                    have q979 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q977 (@RankCircuits.Cash.Proof.aj ℝ q4 q625 q978)
                                    let q980 := RankCircuits.Cash.Proof.node q724 q866
                                    have q981 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1000009900000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q980
                                    have q982 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q724 q866) q981
                                    let q983 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000009900000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q980
                                    have q984 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q982 (@RankCircuits.Cash.Proof.aj ℝ q4 q749 q983)
                                    let q985 := RankCircuits.Cash.Proof.node q625 q978
                                    let q986 := RankCircuits.Cash.Proof.node q749 q983
                                    have q987 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q979 q984 (@RankCircuits.Cash.Proof.aj ℝ q4 q985 q986)
                                    have q988 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q395 (⟨0, 5120000, 0⟩) (⟨0, 1280000, 0⟩) (⟨0, 6400000, 0⟩) rfl
                                    let q989 := RankCircuits.Cash.Proof.leaf ⟨0, 6400000, 0⟩ q395
                                    let q990 := RankCircuits.Cash.Proof.node q832 q593
                                    have q991 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q988 (@RankCircuits.Cash.Proof.ajs ℝ q4 q593 q832) (@RankCircuits.Cash.Proof.aj ℝ q4 q989 q990)
                                    let q992 := RankCircuits.Cash.Proof.node q989 q990
                                    have q993 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q991 (@RankCircuits.Cash.Proof.aj ℝ q4 q992 q960)
                                    have q994 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q985 q986) (RankCircuits.Cash.Proof.node q992 q960)
                                    have q995 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q987 q993 q994
                                    have q996 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q779 q964 q995
                                    have q997 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q369 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
                                    have q998 := @RankCircuits.Cash.Proof.left1 ℝ _ q360 q376 q452 RankCircuits.Cash.Proof.z q360 q997 (@RankCircuits.Cash.Proof.azr ℝ q4 q360)
                                    have q999 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨4275089272927129487406117861, 0, 4464249⟩) (⟨0, 4275089272927129487406117861, 4464249⟩) rfl
                                    have q1000 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨4275089272927129487406117861, 0, 4464249⟩ RankCircuits.Cash.Proof.eps) q333 (RankCircuits.Cash.Proof.leaf
                                      ⟨0, 4275089272927129487406117861, 4464249⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q333 q999 (@RankCircuits.Cash.Proof.azl ℝ q4 q333)
                                    have q1001 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1000 (@RankCircuits.Cash.Proof.aj ℝ q4 q333 q349)
                                    let q1002 := RankCircuits.Cash.Proof.node q333 q349
                                    have q1003 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1001 q998 (@RankCircuits.Cash.Proof.aj ℝ q4 q1002 q360)
                                    let q1004 := RankCircuits.Cash.Proof.node q1002 q360
                                    have q1005 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1003 (@RankCircuits.Cash.Proof.aj ℝ q4 q1004 q416)
                                    have q1006 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q394 (⟨0, 2560000, 0⟩) (⟨2560000, 0, 0⟩) rfl
                                    have q1007 := @RankCircuits.Cash.Proof.right0 ℝ _ q638 q653 q417 RankCircuits.Cash.Proof.z q653 q1006 (@RankCircuits.Cash.Proof.azl ℝ q4 q653)
                                    let q1008 := RankCircuits.Cash.Proof.node q653 q669
                                    have q1009 := @RankCircuits.Cash.Proof.right0 ℝ _ q672 q669 q417 q653 q1008 q1007 (@RankCircuits.Cash.Proof.aj ℝ q4 q653 q669)
                                    have q1010 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1009 (@RankCircuits.Cash.Proof.aj ℝ q4 q1008 q966)
                                    let q1011 := RankCircuits.Cash.Proof.node q1008 q966
                                    have q1012 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1010 (@RankCircuits.Cash.Proof.aj ℝ q4 q1011 q742)
                                    have q1013 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 24670600037646431127600000, 17856⟩) (⟨24670600286424894010000000, 0, 17856⟩) (⟨248778462882400000, 0, 17856⟩) rfl
                                    have q1014 := @RankCircuits.Cash.Proof.aj ℝ q4 q590 (RankCircuits.Cash.Proof.leaf ⟨248778462882400000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q1015 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1013 q1014
                                    let q1016 := RankCircuits.Cash.Proof.node q590 (RankCircuits.Cash.Proof.leaf ⟨248778462882400000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q1017 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1015 (@RankCircuits.Cash.Proof.aj ℝ q4 q453 q1016)
                                    let q1018 := RankCircuits.Cash.Proof.node q453 q1016
                                    let q1019 := RankCircuits.Cash.Proof.node q1011 q742
                                    have q1020 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1017 q1012 (@RankCircuits.Cash.Proof.aj ℝ q4 q1018 q1019)
                                    have q1021 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q339 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                    have q1022 := @RankCircuits.Cash.Proof.right0 ℝ _ q790 q809 q350 RankCircuits.Cash.Proof.z q809 q1021 (@RankCircuits.Cash.Proof.azl ℝ q4 q809)
                                    let q1023 := RankCircuits.Cash.Proof.node q809 q974
                                    have q1024 := @RankCircuits.Cash.Proof.right0 ℝ _ q953 q974 q350 q809 q1023 q1022 (@RankCircuits.Cash.Proof.aj ℝ q4 q809 q974)
                                    let q1025 := RankCircuits.Cash.Proof.node q1018 q1019
                                    have q1026 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1020 q1024 (@RankCircuits.Cash.Proof.aj ℝ q4 q1025 q1023)
                                    have q1027 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1005 q1026 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    let q1028 := RankCircuits.Cash.Proof.node q739 q334
                                    have q1029 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q334 q739) (@RankCircuits.Cash.Proof.aj ℝ q4 q1028 q670)
                                    let q1030 := RankCircuits.Cash.Proof.node q1028 q670
                                    have q1031 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1029 (@RankCircuits.Cash.Proof.aj ℝ q4 q1030 q983)
                                    let q1032 := RankCircuits.Cash.Proof.node q1004 q416
                                    have q1033 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1032 (RankCircuits.Cash.Proof.node q1025 q1023)) (RankCircuits.Cash.Proof.node q1030 q983)
                                    have q1034 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1027 q1031 q1033
                                    have q1035 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q395 (⟨0, 2560000, 0⟩) (⟨0, 6400000, 0⟩) (⟨0, 8960000, 0⟩) rfl
                                    let q1036 := RankCircuits.Cash.Proof.node q377 q832
                                    have q1037 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q377 q832) (@RankCircuits.Cash.Proof.aj ℝ q4 q1036 q593)
                                    let q1038 := RankCircuits.Cash.Proof.node q1036 q593
                                    have q1039 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1037 (@RankCircuits.Cash.Proof.aj ℝ q4 q361 q1038)
                                    let q1040 := RankCircuits.Cash.Proof.leaf ⟨0, 8960000, 0⟩ q395
                                    let q1041 := RankCircuits.Cash.Proof.node q361 q1038
                                    have q1042 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1035 q1039 (@RankCircuits.Cash.Proof.aj ℝ q4 q1040 q1041)
                                    have q1043 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1040 q1041) q960
                                    have q1044 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1042 q1043
                                    have q1045 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1034 q1044 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q1046 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q432 q996 q1045
                                    let q1048 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q728
                                    let q1049 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q64) 1 RankCircuits.Cash.Proof.eps
                                    let q1050 := RankCircuits.Cash.Proof.node q1048 (RankCircuits.Cash.Proof.node q227 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1049))
                                    have q1051 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q64
                                    let q1052 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1049
                                    have q1053 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1049 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q1054 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q225 q1053 q132
                                    have q1055 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1054 (@RankCircuits.Cash.Proof.azr ℝ q4 q1048)
                                    have q1056 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1051 q75 q726 q62 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1052 q222) q1055
                                    have q1057 := @RankCircuits.Cash.L.weaken ℝ _ q61 1 3 rfl (RankCircuits.Cash.L.refute _ _ q239)
                                    have q1059 := fun (q1047 : RankCircuits.Cash.L.D q1050 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1056 q1057 q1047
                                    have q1060 := @RankCircuits.Cash.L.unpackD ℝ q4 q1050 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1059)
                                    have q1061 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q728) rfl
                                    have q1062 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q221) rfl
                                    have q1063 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1049) rfl
                                    have q1064 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1062 q1063 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    let q1065 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q728
                                    let q1066 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q221
                                    let q1067 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q1049
                                    have q1068 := @RankCircuits.Cash.Proof.aj ℝ q4 q1065 (RankCircuits.Cash.Proof.node q1066 q1067)
                                    have q1069 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1061 q1064 q1068
                                    have q1070 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q495
                                    have q1071 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q492
                                    let q1072 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q495) 1 RankCircuits.Cash.Proof.eps
                                    have q1073 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1072 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1074 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1072 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q1075 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q492) 1 RankCircuits.Cash.Proof.eps
                                    let q1076 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1075
                                    have q1077 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1074 (@RankCircuits.Cash.Proof.azr ℝ q4 q1076)
                                    have q1078 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1070 q1071 q493 q1073 q1077
                                    have q1079 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1078)
                                    have q1080 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨163841622016, 0, 0⟩) (⟨163841622016, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1075) (@Eq.refl Bool true)
                                    have q1081 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨163841622016, 0, 0⟩) (⟨0, 327683244032, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1072) (@Eq.refl Bool true)
                                    let q1082 := RankCircuits.Cash.Proof.leaf ⟨163841622016, 0, 0⟩ q1075
                                    let q1083 := RankCircuits.Cash.Proof.leaf ⟨0, 327683244032, 0⟩ q1072
                                    have q1084 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1080 q1081 (@RankCircuits.Cash.Proof.aj ℝ q4 q1082 q1083)
                                    have q1085 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1060 q1069) (RankCircuits.Cash.Proof.heqMul _ _ _ q1079 q1084)
                                      (@RankCircuits.Cash.Proof.both ℝ _ q1065 _ q1082 q1083 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1065 q1082) (@RankCircuits.Cash.Proof.left1 ℝ _ q1066 q1067 q1083 _ _
                                      (@RankCircuits.Cash.Proof.ajs ℝ _ q1067 q1083) (@RankCircuits.Cash.Proof.aj ℝ _ q1066 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    let q1086 := q2 ^ 100
                                    have q1087 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q1086))
                                    have q1088 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q1086)
                                    let q1089 := RankCircuits.Cash.Proof.pre (Real.log q1086) 1 RankCircuits.Cash.Proof.eps
                                    have q1090 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1089 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1091 := RankCircuits.Cash.Proof.normNeg _ _ _ q1088 q1090
                                    have q1092 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q1086⁻¹)
                                    let q1093 := RankCircuits.Cash.Proof.pre (Real.log q1086⁻¹) 1 RankCircuits.Cash.Proof.eps
                                    have q1094 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1093 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1095 := RankCircuits.Cash.Proof.normNeg _ _ _ q1092 q1094
                                    let q1096 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1089
                                    let q1097 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1093
                                    have q1098 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1091 q1095 (@RankCircuits.Cash.Proof.aj ℝ q4 q1096 q1097)
                                    have q1099 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q1098 q1087
                                    have q1100 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1089 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q1101 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1093 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let q1102 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1089
                                    let q1103 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1093
                                    have q1104 := @RankCircuits.Cash.Proof.both ℝ _ q1096 q1097 q1102 q1103 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1100 q1101 q132
                                    have q1105 := RankCircuits.Cash.L.negD _ _ 4 q1104 (RankCircuits.Cash.L.packD _ _ q1099)
                                    have q1106 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1102 q1103) RankCircuits.Cash.Proof.Kind.eq q1105
                                    have q1107 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1085 q1106 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1102 q1103 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1102)
                                      (@RankCircuits.Cash.Proof.left0 ℝ _ q1066 _ q1103 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1066 q1103) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    have q1108 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q498
                                    have q1109 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q461 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1110 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q461 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q1111 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q498) 1 RankCircuits.Cash.Proof.eps
                                    let q1112 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1111
                                    have q1113 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1110 (@RankCircuits.Cash.Proof.azl ℝ q4 q1112)
                                    have q1114 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q466 q1108 q499 q1109 q1113
                                    have q1115 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1116 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1110 q1115 q132
                                    have q1117 := RankCircuits.Cash.L.negD _ _ 4 q1116 (RankCircuits.Cash.L.packD _ _ q1114)
                                    have q1118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q461) rfl
                                    have q1119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1111) rfl
                                    have q1120 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1118 q1119 (@RankCircuits.Cash.Proof.aj ℝ _ q470 _)
                                    have q1121 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q433 q1120 q1117
                                    have q1122 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q470 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1111)) RankCircuits.Cash.Proof.Kind.eq q1121
                                    have q1123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 655366488064, 0⟩) (⟨0, 655366488064, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q461) rfl
                                    have q1124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 655366488064, 0⟩) (⟨327683244032, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1111) rfl
                                    have q1125 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1123 q1124 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q1126 := RankCircuits.Cash.Proof.preB q316 _ _ _ 12500 12500 q16
                                    have q1127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1126 rfl
                                    let q1128 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q316 12500 RankCircuits.Cash.Proof.eps)
                                    have q1129 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1128
                                    let q1130 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q316 25000 RankCircuits.Cash.Proof.eps)
                                    have q1131 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1130
                                    let q1132 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1128) 1 RankCircuits.Cash.Proof.eps
                                    have q1133 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1132 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1134 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1132 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q1135 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1130) 1 RankCircuits.Cash.Proof.eps
                                    let q1136 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1135
                                    have q1137 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1134 (@RankCircuits.Cash.Proof.azr ℝ q4 q1136)
                                    have q1138 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1129 q1131 q1127 q1133 q1137
                                    have q1139 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1138)
                                    have q1140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40000396, 0, 0⟩) (⟨40000396, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1135) (@Eq.refl Bool true)
                                    have q1141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨40000396, 0, 0⟩) (⟨0, 80000792, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1132) (@Eq.refl Bool true)
                                    let q1142 := RankCircuits.Cash.Proof.leaf ⟨40000396, 0, 0⟩ q1135
                                    let q1143 := RankCircuits.Cash.Proof.leaf ⟨0, 80000792, 0⟩ q1132
                                    have q1144 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1140 q1141 (@RankCircuits.Cash.Proof.aj ℝ q4 q1142 q1143)
                                    let q1146 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 25 RankCircuits.Cash.Proof.eps)
                                    let q1147 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1146) 1 RankCircuits.Cash.Proof.eps
                                    let q1148 := RankCircuits.Cash.Proof.pre (Real.log q2) 1 RankCircuits.Cash.Proof.eps
                                    let q1149 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1148
                                    let q1150 := RankCircuits.Cash.Proof.node q844 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1147) q1149)
                                    have q1151 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1146
                                    have q1152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 24 1 q16) rfl
                                    have q1153 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q2)
                                    have q1154 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q1153
                                    have q1155 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q843 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q1156 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1148 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let q1157 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1147
                                    have q1158 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1156 (@RankCircuits.Cash.Proof.azr ℝ q4 q1157)
                                    have q1159 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1155 q1158 (@RankCircuits.Cash.Proof.azl ℝ q4 q1157)
                                    have q1160 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q839 q1154 q1151 q1152 (@RankCircuits.Cash.Proof.aj ℝ q4 q844 q1149) q1159
                                    have q1165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q16) rfl
                                    let q1167 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps)
                                    have q1168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q16) rfl
                                    let q1170 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps)
                                    have q1171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q16) rfl
                                    have q1173 := fun (q1169 : RankCircuits.Cash.L.D q1170 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1171 1 1 _ (RankCircuits.Cash.L.packD _ _ q144) (RankCircuits.Cash.L.packD _ _ q144) q1169 rfl
                                    have q1175 := fun (q1166 : RankCircuits.Cash.L.D q1167 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1168 _ 1 _ (RankCircuits.Cash.L.refute _ _ q1173) (RankCircuits.Cash.L.packD _ _ q144) q1166 rfl
                                    have q1177 := fun (q1164 : RankCircuits.Cash.L.D q855 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1165 _ _ _ (RankCircuits.Cash.L.refute _ _ q1175) (RankCircuits.Cash.L.refute _ _ q1175) q1164 rfl
                                    have q1179 := fun (q1163 : RankCircuits.Cash.L.D q836 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q854 _ _ _ (RankCircuits.Cash.L.refute _ _ q1177) (RankCircuits.Cash.L.refute _ _ q1177) q1163 rfl
                                    have q1181 := fun (q1162 : RankCircuits.Cash.L.D q838 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q835 _ _ _ (RankCircuits.Cash.L.refute _ _ q1179) (RankCircuits.Cash.L.refute _ _ q1179) q1162 rfl
                                    have q1183 := fun (q1161 : RankCircuits.Cash.L.D q1146 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1152 _ 1 _ (RankCircuits.Cash.L.refute _ _ q1181) (RankCircuits.Cash.L.packD _ _ q144) q1161 rfl
                                    have q1184 := @RankCircuits.Cash.L.weaken ℝ _ q1146 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1183)
                                    have q1185 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q843 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1186 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1147 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q1187 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1148 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1188 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1186 q1187 q132
                                    have q1189 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1185 q1188 q132
                                    have q1191 := fun (q1145 : RankCircuits.Cash.L.D q1150 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1160 q1184 (RankCircuits.Cash.L.negD _ _ _ q1189 q1145)
                                    have q1192 := @RankCircuits.Cash.L.unpackD ℝ q4 q1150 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1191)
                                    have q1193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q843) rfl
                                    have q1194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1147) rfl
                                    have q1195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1148) rfl
                                    have q1196 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1194 q1195 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    let q1197 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q843
                                    let q1198 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q1147
                                    let q1199 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q1148
                                    have q1200 := @RankCircuits.Cash.Proof.aj ℝ q4 q1197 (RankCircuits.Cash.Proof.node q1198 q1199)
                                    have q1201 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1193 q1196 q1200
                                    have q1202 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1139 q1144) (RankCircuits.Cash.Proof.heqMul _ _ _ q1192 q1201)
                                      (@RankCircuits.Cash.Proof.right1 ℝ _ q1197 _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q1142 q1143 q1198 q1199 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1142 q1198)
                                      (@RankCircuits.Cash.Proof.aj ℝ _ q1143 q1199) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q1197 _))
                                    let q1203 := RankCircuits.Cash.Proof.leaf ⟨0, 655366488064, 0⟩ q461
                                    let q1204 := RankCircuits.Cash.Proof.leaf ⟨327683244032, 0, 0⟩ q1111
                                    let q1205 := RankCircuits.Cash.Proof.node q1204 q1142
                                    have q1206 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1204 q1142) (@RankCircuits.Cash.Proof.aj ℝ q4 q1205 q1198)
                                    let q1207 := RankCircuits.Cash.Proof.node q1205 q1198
                                    let q1208 := RankCircuits.Cash.Proof.node q1143 q1199
                                    have q1209 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1206 (@RankCircuits.Cash.Proof.aj ℝ q4 q1207 q1208)
                                    have q1210 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1203 q1197) (RankCircuits.Cash.Proof.node q1207 q1208)
                                    have q1211 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1203 q1197) q1209 q1210
                                    have q1212 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1122 q1125) q1202 q1211
                                    have q1213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 25 25 q16) rfl
                                    have q1214 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1147 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q1215 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 50 RankCircuits.Cash.Proof.eps)
                                    have q1216 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1215
                                    have q1217 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1147 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q1218 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1215) 1 RankCircuits.Cash.Proof.eps
                                    have q1219 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1218)
                                    have q1220 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1217 q1219
                                    have q1221 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1151 q1216 q1213 q1214 q1220
                                    have q1222 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1218 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1223 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1147) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1218) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1147)
                                      (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1218) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1217 q1222 q132
                                    have q1224 := RankCircuits.Cash.L.negD _ _ 4 q1223 (RankCircuits.Cash.L.packD _ _ q1221)
                                    have q1225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1147) rfl
                                    have q1226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1218) (@Eq.refl Bool true)
                                    let q1227 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1218
                                    have q1228 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1225 q1226 (@RankCircuits.Cash.Proof.aj ℝ q4 q1157 q1227)
                                    have q1229 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q433 q1228 q1224
                                    have q1230 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1157 q1227) RankCircuits.Cash.Proof.Kind.eq q1229
                                    have q1231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1147) rfl
                                    have q1232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1218) rfl
                                    let q1233 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1218
                                    have q1234 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q1147) q1233
                                    have q1235 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1231 q1232 q1234
                                    let q1237 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q470 q803) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q323)
                                    have q1238 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q802 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q1239 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q461) (RankCircuits.Cash.Proof.leaf
                                      ⟨0, 1, 0⟩ q802) q470 q803 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q472 q1238 q132
                                    have q1240 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q323)
                                    have q1241 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1239 q1240
                                    have q1242 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q798 q466 q320 q899 (@RankCircuits.Cash.Proof.ajs ℝ q4 q803 q470) q1241
                                    have q1243 := @RankCircuits.Cash.L.weaken ℝ _ q319 1 3 rfl (RankCircuits.Cash.L.refute _ _ q921)
                                    have q1244 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q323 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q1245 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q802 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1246 := @RankCircuits.Cash.Proof.both ℝ _ q470 q803 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q461) (RankCircuits.Cash.Proof.leaf
                                      ⟨0, 1, 0⟩ q802) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q930 q1245 q132
                                    have q1247 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1246 q1244 q132
                                    have q1249 := fun (q1236 : RankCircuits.Cash.L.D q1237 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1242 q1243 (RankCircuits.Cash.L.negD _ _ _ q1247 q1236)
                                    have q1250 := @RankCircuits.Cash.L.unpackD ℝ q4 q1237 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1249)
                                    have q1251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1280012672, 0⟩) (⟨1280012672, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q323) rfl
                                    have q1252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1280012672, 0⟩) (⟨0, 1280012672, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q461) rfl
                                    have q1253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1280012672, 0⟩) (⟨0, 1280012672, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q802) rfl
                                    let q1254 := RankCircuits.Cash.Proof.leaf ⟨0, 1280012672, 0⟩ q461
                                    let q1255 := RankCircuits.Cash.Proof.leaf ⟨0, 1280012672, 0⟩ q802
                                    have q1256 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1252 q1253 (@RankCircuits.Cash.Proof.aj ℝ q4 q1254 q1255)
                                    let q1257 := RankCircuits.Cash.Proof.leaf ⟨1280012672, 0, 0⟩ q323
                                    have q1258 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1254 q1255) q1257
                                    have q1259 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1256 q1251 q1258
                                    have q1260 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1230 q1235) (RankCircuits.Cash.Proof.heqMul _ _ _ q1250 q1259) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q1233 _ _ _
                                      (@RankCircuits.Cash.Proof.right1 ℝ _ _ q1257 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1257) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1233))
                                    have q1261 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1147 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                    have q1262 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q1147) q1257 q1198 RankCircuits.Cash.Proof.z q1257 q1261 (@RankCircuits.Cash.Proof.azl ℝ q4 q1257)
                                    have q1263 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1262 (@RankCircuits.Cash.Proof.aj ℝ q4 q1205 q1257)
                                    let q1264 := RankCircuits.Cash.Proof.node q1205 q1257
                                    have q1265 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1263 (@RankCircuits.Cash.Proof.aj ℝ q4 q1264 q1208)
                                    have q1266 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q461 (⟨0, 655366488064, 0⟩) (⟨0, 1280012672, 0⟩) (⟨0, 656646500736, 0⟩) rfl
                                    let q1267 := RankCircuits.Cash.Proof.leaf ⟨0, 656646500736, 0⟩ q461
                                    let q1268 := RankCircuits.Cash.Proof.node q1255 q1197
                                    have q1269 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1266 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1197 q1255) (@RankCircuits.Cash.Proof.aj ℝ q4 q1267 q1268)
                                    let q1270 := RankCircuits.Cash.Proof.node q1267 q1268
                                    let q1271 := RankCircuits.Cash.Proof.node q1264 q1208
                                    have q1272 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1269 q1265 (@RankCircuits.Cash.Proof.aj ℝ q4 q1270 q1271)
                                    have q1273 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1270 q1271) q1233
                                    have q1274 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1272 q1273
                                    have q1275 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1212 q1260 q1274
                                    let q1276 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1065 q1082) q1102
                                    let q1277 := RankCircuits.Cash.Proof.node q1276 q1264
                                    have q1278 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1276 q1264) (@RankCircuits.Cash.Proof.aj ℝ q4 q1277 q1208)
                                    let q1279 := RankCircuits.Cash.Proof.node q1277 q1208
                                    have q1280 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1278 (@RankCircuits.Cash.Proof.aj ℝ q4 q1270 q1279)
                                    let q1281 := RankCircuits.Cash.Proof.node q1066 q1103
                                    let q1282 := RankCircuits.Cash.Proof.node q1233 q1281
                                    let q1283 := RankCircuits.Cash.Proof.node q1083 q1067
                                    have q1284 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1281 q1233) (@RankCircuits.Cash.Proof.aj ℝ q4 q1282 q1283)
                                    have q1285 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1270 q1279) (RankCircuits.Cash.Proof.node q1282 q1283)
                                    have q1286 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1280 q1284 q1285
                                    have q1287 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1107 q1275 q1286
                                    have q1288 := RankCircuits.Cash.Proof.preB q316 _ _ _ 3125 3125 q16
                                    have q1289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1288 rfl
                                    have q1290 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q878 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q1291 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q316 6250 RankCircuits.Cash.Proof.eps)
                                    have q1292 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1291
                                    have q1293 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q878 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q1294 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1291) 1 RankCircuits.Cash.Proof.eps
                                    let q1295 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1294
                                    have q1296 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1293 (@RankCircuits.Cash.Proof.azl ℝ q4 q1295)
                                    have q1297 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q884 q1292 q1289 q1290 q1296
                                    have q1298 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1294 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1299 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1293 q1298 q132
                                    have q1300 := RankCircuits.Cash.L.negD _ _ 4 q1299 (RankCircuits.Cash.L.packD _ _ q1297)
                                    have q1301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q878) rfl
                                    have q1302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1294) rfl
                                    have q1303 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1301 q1302 (@RankCircuits.Cash.Proof.aj ℝ _ q888 _)
                                    have q1304 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q433 q1303 q1300
                                    have q1305 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q888 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1294)) RankCircuits.Cash.Proof.Kind.eq q1304
                                    have q1306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320003168, 0⟩) (⟨0, 320003168, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q878) rfl
                                    have q1307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 320003168, 0⟩) (⟨160001584, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1294) rfl
                                    have q1308 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1306 q1307 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q1309 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q221 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1310 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q221 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1311 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q659)
                                    have q1312 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1310 q1311
                                    have q1313 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q75 q657 q71 q1309 q1312
                                    have q1314 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1313)
                                    have q1315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q659) rfl
                                    have q1316 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4096, 0, 0⟩) (⟨0, 8192, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q221) rfl
                                    let q1317 := RankCircuits.Cash.Proof.leaf ⟨4096, 0, 0⟩ q659
                                    have q1318 := @RankCircuits.Cash.Proof.aj ℝ q4 q1317 (RankCircuits.Cash.Proof.leaf ⟨0, 8192, 0⟩ q221)
                                    have q1319 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1315 q1316 q1318
                                    have q1320 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1305 q1308) (RankCircuits.Cash.Proof.heqMul _ _ _ q1314 q1319)
                                      (@RankCircuits.Cash.Proof.right0 ℝ _ q1317 _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q1317 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1317) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    let q1321 := RankCircuits.Cash.Proof.leaf ⟨0, 320003168, 0⟩ q878
                                    let q1322 := RankCircuits.Cash.Proof.node q1197 q1321
                                    have q1323 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1197 q1321) (@RankCircuits.Cash.Proof.aj ℝ q4 q1255 q1322)
                                    let q1324 := RankCircuits.Cash.Proof.node q1255 q1322
                                    have q1325 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1323 (@RankCircuits.Cash.Proof.aj ℝ q4 q1267 q1324)
                                    let q1326 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨160001584, 0, 0⟩ q1294) q1317
                                    let q1327 := RankCircuits.Cash.Proof.node q1277 q1326
                                    have q1328 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1277 q1326) (@RankCircuits.Cash.Proof.aj ℝ q4 q1327 q1208)
                                    have q1329 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1267 q1324) (RankCircuits.Cash.Proof.node q1327 q1208)
                                    have q1330 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1325 q1328 q1329
                                    have q1331 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q221 (⟨0, 1024, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 9216, 0⟩) rfl
                                    have q1332 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1331 (@RankCircuits.Cash.Proof.aj ℝ _ _ q1103)
                                    let q1333 := RankCircuits.Cash.Proof.leaf ⟨0, 9216, 0⟩ q221
                                    let q1334 := RankCircuits.Cash.Proof.node q1333 q1103
                                    have q1335 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1332 (@RankCircuits.Cash.Proof.aj ℝ q4 q1233 q1334)
                                    have q1336 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1233 q1334) q1283
                                    have q1337 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1335 q1336
                                    have q1338 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1330 q1337 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q1339 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1287 q1320 q1338
                                    have q1340 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q489
                                    have q1341 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q485
                                    let q1342 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q489) 1 RankCircuits.Cash.Proof.eps
                                    have q1343 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1342 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1344 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1342 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q1345 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q485) 1 RankCircuits.Cash.Proof.eps
                                    let q1346 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1345
                                    have q1347 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1344 (@RankCircuits.Cash.Proof.azr ℝ q4 q1346)
                                    have q1348 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1340 q1341 q487 q1343 q1347
                                    have q1349 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1348)
                                    have q1350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40960405504, 0, 0⟩) (⟨40960405504, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1345) (@Eq.refl Bool true)
                                    have q1351 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨40960405504, 0, 0⟩) (⟨0, 81920811008, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1342) (@Eq.refl Bool true)
                                    let q1352 := RankCircuits.Cash.Proof.leaf ⟨40960405504, 0, 0⟩ q1345
                                    let q1353 := RankCircuits.Cash.Proof.leaf ⟨0, 81920811008, 0⟩ q1342
                                    have q1354 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1350 q1351 (@RankCircuits.Cash.Proof.aj ℝ q4 q1352 q1353)
                                    let q1356 := q1086⁻¹
                                    let q1357 := RankCircuits.Cash.Proof.pre q1356 1 RankCircuits.Cash.Proof.eps
                                    let q1358 := RankCircuits.Cash.Proof.pre q10 1 q1357
                                    let q1359 := RankCircuits.Cash.Proof.pre q2 1 q1358
                                    let q1360 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1359
                                    let q1361 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1360) 1 RankCircuits.Cash.Proof.eps
                                    let q1362 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1361
                                    let q1363 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q10 2 RankCircuits.Cash.Proof.eps)
                                    let q1364 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1363) 1 RankCircuits.Cash.Proof.eps
                                    let q1365 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1364
                                    have q1366 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1363
                                    have q1367 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1360
                                    have q1369 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q1358)
                                    have q1370 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1369 rfl
                                    let q1372 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1358
                                    have q1373 := RankCircuits.Cash.Proof.preL q10 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q1357)
                                    have q1374 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1373 rfl
                                    have q1375 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q10 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q10)
                                      (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q132) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.right (And.right q212))
                                    have q1377 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q4 q1086)
                                    have q1383 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q2 2 q1170 _ q1167 (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 1 _ q1170
                                      (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2)) q1171) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q1168) q1165
                                    have q1384 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1383 q854
                                    have q1385 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1384 q835
                                    have q1386 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1385 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q1152
                                    have q1387 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1386 q1213
                                    have q1388 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 50 50 q16) rfl
                                    have q1389 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1387 q1388
                                    have q1390 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q2 100 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1391 := RankCircuits.Cash.Proof.normNeg _ _ _ q1389 q1390
                                    have q1392 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q1391 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                    have q1397 := fun (q1395 : RankCircuits.Cash.L.D q1215 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1213 _ _ _ (RankCircuits.Cash.L.refute _ _ q1183) (RankCircuits.Cash.L.refute _ _ q1183) q1395 rfl
                                    have q1399 := fun (q1394 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 100 RankCircuits.Cash.Proof.eps)) 6) =>
                                      RankCircuits.Cash.L.Product.conflict _ _ _ q1388 _ _ _ (RankCircuits.Cash.L.refute _ _ q1397) (RankCircuits.Cash.L.refute _ _ q1397) q1394 rfl
                                    have q1400 := RankCircuits.Cash.L.negD _ _ _ q1390 (RankCircuits.Cash.L.refute _ _ q1399)
                                    have q1402 := fun (q1382 : q1086 ≤ 0) => have q1393 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q1392 q1382 :); have q1401 := (RankCircuits.Cash.L.intersect _ 5 2
                                      (RankCircuits.Cash.L.packD _ _ q1393) q1400 :); (RankCircuits.Cash.L.botD _ q1401 :)
                                    have q1403 := fun (q1376 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1357) 6) => have q1381 := (fun (q1378 : 0 < q1356) =>
                                      have q1379 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q1356 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q1356) q133
                                      (@RankCircuits.Cash.Proof.azr ℝ _ _)) q1378 :); have q1380 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q1379) q1376 :); (RankCircuits.Cash.L.botD _ q1380 :) :);
                                      (Or.elim (And.left (And.right q1377)) q1381 q1402 :)
                                    have q1405 := fun (q1371 : RankCircuits.Cash.L.D q1372 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1374 1 _ _ (RankCircuits.Cash.L.packD _ _ q1375) (RankCircuits.Cash.L.refute _ _ q1403) q1371 rfl
                                    have q1407 := fun (q1368 : RankCircuits.Cash.L.D q1360 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1370 1 _ _ (RankCircuits.Cash.L.packD _ _ q144) (RankCircuits.Cash.L.refute _ _ q1405) q1368
                                      (@Eq.refl Bool true)
                                    have q1408 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) (@Eq.trans ℝ _ _ q1372 (@RankCircuits.Cash.Rules.div_rule ℝ _ q10 q1086)
                                      (@RankCircuits.Cash.Proof.normMul ℝ _ q10 q1356 _ _ q1372 (@RankCircuits.Cash.Proof.normAtom ℝ _ q10) (@RankCircuits.Cash.Proof.normAtom ℝ _ q1356) q1374)) q1370
                                    have q1409 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1359 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1410 := @RankCircuits.Cash.Proof.normNeg ℝ _ (q2 * (q10 / q1086)) q1360 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1359) q1408 q1409
                                    have q1411 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q10 _ _ _ 1 1 q16) rfl
                                    have q1412 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q10 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q10)) q1411
                                    have q1413 := @RankCircuits.Cash.Proof.aj ℝ q4 q1363 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1359)
                                    have q1414 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1412 q1410 q1413
                                    have q1416 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1359 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q1417 := @RankCircuits.Cash.Proof.left1 ℝ _ q1363 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1359) q1360 RankCircuits.Cash.Proof.z q1363 q1416 (@RankCircuits.Cash.Proof.azr ℝ q4 q1363)
                                    have q1418 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1361 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let q1419 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1364
                                    have q1420 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1418 (@RankCircuits.Cash.Proof.azl ℝ q4 q1419)
                                    have q1421 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1361 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1422 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1364 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q1423 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1421 q1422 q132
                                    let q1427 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1361
                                    have q1429 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 248775⟩) rfl
                                    have q1430 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    have q1431 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q1430 rfl
                                    have q1432 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    have q1433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q1432 (@Eq.refl Bool true)
                                    have q1434 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                    have q1435 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q1436 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1434 q1435
                                    have q1437 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q300 q513 q505 q515 q1431 q1433 q1436 (@Eq.refl Bool true)
                                    have q1438 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨17857, 0, 0⟩) (⟨0, 17857, 0⟩) rfl
                                    have q1439 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1434 q1438 q132
                                    have q1440 := RankCircuits.Cash.L.negD _ _ 1 q1439 (RankCircuits.Cash.L.packD _ _ q1437)
                                    have q1441 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) q306 rfl
                                    have q1442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) q549 rfl
                                    have q1443 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q1444 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1441 q1442 q1443
                                    have q1445 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q1429 q1444 q1440
                                    have q1446 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 17857, 248775⟩) (⟨17857, 0, 248775⟩) rfl
                                    have q1447 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q553 q1446 q132
                                    have q1448 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q1447 q1445)
                                    have q1449 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨248778462882400000, 0, 17856⟩) rfl
                                    have q1450 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨248778462882400000, 0, 17856⟩) (⟨0, 248778462882400000, 17856⟩) q306 rfl
                                    have q1451 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨248778462882400000, 0, 17856⟩) (⟨1000009900000, 0, 0⟩) q549 rfl
                                    have q1452 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 248778462882400000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1000009900000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q1453 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1450 q1451 q1452
                                    have q1454 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1448 q1449 q1453
                                    have q1456 := RankCircuits.Cash.Proof.preB q316 _ _ _ 6250 6250 q16
                                    have q1457 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1456 rfl
                                    have q1458 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1294 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1459 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1294 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1460 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1132)
                                    have q1461 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1459 q1460
                                    have q1462 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1292 q1129 q1457 q1458 q1461
                                    have q1463 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1132 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1464 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1294) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1132) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1294)
                                      (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1132) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1459 q1463 q132
                                    have q1465 := RankCircuits.Cash.L.negD _ _ 4 q1464 (RankCircuits.Cash.L.packD _ _ q1462)
                                    have q1466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1294) rfl
                                    have q1467 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1132) rfl
                                    let q1468 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1132
                                    have q1469 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1466 q1467 (@RankCircuits.Cash.Proof.aj ℝ q4 q1295 q1468)
                                    have q1470 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q433 q1469 q1465
                                    have q1471 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1295 q1468) RankCircuits.Cash.Proof.Kind.eq q1470
                                    have q1472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 160001584, 0⟩) (⟨0, 160001584, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1294) rfl
                                    have q1473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 160001584, 0⟩) (⟨80000792, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1132) rfl
                                    let q1474 := RankCircuits.Cash.Proof.leaf ⟨0, 160001584, 0⟩ q1294
                                    let q1475 := RankCircuits.Cash.Proof.leaf ⟨80000792, 0, 0⟩ q1132
                                    have q1476 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1472 q1473 (@RankCircuits.Cash.Proof.aj ℝ q4 q1474 q1475)
                                    let q1478 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1419 (RankCircuits.Cash.Proof.leaf ⟨1000009900000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q1475
                                    let q1479 := RankCircuits.Cash.Proof.node q1427 q1474
                                    let q1480 := RankCircuits.Cash.Proof.node q1352 q1478
                                    have q1481 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1352 q1478) (@RankCircuits.Cash.Proof.aj ℝ q4 q1479 q1480)
                                    let q1482 := RankCircuits.Cash.Proof.node q1479 q1480
                                    have q1483 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 248778462882400000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1482
                                    have q1484 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1481 q1483
                                    have q1485 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 248778462882400000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1482) q1353
                                    have q1486 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1484 q1485
                                    have q1488 := RankCircuits.Cash.Proof.preB q316 _ _ _ 25000 25000 q16
                                    have q1489 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1488 rfl
                                    have q1490 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1135 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1491 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1135 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1492 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q713)
                                    have q1493 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1491 q1492
                                    have q1494 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1131 q709 q1489 q1490 q1493
                                    have q1495 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q713 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1496 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1135) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q713) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1135)
                                      (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q713) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1491 q1495 q132
                                    have q1497 := RankCircuits.Cash.L.negD _ _ 4 q1496 (RankCircuits.Cash.L.packD _ _ q1494)
                                    have q1498 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1135) rfl
                                    have q1499 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q713) rfl
                                    let q1500 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q713
                                    have q1501 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1498 q1499 (@RankCircuits.Cash.Proof.aj ℝ q4 q1136 q1500)
                                    have q1502 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q433 q1501 q1497
                                    have q1503 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1136 q1500) RankCircuits.Cash.Proof.Kind.eq q1502
                                    have q1504 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40000396, 0⟩) (⟨0, 40000396, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1135) rfl
                                    have q1505 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 40000396, 0⟩) (⟨20000198, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q713) rfl
                                    let q1506 := RankCircuits.Cash.Proof.leaf ⟨0, 40000396, 0⟩ q1135
                                    let q1507 := RankCircuits.Cash.Proof.leaf ⟨20000198, 0, 0⟩ q713
                                    have q1508 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1504 q1505 (@RankCircuits.Cash.Proof.aj ℝ q4 q1506 q1507)
                                    have q1509 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1167
                                    let q1510 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1167) 1 RankCircuits.Cash.Proof.eps
                                    have q1511 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1510 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1512 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1510 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1513 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q857)
                                    have q1514 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1512 q1513
                                    have q1515 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1509 q856 q1165 q1511 q1514
                                    have q1516 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1515)
                                    have q1517 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q857) rfl
                                    have q1518 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 16, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1510) (@Eq.refl Bool true)
                                    let q1519 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q857
                                    let q1520 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q1510
                                    have q1521 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1517 q1518 (@RankCircuits.Cash.Proof.aj ℝ q4 q1519 q1520)
                                    have q1522 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1503 q1508) (RankCircuits.Cash.Proof.heqMul _ _ _ q1516 q1521)
                                      (@RankCircuits.Cash.Proof.right0 ℝ _ q1519 q1520 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q1506 q1507 q1519 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1507 q1519) (@RankCircuits.Cash.Proof.aj ℝ _ q1506 _))
                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ q1520))
                                    let q1523 := RankCircuits.Cash.Proof.pre (Real.log q10) 1 RankCircuits.Cash.Proof.eps
                                    have q1524 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1523 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1525 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q10)
                                    have q1526 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q10) q1525
                                    have q1527 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1523 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q1528 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1523
                                    let q1529 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1523
                                    have q1530 := @RankCircuits.Cash.Proof.left1 ℝ _ q1419 q1528 q1529 RankCircuits.Cash.Proof.z q1419 q1527 (@RankCircuits.Cash.Proof.azr ℝ q4 q1419)
                                    have q1531 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1526 q1366 q1411 q1524 q1530
                                    have q1532 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1531)
                                    have q1533 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1364) rfl
                                    have q1534 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1523) rfl
                                    have q1535 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1533 q1534 (@RankCircuits.Cash.Proof.aj ℝ q4 q1365 q1529)
                                    let q1536 := RankCircuits.Cash.Proof.node q1507 q1519
                                    let q1537 := RankCircuits.Cash.Proof.node q1536 q1529
                                    have q1538 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1536 q1529) (@RankCircuits.Cash.Proof.aj ℝ q4 q1365 q1537)
                                    let q1539 := RankCircuits.Cash.Proof.node q1365 q1537
                                    have q1540 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1538 (@RankCircuits.Cash.Proof.aj ℝ q4 q1506 q1539)
                                    have q1541 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1506 q1539) q1520
                                    have q1542 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1540 q1541
                                    have q1543 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1522 (RankCircuits.Cash.Proof.heqMul _ _ _ q1532 q1535) q1542
                                    have q1544 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q2))
                                    have q1545 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ q396 _ (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q1149 _ q1153 q1187)
                                      (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q403 q396 q400 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q395 _ _ (@Eq.refl Bool true))) (@RankCircuits.Cash.Proof.aj ℝ _ _ q396)) q1544
                                    have q1546 := RankCircuits.Cash.L.negD _ _ 4 (@RankCircuits.Cash.Proof.both ℝ _ _ q396 q1149 q403 _ _ _ q1156 q404 q132) (RankCircuits.Cash.L.packD _ _ q1545)
                                    have q1547 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1149 q403) RankCircuits.Cash.Proof.Kind.eq q1546
                                    have q1548 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 99, 0⟩) (⟨0, 99, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1148) rfl
                                    have q1549 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 99, 0⟩) (⟨0, 99, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q395) rfl
                                    have q1550 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1548 q1549 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q1551 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q110
                                    have q1552 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q107
                                    let q1553 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q110) 1 RankCircuits.Cash.Proof.eps
                                    have q1554 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1553 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1555 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1553 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q1556 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q107) 1 RankCircuits.Cash.Proof.eps
                                    let q1557 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1556
                                    have q1558 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1555 (@RankCircuits.Cash.Proof.azr ℝ q4 q1557)
                                    have q1559 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1551 q1552 q108 q1554 q1558
                                    have q1560 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1559)
                                    have q1561 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨320000, 0, 0⟩) (⟨320000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1556) (@Eq.refl Bool true)
                                    have q1562 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨320000, 0, 0⟩) (⟨0, 640000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1553) (@Eq.refl Bool true)
                                    let q1563 := RankCircuits.Cash.Proof.leaf ⟨320000, 0, 0⟩ q1556
                                    let q1564 := RankCircuits.Cash.Proof.leaf ⟨0, 640000, 0⟩ q1553
                                    have q1565 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1561 q1562 (@RankCircuits.Cash.Proof.aj ℝ q4 q1563 q1564)
                                    have q1566 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1547 q1550) (RankCircuits.Cash.Proof.heqMul _ _ _ q1560 q1565)
                                      (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1563 q1564 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1563) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1564) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    let q1567 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 99, 0⟩ q1148) q1563
                                    let q1568 := RankCircuits.Cash.Proof.node q1537 q1567
                                    have q1569 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1537 q1567) (@RankCircuits.Cash.Proof.aj ℝ q4 q1365 q1568)
                                    let q1570 := RankCircuits.Cash.Proof.node q1365 q1568
                                    have q1571 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1569 (@RankCircuits.Cash.Proof.aj ℝ q4 q1506 q1570)
                                    let q1572 := RankCircuits.Cash.Proof.leaf ⟨0, 99, 0⟩ q395
                                    let q1573 := RankCircuits.Cash.Proof.node q1572 q1564
                                    have q1574 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1506 q1570) (RankCircuits.Cash.Proof.node q1573 q1520)
                                    have q1575 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1571 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1520 q1573) q1574
                                    have q1576 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1543 q1566 q1575
                                    have q1577 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1364 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1578 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1000009900000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q1579 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1577 q1578
                                    have q1580 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1000009900000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1475
                                    have q1581 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1579 q1580
                                    let q1582 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1000009900000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1475
                                    have q1583 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1581 (@RankCircuits.Cash.Proof.aj ℝ q4 q1352 q1582)
                                    let q1584 := RankCircuits.Cash.Proof.node q1352 q1582
                                    have q1585 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1583 (@RankCircuits.Cash.Proof.aj ℝ q4 q1584 q1568)
                                    let q1586 := RankCircuits.Cash.Proof.node q1506 q1427
                                    have q1587 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1427 q1506) (@RankCircuits.Cash.Proof.aj ℝ q4 q1586 q1474)
                                    let q1588 := RankCircuits.Cash.Proof.node q1586 q1474
                                    let q1589 := RankCircuits.Cash.Proof.node q1584 q1568
                                    have q1590 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1587 q1585 (@RankCircuits.Cash.Proof.aj ℝ q4 q1588 q1589)
                                    let q1591 := RankCircuits.Cash.Proof.node q1588 q1589
                                    have q1592 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 248778462882400000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1591
                                    have q1593 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1590 q1592
                                    let q1594 := RankCircuits.Cash.Proof.node q1564 q1353
                                    have q1595 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1353 q1564) (@RankCircuits.Cash.Proof.aj ℝ q4 q1572 q1594)
                                    let q1596 := RankCircuits.Cash.Proof.node q1572 q1594
                                    have q1597 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1595 (@RankCircuits.Cash.Proof.aj ℝ q4 q1596 q1520)
                                    have q1598 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 248778462882400000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1591) (RankCircuits.Cash.Proof.node q1596 q1520)
                                    have q1599 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1593 q1597 q1598
                                    have q1601 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1135 (⟨40000396, 0, 0⟩) (⟨0, 40000396, 0⟩) rfl
                                    have q1602 := @RankCircuits.Cash.Proof.right0 ℝ _ q1506 q1427 q1142 RankCircuits.Cash.Proof.z q1427 q1601 (@RankCircuits.Cash.Proof.azl ℝ q4 q1427)
                                    let q1603 := RankCircuits.Cash.Proof.node q1204 q1427
                                    have q1604 := @RankCircuits.Cash.Proof.left1 ℝ _ q1204 q1142 q1586 q1427 q1603 q1602 (@RankCircuits.Cash.Proof.aj ℝ q4 q1204 q1427)
                                    have q1605 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1604 (@RankCircuits.Cash.Proof.aj ℝ q4 q1603 q1257)
                                    let q1606 := RankCircuits.Cash.Proof.node q1603 q1257
                                    have q1607 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1605 (@RankCircuits.Cash.Proof.aj ℝ q4 q1276 q1606)
                                    have q1608 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1294 (⟨160001584, 0, 0⟩) (⟨0, 160001584, 0⟩) rfl
                                    have q1609 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨160001584, 0, 0⟩ q1294) q1317 q1474 RankCircuits.Cash.Proof.z q1317 q1608 (@RankCircuits.Cash.Proof.azl ℝ q4 q1317)
                                    let q1610 := RankCircuits.Cash.Proof.node q1276 q1606
                                    have q1611 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1607 q1609 (@RankCircuits.Cash.Proof.aj ℝ q4 q1610 q1317)
                                    have q1612 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1132 (⟨0, 80000792, 0⟩) (⟨80000792, 0, 0⟩) rfl
                                    have q1613 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1000009900000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q1614 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1612 q1613
                                    have q1615 := @RankCircuits.Cash.Proof.aj ℝ q4 q1352 (RankCircuits.Cash.Proof.leaf ⟨1000009900000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q1616 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1614 q1615
                                    have q1617 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1148 (⟨4, 0, 0⟩) (⟨0, 99, 0⟩) (⟨0, 95, 0⟩) rfl
                                    let q1618 := RankCircuits.Cash.Proof.leaf ⟨0, 95, 0⟩ q1148
                                    have q1619 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1617 (@RankCircuits.Cash.Proof.aj ℝ q4 q1618 q1563)
                                    let q1620 := RankCircuits.Cash.Proof.node q1618 q1563
                                    have q1621 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1619 (@RankCircuits.Cash.Proof.aj ℝ q4 q1537 q1620)
                                    let q1622 := RankCircuits.Cash.Proof.node q1352 (RankCircuits.Cash.Proof.leaf ⟨1000009900000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    let q1623 := RankCircuits.Cash.Proof.node q1537 q1620
                                    have q1624 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1616 q1621 (@RankCircuits.Cash.Proof.aj ℝ q4 q1622 q1623)
                                    have q1625 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1611 q1624 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q1626 := @RankCircuits.Cash.Proof.ajs ℝ q4 q1267 (RankCircuits.Cash.Proof.leaf ⟨0, 248778462882400000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    let q1627 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 248778462882400000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1267
                                    have q1628 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1626 (@RankCircuits.Cash.Proof.aj ℝ q4 q1627 q1324)
                                    have q1629 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1627 q1324) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1610 q1317)
                                      (RankCircuits.Cash.Proof.node q1622 q1623))
                                    have q1630 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1628 q1625 q1629
                                    let q1631 := RankCircuits.Cash.Proof.node q1572 q1233
                                    have q1632 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1233 q1572) (@RankCircuits.Cash.Proof.aj ℝ q4 q1631 q1594)
                                    let q1633 := RankCircuits.Cash.Proof.node q1631 q1594
                                    have q1634 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1632 (@RankCircuits.Cash.Proof.aj ℝ q4 q1633 q1334)
                                    have q1635 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1633 q1334) (RankCircuits.Cash.Proof.node q1520 q1283)
                                    have q1636 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1634 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1283 q1520) q1635
                                    have q1637 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1630 q1636 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q1639 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨248778462882400000, 0, 17856⟩) (⟨0, 248778462882400000, 17856⟩) rfl
                                    have q1640 := @RankCircuits.Cash.Proof.left1 ℝ _ q590 (RankCircuits.Cash.Proof.leaf ⟨248778462882400000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248778462882400000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q590 q1639 (@RankCircuits.Cash.Proof.azr ℝ q4 q590)
                                    have q1641 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1640 (@RankCircuits.Cash.Proof.aj ℝ q4 q453 q590)
                                    have q1642 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q461 (⟨989449795456, 0, 0⟩) (⟨0, 656646500736, 0⟩) (⟨332803294720, 0, 0⟩) rfl
                                    let q1643 := RankCircuits.Cash.Proof.leaf ⟨332803294720, 0, 0⟩ q461
                                    have q1644 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1642 (@RankCircuits.Cash.Proof.aj ℝ q4 q1008 q1643)
                                    let q1645 := RankCircuits.Cash.Proof.node q1008 q1643
                                    have q1646 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1644 (@RankCircuits.Cash.Proof.aj ℝ q4 q1645 q742)
                                    let q1647 := RankCircuits.Cash.Proof.node q453 q590
                                    let q1648 := RankCircuits.Cash.Proof.node q1645 q742
                                    have q1649 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1641 q1646 (@RankCircuits.Cash.Proof.aj ℝ q4 q1647 q1648)
                                    have q1650 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q802 (⟨1280012672, 0, 0⟩) (⟨0, 1280012672, 0⟩) rfl
                                    have q1651 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q843 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                    have q1652 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q878 (⟨320003168, 0, 0⟩) (⟨0, 320003168, 0⟩) rfl
                                    have q1653 := @RankCircuits.Cash.Proof.both ℝ _ q850 q942 q1197 q1321 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1651 q1652 q132
                                    have q1654 := @RankCircuits.Cash.Proof.both ℝ _ q809 q974 q1255 q1322 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1650 q1653 q132
                                    let q1655 := RankCircuits.Cash.Proof.node q1647 q1648
                                    have q1656 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1649 q1654 (@RankCircuits.Cash.Proof.azr ℝ q4 q1655)
                                    have q1657 := @RankCircuits.Cash.Proof.left1 ℝ _ q1032 (RankCircuits.Cash.Proof.node q1025 q1023) (RankCircuits.Cash.Proof.node q1627 q1324) q1655 (RankCircuits.Cash.Proof.node q1032 q1655) q1656
                                      (@RankCircuits.Cash.Proof.aj ℝ q4 q1032 q1655)
                                    have q1658 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q323 (⟨0, 1280012672, 0⟩) (⟨1280012672, 0, 0⟩) rfl
                                    have q1659 := @RankCircuits.Cash.Proof.right1 ℝ _ q1603 q1257 q334 RankCircuits.Cash.Proof.z q1603 q1658 (@RankCircuits.Cash.Proof.azr ℝ q4 q1603)
                                    have q1660 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q728 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
                                    have q1661 := @RankCircuits.Cash.Proof.right0 ℝ _ q1065 q1082 q739 RankCircuits.Cash.Proof.z q1082 q1660 (@RankCircuits.Cash.Proof.azl ℝ q4 q1082)
                                    let q1662 := RankCircuits.Cash.Proof.node q1082 q1102
                                    have q1663 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.node q1065 q1082) q1102 q739 q1082 q1662 q1661 (@RankCircuits.Cash.Proof.aj ℝ q4 q1082 q1102)
                                    have q1664 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1663 q1659 (@RankCircuits.Cash.Proof.aj ℝ q4 q1662 q1603)
                                    have q1665 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q659 (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) rfl
                                    have q1666 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.node q1662 q1603)
                                    have q1667 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1664 q1665 q1666
                                    have q1668 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q713 (⟨0, 20000198, 0⟩) (⟨20000198, 0, 0⟩) rfl
                                    have q1669 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q857 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                    have q1670 := @RankCircuits.Cash.Proof.both ℝ _ q724 q866 q1507 q1519 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1668 q1669 q132
                                    have q1671 := @RankCircuits.Cash.Proof.right0 ℝ _ q1536 q1529 q980 RankCircuits.Cash.Proof.z q1529 q1670 (@RankCircuits.Cash.Proof.azl ℝ q4 q1529)
                                    have q1672 := @RankCircuits.Cash.Proof.right0 ℝ _ q1537 q1620 q980 q1529 (RankCircuits.Cash.Proof.node q1529 q1620) q1671 (@RankCircuits.Cash.Proof.aj ℝ q4 q1529 q1620)
                                    have q1673 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1000009900000, 0⟩) (⟨1000009900000, 0, 0⟩) rfl
                                    have q1674 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1673 (@RankCircuits.Cash.Proof.azr ℝ q4 q1352)
                                    have q1675 := @RankCircuits.Cash.Proof.aj ℝ q4 q1352 (RankCircuits.Cash.Proof.node q1529 q1620)
                                    have q1676 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1674 q1672 q1675
                                    have q1677 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1667 q1676 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q1678 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1657 q1677 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    let q1679 := RankCircuits.Cash.Proof.node q1333 q377
                                    have q1680 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q377 q1333) (@RankCircuits.Cash.Proof.aj ℝ q4 q1679 q832)
                                    let q1681 := RankCircuits.Cash.Proof.node q1679 q832
                                    let q1682 := RankCircuits.Cash.Proof.node q593 q1103
                                    have q1683 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1680 (@RankCircuits.Cash.Proof.aj ℝ q4 q593 q1103) (@RankCircuits.Cash.Proof.aj ℝ q4 q1681 q1682)
                                    let q1684 := RankCircuits.Cash.Proof.node q1681 q1682
                                    have q1685 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1683 (@RankCircuits.Cash.Proof.aj ℝ q4 q361 q1684)
                                    have q1686 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q395 (⟨0, 8960000, 0⟩) (⟨0, 99, 0⟩) (⟨0, 8960099, 0⟩) rfl
                                    let q1687 := RankCircuits.Cash.Proof.leaf ⟨0, 8960099, 0⟩ q395
                                    have q1688 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1686 (@RankCircuits.Cash.Proof.aj ℝ q4 q1687 q1233)
                                    let q1689 := RankCircuits.Cash.Proof.node q1687 q1233
                                    have q1690 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1688 (@RankCircuits.Cash.Proof.aj ℝ q4 q1689 q1594)
                                    have q1691 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1689 q1594) (RankCircuits.Cash.Proof.node q361 q1684)
                                    have q1692 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1690 q1685 q1691
                                    let q1693 := RankCircuits.Cash.Proof.node q1067 q958
                                    have q1694 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q958 q1067) (@RankCircuits.Cash.Proof.aj ℝ q4 q791 q1693)
                                    let q1695 := RankCircuits.Cash.Proof.node q791 q1693
                                    have q1696 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1694 (@RankCircuits.Cash.Proof.aj ℝ q4 q1083 q1695)
                                    have q1697 := @RankCircuits.Cash.Proof.aj ℝ q4 q1520 (RankCircuits.Cash.Proof.node q1083 q1695)
                                    have q1698 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1696 q1697
                                    have q1699 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1692 q1698 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q1700 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1678 q1699 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q1703 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q404 (@RankCircuits.Cash.Proof.azr ℝ q4 q717)
                                    have q1710 := fun (q1708 : RankCircuits.Cash.L.D q1291 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1289 _ _ _ (RankCircuits.Cash.L.refute _ _ q927) (RankCircuits.Cash.L.refute _ _ q927) q1708 rfl
                                    have q1712 := fun (q1707 : RankCircuits.Cash.L.D q1128 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1457 _ _ _ (RankCircuits.Cash.L.refute _ _ q1710) (RankCircuits.Cash.L.refute _ _ q1710) q1707 rfl
                                    have q1714 := fun (q1706 : RankCircuits.Cash.L.D q1130 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1127 _ _ _ (RankCircuits.Cash.L.refute _ _ q1712) (RankCircuits.Cash.L.refute _ _ q1712) q1706 rfl
                                    have q1716 := fun (q1705 : RankCircuits.Cash.L.D q708 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1489 _ _ _ (RankCircuits.Cash.L.refute _ _ q1714) (RankCircuits.Cash.L.refute _ _ q1714) q1705 rfl
                                    have q1718 := fun (q1704 : RankCircuits.Cash.L.D q711 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q707 _ _ _ (RankCircuits.Cash.L.refute _ _ q1716) (RankCircuits.Cash.L.refute _ _ q1716) q1704 rfl
                                    have q1719 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q316)
                                    have q1720 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1719 q499
                                    have q1721 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1720 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q316) q496
                                    have q1722 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1721 q493
                                    have q1723 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1722 q490
                                    have q1724 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1723 q487
                                    have q1725 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1724 q483
                                    have q1726 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1725 q479
                                    have q1727 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1726 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q316) q468
                                    have q1728 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1727 q911
                                    have q1729 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1728 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q316) q907
                                    have q1730 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1729 q903
                                    have q1731 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1730 q794
                                    have q1732 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1731 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q316) q899
                                    have q1733 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1732 q318
                                    have q1734 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1733 q895
                                    have q1735 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1734 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q316) q886
                                    have q1736 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1735 q1289
                                    have q1737 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1736 q1457
                                    have q1738 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1737 q1127
                                    have q1739 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1738 q1489
                                    have q1740 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1739 q707
                                    have q1741 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q710 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1742 := RankCircuits.Cash.Proof.normNeg _ _ _ q1740 q1741
                                    have q1743 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q81) q1742 (@RankCircuits.Cash.Proof.ajs ℝ _ q129 _)
                                    have q1744 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q1743 (And.left (And.right (And.right (geo d))))
                                    have q1745 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q710 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q1746 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1747 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1745 q1746 q132
                                    have q1748 := RankCircuits.Cash.L.negD _ _ 5 q1747 (RankCircuits.Cash.L.packD _ _ q1744)
                                    have q1749 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q128 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q1750 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1749 (@RankCircuits.Cash.Proof.azr ℝ q4 q711)
                                    have q1752 := fun (q1702 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q717 q396) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q712 q401 q1750 q1703 _ _ 6 _
                                      (RankCircuits.Cash.L.refute _ _ q1718) (@RankCircuits.Cash.L.topD ℝ q4 q129) q1748 q1702 (@Eq.refl Bool true)
                                    have q1753 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q716 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1754 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1753 q404 q132
                                    have q1755 := RankCircuits.Cash.L.negD _ _ _ q1754 (RankCircuits.Cash.L.refute _ _ q1752)
                                    have q1756 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q716) q403) RankCircuits.Cash.Proof.Kind.ge q1755
                                    have q1757 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨10000099, 0, 0⟩) rfl
                                    have q1758 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000099, 0, 0⟩) (⟨0, 10000099, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q716) rfl
                                    have q1759 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000099, 0, 0⟩) (⟨10000099, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q395) rfl
                                    have q1760 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1758 q1759 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q1761 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1756 q1757 q1760
                                    have q1762 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q35
                                    have q1763 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q437 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1764 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q437 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q1765 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q35) 1 RankCircuits.Cash.Proof.eps
                                    let q1766 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1765
                                    have q1767 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1764 (@RankCircuits.Cash.Proof.azl ℝ q4 q1766)
                                    have q1768 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q434 q1762 q37 q1763 q1767
                                    have q1769 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1765 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1770 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1764 q1769 q132
                                    have q1771 := RankCircuits.Cash.L.negD _ _ 4 q1770 (RankCircuits.Cash.L.packD _ _ q1768)
                                    have q1772 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q437) rfl
                                    have q1773 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1765) rfl
                                    have q1774 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1772 q1773 (@RankCircuits.Cash.Proof.aj ℝ _ q438 _)
                                    have q1775 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q433 q1774 q1771
                                    have q1776 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q438 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1765)) RankCircuits.Cash.Proof.Kind.eq q1775
                                    have q1777 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q437) rfl
                                    have q1778 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1765) rfl
                                    have q1779 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1777 q1778 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q1780 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q1761 (RankCircuits.Cash.Proof.heqMul _ _ _ q1776 q1779) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                      (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    have q1781 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q95
                                    have q1782 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q91
                                    let q1783 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q95) 1 RankCircuits.Cash.Proof.eps
                                    have q1784 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1783 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1785 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1783 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q1786 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q91) 1 RankCircuits.Cash.Proof.eps
                                    let q1787 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1786
                                    have q1788 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1785 (@RankCircuits.Cash.Proof.azr ℝ q4 q1787)
                                    have q1789 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1781 q1782 q93 q1784 q1788
                                    have q1790 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1789)
                                    have q1791 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40000, 0, 0⟩) (⟨40000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1786) (@Eq.refl Bool true)
                                    have q1792 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨40000, 0, 0⟩) (⟨0, 80000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1783) (@Eq.refl Bool true)
                                    let q1793 := RankCircuits.Cash.Proof.leaf ⟨40000, 0, 0⟩ q1786
                                    let q1794 := RankCircuits.Cash.Proof.leaf ⟨0, 80000, 0⟩ q1783
                                    have q1795 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1791 q1792 (@RankCircuits.Cash.Proof.aj ℝ q4 q1793 q1794)
                                    let q1797 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q55) 1 RankCircuits.Cash.Proof.eps
                                    let q1798 := RankCircuits.Cash.Proof.node q732 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1797) q222)
                                    have q1799 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q55
                                    have q1800 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q731 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let q1801 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1797
                                    have q1802 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q225 (@RankCircuits.Cash.Proof.azr ℝ q4 q1801)
                                    have q1803 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1800 q1802 (@RankCircuits.Cash.Proof.azl ℝ q4 q1801)
                                    have q1804 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q727 q75 q1799 q56 (@RankCircuits.Cash.Proof.aj ℝ q4 q732 q222) q1803
                                    have q1805 := @RankCircuits.Cash.L.weaken ℝ _ q55 1 3 rfl (RankCircuits.Cash.L.refute _ _ q243)
                                    have q1806 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q731 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1807 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1797 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q1808 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q221 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1809 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1807 q1808 q132
                                    have q1810 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1806 q1809 q132
                                    have q1812 := fun (q1796 : RankCircuits.Cash.L.D q1798 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1804 q1805 (RankCircuits.Cash.L.negD _ _ _ q1810 q1796)
                                    have q1813 := @RankCircuits.Cash.L.unpackD ℝ q4 q1798 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1812)
                                    have q1814 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q731) rfl
                                    have q1815 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1797) rfl
                                    have q1816 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q221) rfl
                                    have q1817 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1815 q1816 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    let q1818 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q731
                                    let q1819 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q1797
                                    let q1820 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q221
                                    have q1821 := @RankCircuits.Cash.Proof.aj ℝ q4 q1818 (RankCircuits.Cash.Proof.node q1819 q1820)
                                    have q1822 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1814 q1817 q1821
                                    let q1823 := RankCircuits.Cash.Proof.node q1793 q1819
                                    have q1824 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1793 q1819) (@RankCircuits.Cash.Proof.aj ℝ q4 q1823 q1820)
                                    let q1825 := RankCircuits.Cash.Proof.node q1823 q1820
                                    have q1826 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1824 (@RankCircuits.Cash.Proof.aj ℝ q4 q1825 q1794)
                                    have q1827 := @RankCircuits.Cash.Proof.aj ℝ q4 q1818 (RankCircuits.Cash.Proof.node q1825 q1794)
                                    have q1828 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1826 q1827
                                    have q1829 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1790 q1795) (RankCircuits.Cash.Proof.heqMul _ _ _ q1813 q1822) q1828
                                    have q1830 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1218 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1831 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1218 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q1832 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1218
                                    have q1833 := @RankCircuits.Cash.Proof.left1 ℝ _ q1102 q1233 q1832 RankCircuits.Cash.Proof.z q1102 q1831 (@RankCircuits.Cash.Proof.azr ℝ q4 q1102)
                                    have q1834 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1216 (RankCircuits.Cash.L.linkGiven _ _ _ q1389 q1088) q1388 q1830 q1833
                                    have q1835 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1834)
                                    have q1836 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1089) (@Eq.refl Bool true)
                                    have q1837 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1218) rfl
                                    have q1838 := @RankCircuits.Cash.Proof.mulL ℝ _ q1102 q1233 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q1096 q1832 (RankCircuits.Cash.Proof.node q1096 q1832) q1836 q1837
                                      (@RankCircuits.Cash.Proof.aj ℝ q4 q1096 q1832)
                                    let q1839 := RankCircuits.Cash.Proof.node q1823 q1832
                                    have q1840 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1823 q1832) (@RankCircuits.Cash.Proof.aj ℝ q4 q1839 q1820)
                                    let q1841 := RankCircuits.Cash.Proof.node q1839 q1820
                                    have q1842 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1840 (@RankCircuits.Cash.Proof.aj ℝ q4 q1841 q1794)
                                    have q1843 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1818 q1096) (RankCircuits.Cash.Proof.node q1841 q1794)
                                    have q1844 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1818 q1096) q1842 q1843
                                    have q1845 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1829 (RankCircuits.Cash.Proof.heqMul _ _ _ q1835 q1838) q1844
                                    let q1846 := RankCircuits.Cash.Proof.leaf ⟨0, 10000099, 0⟩ q716
                                    let q1847 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q437
                                    let q1848 := RankCircuits.Cash.Proof.node q1846 q1818
                                    have q1849 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1846 q1818) (@RankCircuits.Cash.Proof.aj ℝ q4 q1847 q1848)
                                    let q1850 := RankCircuits.Cash.Proof.node q1847 q1848
                                    have q1851 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1849 (@RankCircuits.Cash.Proof.aj ℝ q4 q1850 q1096)
                                    let q1852 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q1765
                                    let q1853 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨10000099, 0, 0⟩ q395) q1852
                                    let q1854 := RankCircuits.Cash.Proof.node q1853 q1839
                                    have q1855 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1853 q1839) (@RankCircuits.Cash.Proof.aj ℝ q4 q1854 q1820)
                                    let q1856 := RankCircuits.Cash.Proof.node q1854 q1820
                                    have q1857 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1855 (@RankCircuits.Cash.Proof.aj ℝ q4 q1856 q1794)
                                    have q1858 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1850 q1096) (RankCircuits.Cash.Proof.node q1856 q1794)
                                    have q1859 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1851 q1857 q1858
                                    have q1860 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1780 q1845 q1859
                                    let q1862 := RankCircuits.Cash.Proof.node q647 (RankCircuits.Cash.Proof.node q403 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1553))
                                    have q1863 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q646 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q1864 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1553)
                                    have q1865 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q404 q1864
                                    have q1866 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1863 q1865 q1864
                                    have q1867 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q642 q401 q1551 q111 (@RankCircuits.Cash.Proof.aj ℝ q4 q647 q403) q1866
                                    have q1868 := @RankCircuits.Cash.L.weaken ℝ _ q110 1 3 rfl (RankCircuits.Cash.L.refute _ _ q160)
                                    have q1869 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q646 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1870 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q395 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1871 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1553 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q1872 := @RankCircuits.Cash.Proof.both ℝ _ q403 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1553) q396 (RankCircuits.Cash.Proof.leaf
                                      ⟨1, 0, 0⟩ q1553) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1870 q1871 q132
                                    have q1873 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1869 q1872 q132
                                    have q1875 := fun (q1861 : RankCircuits.Cash.L.D q1862 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1867 q1868 (RankCircuits.Cash.L.negD _ _ _ q1873 q1861)
                                    have q1876 := @RankCircuits.Cash.L.unpackD ℝ q4 q1862 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1875)
                                    have q1877 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 640000, 0⟩) (⟨0, 640000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q646) rfl
                                    have q1878 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 640000, 0⟩) (⟨0, 640000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q395) rfl
                                    have q1879 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 640000, 0⟩) (⟨640000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1553) rfl
                                    let q1880 := RankCircuits.Cash.Proof.leaf ⟨0, 640000, 0⟩ q395
                                    let q1881 := RankCircuits.Cash.Proof.leaf ⟨640000, 0, 0⟩ q1553
                                    have q1882 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1878 q1879 (@RankCircuits.Cash.Proof.aj ℝ q4 q1880 q1881)
                                    let q1883 := RankCircuits.Cash.Proof.leaf ⟨0, 640000, 0⟩ q646
                                    have q1884 := @RankCircuits.Cash.Proof.aj ℝ q4 q1883 (RankCircuits.Cash.Proof.node q1880 q1881)
                                    have q1885 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1877 q1882 q1884
                                    have q1886 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1075 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1887 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1075 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1888 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1342)
                                    have q1889 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1887 q1888
                                    have q1890 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1071 q1340 q490 q1886 q1889
                                    have q1891 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1342 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1892 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1075) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1342) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1075)
                                      (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1342) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1887 q1891 q132
                                    have q1893 := RankCircuits.Cash.L.negD _ _ 4 q1892 (RankCircuits.Cash.L.packD _ _ q1890)
                                    have q1894 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1075) rfl
                                    have q1895 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1342) rfl
                                    let q1896 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1342
                                    have q1897 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1894 q1895 (@RankCircuits.Cash.Proof.aj ℝ q4 q1076 q1896)
                                    have q1898 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q433 q1897 q1893
                                    have q1899 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1076 q1896) RankCircuits.Cash.Proof.Kind.eq q1898
                                    have q1900 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 163841622016, 0⟩) (⟨0, 163841622016, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1075) rfl
                                    have q1901 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 163841622016, 0⟩) (⟨81920811008, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1342) rfl
                                    let q1902 := RankCircuits.Cash.Proof.leaf ⟨0, 163841622016, 0⟩ q1075
                                    let q1903 := RankCircuits.Cash.Proof.leaf ⟨81920811008, 0, 0⟩ q1342
                                    have q1904 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1900 q1901 (@RankCircuits.Cash.Proof.aj ℝ q4 q1902 q1903)
                                    have q1905 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1876 q1885) (RankCircuits.Cash.Proof.heqMul _ _ _ q1899 q1904)
                                      (@RankCircuits.Cash.Proof.both ℝ _ q1883 _ q1902 q1903 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1883 q1902) (@RankCircuits.Cash.Proof.left1 ℝ _ q1880 q1881 q1903 _ _
                                      (@RankCircuits.Cash.Proof.aj ℝ _ q1881 q1903) (@RankCircuits.Cash.Proof.aj ℝ _ q1880 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    have q1906 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q395 (⟨10000099, 0, 0⟩) (⟨0, 640000, 0⟩) (⟨9360099, 0, 0⟩) rfl
                                    let q1907 := RankCircuits.Cash.Proof.leaf ⟨9360099, 0, 0⟩ q395
                                    have q1908 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1906 (@RankCircuits.Cash.Proof.aj ℝ q4 q1907 q1852)
                                    let q1909 := RankCircuits.Cash.Proof.node q1907 q1852
                                    have q1910 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1908 (@RankCircuits.Cash.Proof.aj ℝ q4 q1909 q1839)
                                    let q1911 := RankCircuits.Cash.Proof.node q1909 q1839
                                    let q1912 := RankCircuits.Cash.Proof.node q1881 q1903
                                    have q1913 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1910 (@RankCircuits.Cash.Proof.aj ℝ q4 q1911 q1912)
                                    let q1914 := RankCircuits.Cash.Proof.node q1911 q1912
                                    have q1915 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1913 (@RankCircuits.Cash.Proof.aj ℝ q4 q1914 q1820)
                                    let q1916 := RankCircuits.Cash.Proof.node q1914 q1820
                                    have q1917 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1915 (@RankCircuits.Cash.Proof.aj ℝ q4 q1916 q1794)
                                    let q1918 := RankCircuits.Cash.Proof.node q1883 q1848
                                    have q1919 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1848 q1883) (@RankCircuits.Cash.Proof.aj ℝ q4 q1847 q1918)
                                    let q1920 := RankCircuits.Cash.Proof.node q1847 q1918
                                    let q1921 := RankCircuits.Cash.Proof.node q1902 q1096
                                    have q1922 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1919 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1096 q1902) (@RankCircuits.Cash.Proof.aj ℝ q4 q1920 q1921)
                                    have q1923 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1920 q1921) (RankCircuits.Cash.Proof.node q1916 q1794)
                                    have q1924 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1922 q1917 q1923
                                    have q1925 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1860 q1905 q1924
                                    have q1926 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q87
                                    let q1927 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q87) 1 RankCircuits.Cash.Proof.eps
                                    have q1928 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1927 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1929 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1927 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1930 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q204)
                                    have q1931 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1929 q1930
                                    have q1932 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1926 q202 q85 q1928 q1931
                                    have q1933 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1932)
                                    have q1934 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q204) rfl
                                    have q1935 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 20000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1927) (@Eq.refl Bool true)
                                    let q1936 := RankCircuits.Cash.Proof.leaf ⟨10000, 0, 0⟩ q204
                                    let q1937 := RankCircuits.Cash.Proof.leaf ⟨0, 20000, 0⟩ q1927
                                    have q1938 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1934 q1935 (@RankCircuits.Cash.Proof.aj ℝ q4 q1936 q1937)
                                    let q1940 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1148
                                    let q1941 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1372) 1 RankCircuits.Cash.Proof.eps
                                    let q1942 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1941
                                    let q1943 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1362 q1940) q1942
                                    have q1944 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1372
                                    have q1945 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1154 q1944 q1367 q1370 (@RankCircuits.Cash.Proof.aj ℝ _ q1149 _) (@RankCircuits.Cash.Proof.both ℝ _ _ q1942 q1149 _ q1362 _ q1362
                                      (@RankCircuits.Cash.Proof.left1 ℝ _ q1362 q1940 q1149 _ q1362 q1156 (@RankCircuits.Cash.Proof.azr ℝ _ q1362)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q1941 _ _ (@Eq.refl Bool true))
                                      (@RankCircuits.Cash.Proof.azr ℝ _ q1362))
                                    have q1946 := @RankCircuits.Cash.L.weaken ℝ _ q1360 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1407)
                                    have q1948 := fun (q1939 : RankCircuits.Cash.L.D q1943 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1945 q1946 q1939
                                    have q1949 := @RankCircuits.Cash.L.unpackD ℝ q4 q1943 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1948)
                                    have q1950 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1933 q1938) q1949 (@RankCircuits.Cash.Proof.right1 ℝ _ _ q1942 _ _ _
                                      (@RankCircuits.Cash.Proof.left0 ℝ _ q1936 q1937 q1942 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1936 q1942) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1937)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    let q1952 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q905) 1 RankCircuits.Cash.Proof.eps
                                    let q1953 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q909) 1 RankCircuits.Cash.Proof.eps
                                    let q1954 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1953
                                    let q1955 := RankCircuits.Cash.Proof.node q470 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1952) q1954)
                                    have q1956 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q909
                                    have q1957 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q905
                                    have q1958 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1953 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let q1959 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1952
                                    have q1960 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1958 (@RankCircuits.Cash.Proof.azr ℝ q4 q1959)
                                    have q1961 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q472 q1960 (@RankCircuits.Cash.Proof.azl ℝ q4 q1959)
                                    have q1962 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1956 q466 q1957 q907 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1954 q470) q1961
                                    have q1963 := @RankCircuits.Cash.L.weaken ℝ _ q905 1 3 rfl (RankCircuits.Cash.L.refute _ _ q915)
                                    have q1964 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1952 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q1965 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1953 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q1966 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1964 q1965 q132
                                    have q1967 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q930 q1966 q132
                                    have q1969 := fun (q1951 : RankCircuits.Cash.L.D q1955 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1962 q1963 (RankCircuits.Cash.L.negD _ _ _ q1967 q1951)
                                    have q1970 := @RankCircuits.Cash.L.unpackD ℝ q4 q1955 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1969)
                                    have q1971 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5120050688, 0⟩) (⟨0, 5120050688, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q461) rfl
                                    have q1972 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 5120050688, 0⟩) (⟨5120050688, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1952) rfl
                                    have q1973 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5120050688, 0⟩) (⟨0, 5120050688, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1953) rfl
                                    have q1974 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1972 q1973 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    let q1975 := RankCircuits.Cash.Proof.leaf ⟨0, 5120050688, 0⟩ q461
                                    let q1976 := RankCircuits.Cash.Proof.leaf ⟨5120050688, 0, 0⟩ q1952
                                    let q1977 := RankCircuits.Cash.Proof.leaf ⟨0, 5120050688, 0⟩ q1953
                                    have q1978 := @RankCircuits.Cash.Proof.aj ℝ q4 q1975 (RankCircuits.Cash.Proof.node q1976 q1977)
                                    have q1979 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1971 q1974 q1978
                                    have q1980 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1950 (RankCircuits.Cash.Proof.heqMul _ _ _ q1970 q1979) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1975 _ _ _ _
                                      (@RankCircuits.Cash.Proof.ajs ℝ _ _ q1975) (@RankCircuits.Cash.Proof.both ℝ _ _ q1937 q1976 q1977 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1976) (@RankCircuits.Cash.Proof.ajs ℝ _ q1937 q1977)
                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    have q1983 := fun (q1981 : RankCircuits.Cash.L.D q228 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q75 q79 q219 q223 _ _ 5 2 (@RankCircuits.Cash.L.topD ℝ q4 q74)
                                      (RankCircuits.Cash.L.refute _ _ q211) (RankCircuits.Cash.L.negD _ _ 6 q218 q216) (@RankCircuits.Cash.L.negD ℝ _ q228 _ 1 q226 q1981) rfl
                                    have q1984 := RankCircuits.Cash.L.negD _ _ _ q226 (RankCircuits.Cash.L.refute _ _ q1983)
                                    have q1985 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q206) q222) RankCircuits.Cash.Proof.Kind.ge q1984
                                    have q1986 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q206) rfl
                                    have q1987 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q221) rfl
                                    have q1988 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1986 q1987 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q1989 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1985 q357 q1988
                                    have q1990 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q49
                                    let q1991 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q49) 1 RankCircuits.Cash.Proof.eps
                                    have q1992 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1991 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1993 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1991 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q1994 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q366)
                                    have q1995 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1993 q1994
                                    have q1996 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1990 q364 q47 q1992 q1995
                                    have q1997 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1996)
                                    have q1998 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q366) rfl
                                    have q1999 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128, 0, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1991) (@Eq.refl Bool true)
                                    let q2000 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q366
                                    let q2001 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q1991
                                    have q2002 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1998 q1999 (@RankCircuits.Cash.Proof.aj ℝ q4 q2000 q2001)
                                    have q2003 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q1989 (RankCircuits.Cash.Proof.heqMul _ _ _ q1997 q2002) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                                      (@RankCircuits.Cash.Proof.right0 ℝ _ q2000 q2001 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q2000) (@RankCircuits.Cash.Proof.aj ℝ _ _ q2001)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    have q2004 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q392 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2005 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q392 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2006 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q392) q818 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q392) RankCircuits.Cash.Proof.z q818 q2005
                                      (@RankCircuits.Cash.Proof.azl ℝ q4 q818)
                                    have q2007 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q399 q817 q120 q2004 q2006
                                    have q2008 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q815 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q2009 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2005 q2008 q132
                                    have q2010 := RankCircuits.Cash.L.negD _ _ 4 q2009 (RankCircuits.Cash.L.packD _ _ q2007)
                                    have q2011 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q392) rfl
                                    have q2012 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q815) rfl
                                    let q2013 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q815
                                    have q2014 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2011 q2012 (@RankCircuits.Cash.Proof.aj ℝ q4 q393 q2013)
                                    have q2015 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q433 q2014 q2010
                                    have q2016 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q393 q2013) RankCircuits.Cash.Proof.Kind.eq q2015
                                    have q2017 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2560000, 0⟩) (⟨0, 2560000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q392) rfl
                                    have q2018 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2560000, 0⟩) (⟨1280000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q815) rfl
                                    let q2019 := RankCircuits.Cash.Proof.leaf ⟨0, 2560000, 0⟩ q392
                                    let q2020 := RankCircuits.Cash.Proof.leaf ⟨1280000, 0, 0⟩ q815
                                    have q2021 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2017 q2018 (@RankCircuits.Cash.Proof.aj ℝ q4 q2019 q2020)
                                    have q2022 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q2003 (RankCircuits.Cash.Proof.heqMul _ _ _ q2016 q2021) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q2019 q2020 _ _ _
                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ q2019) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q2001 q2020 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q2020) (@RankCircuits.Cash.Proof.aj ℝ _ _ q2001))
                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    have q2023 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q104
                                    have q2024 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q101
                                    let q2025 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q104) 1 RankCircuits.Cash.Proof.eps
                                    have q2026 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q2025 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2027 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q2025 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q2028 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q101) 1 RankCircuits.Cash.Proof.eps
                                    let q2029 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2028
                                    have q2030 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2027 (@RankCircuits.Cash.Proof.azr ℝ q4 q2029)
                                    have q2031 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2023 q2024 q102 q2026 q2030
                                    have q2032 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2031)
                                    have q2033 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨160000, 0, 0⟩) (⟨160000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q2028) (@Eq.refl Bool true)
                                    have q2034 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨160000, 0, 0⟩) (⟨0, 320000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q2025) (@Eq.refl Bool true)
                                    let q2035 := RankCircuits.Cash.Proof.leaf ⟨160000, 0, 0⟩ q2028
                                    let q2036 := RankCircuits.Cash.Proof.leaf ⟨0, 320000, 0⟩ q2025
                                    have q2037 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2033 q2034 (@RankCircuits.Cash.Proof.aj ℝ q4 q2035 q2036)
                                    have q2038 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q2022 (RankCircuits.Cash.Proof.heqMul _ _ _ q2032 q2037) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                                      (@RankCircuits.Cash.Proof.both ℝ _ _ q2001 q2035 q2036 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q2035) (@RankCircuits.Cash.Proof.aj ℝ _ q2001 q2036) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    have q2039 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q481
                                    let q2040 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q481) 1 RankCircuits.Cash.Proof.eps
                                    have q2041 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q2040 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2042 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q2040 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2043 := @RankCircuits.Cash.Proof.left1 ℝ _ q469 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2040) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2040) RankCircuits.Cash.Proof.z q469 q2042
                                      (@RankCircuits.Cash.Proof.azr ℝ q4 q469)
                                    have q2044 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2039 q465 q479 q2041 q2043
                                    have q2045 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2044)
                                    have q2046 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10240101376, 0, 0⟩) (⟨10240101376, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q463) rfl
                                    have q2047 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨10240101376, 0, 0⟩) (⟨0, 20480202752, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q2040) (@Eq.refl Bool true)
                                    let q2048 := RankCircuits.Cash.Proof.leaf ⟨10240101376, 0, 0⟩ q463
                                    let q2049 := RankCircuits.Cash.Proof.leaf ⟨0, 20480202752, 0⟩ q2040
                                    have q2050 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2046 q2047 (@RankCircuits.Cash.Proof.aj ℝ q4 q2048 q2049)
                                    have q2051 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q52
                                    have q2052 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1797 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2053 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1797 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q2054 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q52) 1 RankCircuits.Cash.Proof.eps
                                    let q2055 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2054
                                    have q2056 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2053 (@RankCircuits.Cash.Proof.azl ℝ q4 q2055)
                                    have q2057 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1799 q2051 q53 q2052 q2056
                                    have q2058 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q2054 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q2059 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2053 q2058 q132
                                    have q2060 := RankCircuits.Cash.L.negD _ _ 4 q2059 (RankCircuits.Cash.L.packD _ _ q2057)
                                    have q2061 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1797) rfl
                                    have q2062 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q2054) rfl
                                    have q2063 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2061 q2062 (@RankCircuits.Cash.Proof.aj ℝ _ q1801 _)
                                    have q2064 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q433 q2063 q2060
                                    have q2065 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1801 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2054)) RankCircuits.Cash.Proof.Kind.eq q2064
                                    have q2066 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1797) rfl
                                    have q2067 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q2054) rfl
                                    have q2068 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2066 q2067 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q2069 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2045 q2050) (RankCircuits.Cash.Proof.heqMul _ _ _ q2065 q2068)
                                      (@RankCircuits.Cash.Proof.left0 ℝ _ q2048 q2049 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q2048 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2048 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ q2049))
                                    let q2071 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1523
                                    let q2072 := RankCircuits.Cash.Proof.node q2071 (RankCircuits.Cash.Proof.node q1942 q1103)
                                    have q2073 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q1086 q1086 _ _ q1389 q1389 (@RankCircuits.Cash.Proof.normAtom ℝ _ q1356)) q1092
                                    have q2074 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1523 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let q2075 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1941
                                    have q2076 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1101 (@RankCircuits.Cash.Proof.azr ℝ q4 q2075)
                                    have q2077 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2074 q2076 (@RankCircuits.Cash.Proof.azl ℝ q4 q2075)
                                    have q2078 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1526 q2073 q1944 q1374 (@RankCircuits.Cash.Proof.aj ℝ q4 q2071 q1103) q2077
                                    have q2079 := @RankCircuits.Cash.L.weaken ℝ _ q1372 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1405)
                                    have q2080 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1523 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q2081 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1941 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q2082 := @RankCircuits.Cash.Proof.both ℝ _ q1942 q1103 q2075 q1097 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2081 q1094 q132
                                    let q2083 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1523
                                    have q2084 := @RankCircuits.Cash.Proof.both ℝ _ q2071 (RankCircuits.Cash.Proof.node q1942 q1103) q2083
                                      (RankCircuits.Cash.Proof.node q2075 q1097) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2080 q2082 q132
                                    have q2086 := fun (q2070 : RankCircuits.Cash.L.D q2072 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2078 q2079 (RankCircuits.Cash.L.negD _ _ _ q2084 q2070)
                                    have q2087 := @RankCircuits.Cash.L.unpackD ℝ q4 q2072 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2086)
                                    have q2088 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1523) rfl
                                    have q2089 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1941) (@Eq.refl Bool true)
                                    have q2090 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1093) (@Eq.refl Bool true)
                                    have q2091 := @RankCircuits.Cash.Proof.mulL ℝ _ q1942 q1103 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q2075 q1097 (RankCircuits.Cash.Proof.node q2075 q1097) q2089 q2090
                                      (@RankCircuits.Cash.Proof.aj ℝ q4 q2075 q1097)
                                    have q2092 := @RankCircuits.Cash.Proof.aj ℝ q4 q2083 (RankCircuits.Cash.Proof.node q2075 q1097)
                                    have q2093 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2088 q2091 q2092
                                    let q2094 := RankCircuits.Cash.Proof.node q2048 (RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q2054)
                                    let q2095 := RankCircuits.Cash.Proof.node q2094 q1097
                                    have q2096 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q2094 q1097) (@RankCircuits.Cash.Proof.aj ℝ q4 q2075 q2095)
                                    let q2097 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q1797
                                    let q2098 := RankCircuits.Cash.Proof.node q2075 q2095
                                    have q2099 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2096 (@RankCircuits.Cash.Proof.aj ℝ q4 q2097 q2098)
                                    let q2100 := RankCircuits.Cash.Proof.node q2097 q2098
                                    have q2101 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2099 (@RankCircuits.Cash.Proof.aj ℝ q4 q2100 q2049)
                                    have q2102 := @RankCircuits.Cash.Proof.aj ℝ q4 q2083 (RankCircuits.Cash.Proof.node q2100 q2049)
                                    have q2103 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2101 q2102
                                    have q2104 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q2069 (RankCircuits.Cash.Proof.heqMul _ _ _ q2087 q2093) q2103
                                    let q2105 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨10000, 0, 0⟩ q221) q2000) q2020) q2035
                                    let q2106 := RankCircuits.Cash.Proof.node q2105 q2095
                                    have q2107 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q2105 q2095) (@RankCircuits.Cash.Proof.aj ℝ q4 q2075 q2106)
                                    let q2108 := RankCircuits.Cash.Proof.node q2075 q2106
                                    have q2109 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2107 (@RankCircuits.Cash.Proof.aj ℝ q4 q2097 q2108)
                                    let q2110 := RankCircuits.Cash.Proof.node q2001 q2036
                                    let q2111 := RankCircuits.Cash.Proof.node q2097 q2108
                                    let q2112 := RankCircuits.Cash.Proof.node q2049 q2110
                                    have q2113 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2109 (@RankCircuits.Cash.Proof.ajs ℝ q4 q2110 q2049) (@RankCircuits.Cash.Proof.aj ℝ q4 q2111 q2112)
                                    let q2114 := RankCircuits.Cash.Proof.leaf ⟨0, 10000, 0⟩ q206
                                    let q2115 := RankCircuits.Cash.Proof.node q2114 q2019
                                    have q2116 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2115 q2083) (RankCircuits.Cash.Proof.node q2111 q2112)
                                    have q2117 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q2115 q2083) q2113 q2116
                                    have q2118 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q2038 q2104 q2117
                                    have q2119 := @RankCircuits.Cash.Proof.left1 ℝ _ q1936 q1942 q2075 RankCircuits.Cash.Proof.z q1936 q2081 (@RankCircuits.Cash.Proof.azr ℝ q4 q1936)
                                    let q2120 := RankCircuits.Cash.Proof.node q1936 q1976
                                    have q2121 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.node q1936 q1942) q1976 q2075 q1936 q2120 q2119 (@RankCircuits.Cash.Proof.aj ℝ q4 q1936 q1976)
                                    have q2122 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2121 (@RankCircuits.Cash.Proof.aj ℝ q4 q2120 q2106)
                                    let q2123 := RankCircuits.Cash.Proof.node q2120 q2106
                                    have q2124 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2122 (@RankCircuits.Cash.Proof.aj ℝ q4 q2097 q2123)
                                    let q2125 := RankCircuits.Cash.Proof.node q1977 q2049
                                    have q2126 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1977 q2049) (@RankCircuits.Cash.Proof.aj ℝ q4 q2125 q2110)
                                    let q2127 := RankCircuits.Cash.Proof.node q2125 q2110
                                    have q2128 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2126 (@RankCircuits.Cash.Proof.aj ℝ q4 q2127 q1937)
                                    let q2129 := RankCircuits.Cash.Proof.node q2097 q2123
                                    let q2130 := RankCircuits.Cash.Proof.node q2127 q1937
                                    have q2131 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2124 q2128 (@RankCircuits.Cash.Proof.aj ℝ q4 q2129 q2130)
                                    let q2132 := RankCircuits.Cash.Proof.node q2083 q1940
                                    have q2133 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1940 q2083) (@RankCircuits.Cash.Proof.aj ℝ q4 q1362 q2132)
                                    let q2134 := RankCircuits.Cash.Proof.node q2115 q1975
                                    let q2135 := RankCircuits.Cash.Proof.node q1362 q2132
                                    have q2136 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1975 q2115) q2133 (@RankCircuits.Cash.Proof.aj ℝ q4 q2134 q2135)
                                    have q2137 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2134 q2135) (RankCircuits.Cash.Proof.node q2129 q2130)
                                    have q2138 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2136 q2131 q2137
                                    have q2139 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q1980 q2118 q2138
                                    let q2140 := RankCircuits.Cash.Proof.node q1883 q1975
                                    have q2141 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1883 q1975) (@RankCircuits.Cash.Proof.aj ℝ q4 q2140 q1848)
                                    let q2142 := RankCircuits.Cash.Proof.node q2140 q1848
                                    have q2143 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2141 (@RankCircuits.Cash.Proof.aj ℝ q4 q1847 q2142)
                                    let q2144 := RankCircuits.Cash.Proof.node q1847 q2142
                                    have q2145 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2143 (@RankCircuits.Cash.Proof.aj ℝ q4 q2115 q2144)
                                    let q2146 := RankCircuits.Cash.Proof.node q1921 q1362
                                    have q2147 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1921 q1362) (@RankCircuits.Cash.Proof.aj ℝ q4 q2146 q2132)
                                    have q2148 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2115 q2144) (RankCircuits.Cash.Proof.node q2146 q2132)
                                    have q2149 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2145 q2147 q2148
                                    have q2150 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1797 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
                                    have q2151 := @RankCircuits.Cash.Proof.left1 ℝ _ q1793 q1819 q2097 RankCircuits.Cash.Proof.z q1793 q2150 (@RankCircuits.Cash.Proof.azr ℝ q4 q1793)
                                    let q2152 := RankCircuits.Cash.Proof.node q1793 q1832
                                    have q2153 := @RankCircuits.Cash.Proof.left0 ℝ _ q1823 q1832 q2097 q1793 q2152 q2151 (@RankCircuits.Cash.Proof.aj ℝ q4 q1793 q1832)
                                    have q2154 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2153 (@RankCircuits.Cash.Proof.aj ℝ q4 q1909 q2152)
                                    let q2155 := RankCircuits.Cash.Proof.node q1909 q2152
                                    have q2156 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2154 (@RankCircuits.Cash.Proof.aj ℝ q4 q2155 q1912)
                                    have q2157 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q221 (⟨0, 512, 0⟩) (⟨10000, 0, 0⟩) (⟨9488, 0, 0⟩) rfl
                                    let q2158 := RankCircuits.Cash.Proof.leaf ⟨9488, 0, 0⟩ q221
                                    have q2159 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2157 (@RankCircuits.Cash.Proof.aj ℝ q4 q2158 q2000)
                                    let q2160 := RankCircuits.Cash.Proof.node q2158 q2000
                                    have q2161 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2159 (@RankCircuits.Cash.Proof.aj ℝ q4 q2160 q2020)
                                    let q2162 := RankCircuits.Cash.Proof.node q2160 q2020
                                    have q2163 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2161 (@RankCircuits.Cash.Proof.aj ℝ q4 q2162 q2035)
                                    let q2164 := RankCircuits.Cash.Proof.node q2162 q2035
                                    have q2165 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2163 (@RankCircuits.Cash.Proof.aj ℝ q4 q2164 q2095)
                                    let q2166 := RankCircuits.Cash.Proof.node q2164 q2095
                                    have q2167 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2165 (@RankCircuits.Cash.Proof.aj ℝ q4 q2120 q2166)
                                    have q2168 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2156 q2167 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    let q2169 := RankCircuits.Cash.Proof.node q1794 q2110
                                    have q2170 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1794 q2110) (@RankCircuits.Cash.Proof.aj ℝ q4 q2125 q2169)
                                    let q2171 := RankCircuits.Cash.Proof.node q2125 q2169
                                    have q2172 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2170 (@RankCircuits.Cash.Proof.aj ℝ q4 q2171 q1937)
                                    have q2173 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q2155 q1912) (RankCircuits.Cash.Proof.node q2120 q2166))
                                      (RankCircuits.Cash.Proof.node q2171 q1937)
                                    have q2174 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2168 q2172 q2173
                                    have q2175 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2149 q2174 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q2176 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q1925 q2139 q2175
                                    have q2177 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q457 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2178 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q457 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2179 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q457) q1954 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q457) RankCircuits.Cash.Proof.z q1954 q2178
                                      (@RankCircuits.Cash.Proof.azl ℝ q4 q1954)
                                    have q2180 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q467 q1956 q911 q2177 q2179
                                    have q2181 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2178 q1965 q132
                                    have q2182 := RankCircuits.Cash.L.negD _ _ 4 q2181 (RankCircuits.Cash.L.packD _ _ q2180)
                                    have q2183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q457) rfl
                                    have q2184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1953) rfl
                                    let q2185 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1953
                                    have q2186 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2183 q2184 (@RankCircuits.Cash.Proof.aj ℝ q4 q458 q2185)
                                    have q2187 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q433 q2186 q2182
                                    have q2188 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q458 q2185) RankCircuits.Cash.Proof.Kind.eq q2187
                                    have q2189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10240101376, 0⟩) (⟨0, 10240101376, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q457) rfl
                                    have q2190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 10240101376, 0⟩) (⟨5120050688, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1953) rfl
                                    let q2191 := RankCircuits.Cash.Proof.leaf ⟨0, 10240101376, 0⟩ q457
                                    let q2192 := RankCircuits.Cash.Proof.leaf ⟨5120050688, 0, 0⟩ q1953
                                    have q2193 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2189 q2190 (@RankCircuits.Cash.Proof.aj ℝ q4 q2191 q2192)
                                    have q2194 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1170
                                    have q2195 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1148 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2196 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1148 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q2197 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1170) 1 RankCircuits.Cash.Proof.eps
                                    let q2198 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2197
                                    have q2199 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2196 (@RankCircuits.Cash.Proof.azl ℝ q4 q2198)
                                    have q2200 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1154 q2194 q1171 q2195 q2199
                                    have q2201 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q2197 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q2202 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2196 q2201 q132
                                    have q2203 := RankCircuits.Cash.L.negD _ _ 4 q2202 (RankCircuits.Cash.L.packD _ _ q2200)
                                    have q2204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1148) rfl
                                    have q2205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q2197) rfl
                                    have q2206 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2204 q2205 (@RankCircuits.Cash.Proof.aj ℝ _ q1149 _)
                                    have q2207 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q433 q2206 q2203
                                    have q2208 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1149 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2197)) RankCircuits.Cash.Proof.Kind.eq q2207
                                    have q2209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1148) rfl
                                    have q2210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨64, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q2197) rfl
                                    have q2211 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2209 q2210 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q2212 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1345 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2213 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1345 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2214 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2040)
                                    have q2215 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2213 q2214
                                    have q2216 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1341 q2039 q483 q2212 q2215
                                    have q2217 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q2040 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q2218 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1345) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2040) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1345)
                                      (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2040) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2213 q2217 q132
                                    have q2219 := RankCircuits.Cash.L.negD _ _ 4 q2218 (RankCircuits.Cash.L.packD _ _ q2216)
                                    have q2220 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1345) rfl
                                    have q2221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q2040) rfl
                                    let q2222 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2040
                                    have q2223 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2220 q2221 (@RankCircuits.Cash.Proof.aj ℝ q4 q1346 q2222)
                                    have q2224 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q433 q2223 q2219
                                    have q2225 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1346 q2222) RankCircuits.Cash.Proof.Kind.eq q2224
                                    have q2226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40960405504, 0⟩) (⟨0, 40960405504, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1345) rfl
                                    have q2227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 40960405504, 0⟩) (⟨20480202752, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q2040) rfl
                                    let q2228 := RankCircuits.Cash.Proof.leaf ⟨0, 40960405504, 0⟩ q1345
                                    let q2229 := RankCircuits.Cash.Proof.leaf ⟨20480202752, 0, 0⟩ q2040
                                    have q2230 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2226 q2227 (@RankCircuits.Cash.Proof.aj ℝ q4 q2228 q2229)
                                    let q2232 := RankCircuits.Cash.Proof.node q1149 (RankCircuits.Cash.Proof.node q2198 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1510))
                                    have q2233 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q2197 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q2234 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1510)
                                    have q2235 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2233 q2234
                                    have q2236 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1156 q2235 q2234
                                    have q2237 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q2194 q1154 q1509 q1168 (@RankCircuits.Cash.Proof.ajs ℝ q4 q2198 q1149) q2236
                                    have q2238 := @RankCircuits.Cash.L.weaken ℝ _ q1167 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1175)
                                    have q2239 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1510 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q2240 := @RankCircuits.Cash.Proof.both ℝ _ q2198 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1510) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2197) (RankCircuits.Cash.Proof.leaf
                                      ⟨1, 0, 0⟩ q1510) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2201 q2239 q132
                                    have q2241 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1187 q2240 q132
                                    have q2243 := fun (q2231 : RankCircuits.Cash.L.D q2232 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2237 q2238 (RankCircuits.Cash.L.negD _ _ _ q2241 q2231)
                                    have q2244 := @RankCircuits.Cash.L.unpackD ℝ q4 q2232 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2243)
                                    have q2245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1148) rfl
                                    have q2246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q2197) rfl
                                    have q2247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1510) rfl
                                    let q2248 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q2197
                                    let q2249 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q1510
                                    have q2250 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2246 q2247 (@RankCircuits.Cash.Proof.aj ℝ q4 q2248 q2249)
                                    have q2251 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q1148) (RankCircuits.Cash.Proof.node q2248 q2249)
                                    have q2252 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2245 q2250 q2251
                                    have q2253 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2225 q2230) (RankCircuits.Cash.Proof.heqMul _ _ _ q2244 q2252)
                                      (@RankCircuits.Cash.Proof.both ℝ _ q2228 q2229 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2228 _) (@RankCircuits.Cash.Proof.right1 ℝ _ q2248 q2249 q2229 _ _
                                      (@RankCircuits.Cash.Proof.aj ℝ _ q2229 q2249) (@RankCircuits.Cash.Proof.aj ℝ _ q2248 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    have q2254 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1148 (⟨64, 0, 0⟩) (⟨32, 0, 0⟩) (⟨96, 0, 0⟩) rfl
                                    let q2255 := RankCircuits.Cash.Proof.leaf ⟨96, 0, 0⟩ q1148
                                    have q2256 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2254 (@RankCircuits.Cash.Proof.aj ℝ q4 q2228 q2255)
                                    have q2257 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q2197 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                    let q2258 := RankCircuits.Cash.Proof.node q2229 q2249
                                    have q2259 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2257 (@RankCircuits.Cash.Proof.azl ℝ q4 q2258)
                                    have q2260 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2228 q2255) q2258
                                    have q2261 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2256 q2259 q2260
                                    have q2262 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2208 q2211) q2253 q2261
                                    have q2263 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2188 q2193) q2262 (@RankCircuits.Cash.Proof.both ℝ _ q2191 q2192 _ q2258 _ _ _
                                      (@RankCircuits.Cash.Proof.aj ℝ _ q2191 _) (@RankCircuits.Cash.Proof.aj ℝ _ q2192 q2258) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    let q2265 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q98) 1 RankCircuits.Cash.Proof.eps
                                    let q2266 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2265
                                    let q2267 := RankCircuits.Cash.Proof.node q403 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1783) q2266)
                                    have q2268 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q98
                                    have q2269 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q2265 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let q2270 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1783
                                    have q2271 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2269 (@RankCircuits.Cash.Proof.azr ℝ q4 q2270)
                                    have q2272 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q404 q2271 (@RankCircuits.Cash.Proof.azl ℝ q4 q2270)
                                    have q2273 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q2268 q401 q1781 q96 (@RankCircuits.Cash.Proof.ajs ℝ q4 q2266 q403) q2272
                                    have q2274 := @RankCircuits.Cash.L.weaken ℝ _ q95 1 3 rfl (RankCircuits.Cash.L.refute _ _ q170)
                                    have q2275 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1783 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q2276 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q2265 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q2277 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1783) q2266 q2270 (RankCircuits.Cash.Proof.leaf
                                      ⟨0, 1, 0⟩ q2265) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2275 q2276 q132
                                    have q2278 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1870 q2277 q132
                                    have q2280 := fun (q2264 : RankCircuits.Cash.L.D q2267 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2273 q2274 (RankCircuits.Cash.L.negD _ _ _ q2278 q2264)
                                    have q2281 := @RankCircuits.Cash.L.unpackD ℝ q4 q2267 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2280)
                                    have q2282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 80000, 0⟩) (⟨0, 80000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q395) rfl
                                    have q2283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 80000, 0⟩) (⟨80000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1783) rfl
                                    have q2284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 80000, 0⟩) (⟨0, 80000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q2265) rfl
                                    let q2285 := RankCircuits.Cash.Proof.leaf ⟨80000, 0, 0⟩ q1783
                                    let q2286 := RankCircuits.Cash.Proof.leaf ⟨0, 80000, 0⟩ q2265
                                    have q2287 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2283 q2284 (@RankCircuits.Cash.Proof.aj ℝ q4 q2285 q2286)
                                    let q2288 := RankCircuits.Cash.Proof.leaf ⟨0, 80000, 0⟩ q395
                                    have q2289 := @RankCircuits.Cash.Proof.aj ℝ q4 q2288 (RankCircuits.Cash.Proof.node q2285 q2286)
                                    have q2290 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2282 q2287 q2289
                                    let q2292 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q32) 1 RankCircuits.Cash.Proof.eps
                                    let q2293 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1766 q222) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2292)
                                    have q2294 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q32
                                    have q2295 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1765 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q2296 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2295 q225 q132
                                    let q2297 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2292
                                    have q2298 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2296 (@RankCircuits.Cash.Proof.azl ℝ q4 q2297)
                                    have q2299 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1762 q75 q2294 q33 (@RankCircuits.Cash.Proof.aj ℝ q4 q1766 q222) q2298
                                    have q2300 := @RankCircuits.Cash.L.weaken ℝ _ q32 1 3 rfl (RankCircuits.Cash.L.refute _ _ q257)
                                    have q2302 := fun (q2291 : RankCircuits.Cash.L.D q2293 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2299 q2300 (@RankCircuits.Cash.L.negD ℝ _ q2293 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q2297 _ _ _
                                      (@RankCircuits.Cash.Proof.both ℝ _ q1766 q222 _ q227 _ _ _ q1769 q1808 q132) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q2292 _ _ (@Eq.refl Bool true)) q132) q2291)
                                    have q2303 := @RankCircuits.Cash.L.unpackD ℝ q4 q2293 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2302)
                                    have q2304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q2292) rfl
                                    have q2305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1765) rfl
                                    have q2306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q221) rfl
                                    have q2307 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2305 q2306 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    let q2308 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q1765
                                    let q2309 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q221
                                    let q2310 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q2292
                                    have q2311 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2308 q2309) q2310
                                    have q2312 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2307 q2304 q2311
                                    have q2313 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2281 q2290) (RankCircuits.Cash.Proof.heqMul _ _ _ q2303 q2312)
                                      (@RankCircuits.Cash.Proof.both ℝ _ q2288 _ _ q2310 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q2308 q2309 q2288 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2288 q2308)
                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ q2309)) (@RankCircuits.Cash.Proof.left0 ℝ _ q2285 q2286 q2310 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2285 q2310) (@RankCircuits.Cash.Proof.aj ℝ _ _ q2286))
                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    have q2314 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q342 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2315 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q342 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q2316 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q342
                                    have q2317 := @RankCircuits.Cash.Proof.left0 ℝ _ q2316 q9 q349 RankCircuits.Cash.Proof.z q9 q2315 (@RankCircuits.Cash.Proof.azl ℝ q4 q9)
                                    have q2318 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q338 q14 q18 q2314 q2317
                                    have q2319 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2315 q293 q132
                                    have q2320 := RankCircuits.Cash.L.negD _ _ 4 q2319 (RankCircuits.Cash.L.packD _ _ q2318)
                                    have q2321 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q342) rfl
                                    have q2322 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                    let q2323 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q8
                                    have q2324 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2321 q2322 (@RankCircuits.Cash.Proof.aj ℝ q4 q343 q2323)
                                    have q2325 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q433 q2324 q2320
                                    have q2326 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q343 q2323) RankCircuits.Cash.Proof.Kind.eq q2325
                                    have q2327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q342) rfl
                                    have q2328 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                    have q2329 := @RankCircuits.Cash.Proof.mulL ℝ _ q343 q2323 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q2316 q9 (RankCircuits.Cash.Proof.node q2316 q9) q2327 q2328
                                      (@RankCircuits.Cash.Proof.aj ℝ q4 q2316 q9)
                                    let q2330 := RankCircuits.Cash.Proof.node q2285 q2310
                                    let q2331 := RankCircuits.Cash.Proof.node q2330 q9
                                    have q2332 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q2330 q9) (@RankCircuits.Cash.Proof.aj ℝ q4 q2331 q2286)
                                    let q2333 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q2288 q2308) q2309
                                    let q2334 := RankCircuits.Cash.Proof.node q2331 q2286
                                    have q2335 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2332 (@RankCircuits.Cash.Proof.aj ℝ q4 q2333 q2334)
                                    have q2336 := @RankCircuits.Cash.Proof.aj ℝ q4 q2316 (RankCircuits.Cash.Proof.node q2333 q2334)
                                    have q2337 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2335 q2336
                                    have q2338 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q2313 (RankCircuits.Cash.Proof.heqMul _ _ _ q2326 q2329) q2337
                                    let q2340 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q222 q2055) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1991)
                                    have q2341 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q2054 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q2342 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q225 q2341 q132
                                    have q2343 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1991)
                                    have q2344 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2342 q2343
                                    have q2345 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q2051 q75 q1990 q50 (@RankCircuits.Cash.Proof.ajs ℝ q4 q2055 q222) q2344
                                    have q2346 := @RankCircuits.Cash.L.weaken ℝ _ q49 1 3 rfl (RankCircuits.Cash.L.refute _ _ q247)
                                    have q2348 := fun (q2339 : RankCircuits.Cash.L.D q2340 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2345 q2346 (@RankCircuits.Cash.L.negD ℝ _ q2340 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                      (@RankCircuits.Cash.Proof.both ℝ _ q222 q2055 q227 _ _ _ _ q1808 q2058 q132) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q1991 _ _ (@Eq.refl Bool true)) q132) q2339)
                                    have q2349 := @RankCircuits.Cash.L.unpackD ℝ q4 q2340 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2348)
                                    have q2350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1991) rfl
                                    have q2351 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q221) rfl
                                    have q2352 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q2054) rfl
                                    have q2353 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2351 q2352 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    let q2354 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q2054
                                    let q2355 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q1991
                                    have q2356 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q221) q2354) q2355
                                    have q2357 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2353 q2350 q2356
                                    let q2359 := RankCircuits.Cash.Proof.node q1557 (RankCircuits.Cash.Proof.node q403 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2025))
                                    have q2360 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1556 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q2361 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2025)
                                    have q2362 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q404 q2361
                                    have q2363 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2360 q2362 q2361
                                    have q2364 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1552 q401 q2023 q105 (@RankCircuits.Cash.Proof.aj ℝ q4 q1557 q403) q2363
                                    have q2365 := @RankCircuits.Cash.L.weaken ℝ _ q104 1 3 rfl (RankCircuits.Cash.L.refute _ _ q164)
                                    have q2366 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1556 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q2367 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q2025 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q2368 := @RankCircuits.Cash.Proof.both ℝ _ q403 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2025) q396 (RankCircuits.Cash.Proof.leaf
                                      ⟨1, 0, 0⟩ q2025) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1870 q2367 q132
                                    have q2369 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2366 q2368 q132
                                    have q2371 := fun (q2358 : RankCircuits.Cash.L.D q2359 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2364 q2365 (RankCircuits.Cash.L.negD _ _ _ q2369 q2358)
                                    have q2372 := @RankCircuits.Cash.L.unpackD ℝ q4 q2359 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2371)
                                    have q2373 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320000, 0⟩) (⟨0, 320000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1556) rfl
                                    have q2374 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320000, 0⟩) (⟨0, 320000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q395) rfl
                                    have q2375 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 320000, 0⟩) (⟨320000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q2025) rfl
                                    let q2376 := RankCircuits.Cash.Proof.leaf ⟨0, 320000, 0⟩ q395
                                    let q2377 := RankCircuits.Cash.Proof.leaf ⟨320000, 0, 0⟩ q2025
                                    have q2378 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2374 q2375 (@RankCircuits.Cash.Proof.aj ℝ q4 q2376 q2377)
                                    let q2379 := RankCircuits.Cash.Proof.leaf ⟨0, 320000, 0⟩ q1556
                                    have q2380 := @RankCircuits.Cash.Proof.aj ℝ q4 q2379 (RankCircuits.Cash.Proof.node q2376 q2377)
                                    have q2381 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2373 q2378 q2380
                                    have q2382 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2349 q2357) (RankCircuits.Cash.Proof.heqMul _ _ _ q2372 q2381)
                                      (@RankCircuits.Cash.Proof.right1 ℝ _ q2379 _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q2355 q2376 q2377 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q2376) (@RankCircuits.Cash.Proof.aj ℝ _ q2355 q2377)
                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q2379 _))
                                    have q2383 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q395 (⟨0, 80000, 0⟩) (⟨0, 320000, 0⟩) (⟨0, 400000, 0⟩) rfl
                                    let q2384 := RankCircuits.Cash.Proof.leaf ⟨0, 400000, 0⟩ q395
                                    have q2385 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2383 (@RankCircuits.Cash.Proof.aj ℝ q4 q2384 q2308)
                                    have q2386 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q221 (⟨0, 16, 0⟩) (⟨0, 256, 0⟩) (⟨0, 272, 0⟩) rfl
                                    let q2387 := RankCircuits.Cash.Proof.leaf ⟨0, 272, 0⟩ q221
                                    have q2388 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2386 (@RankCircuits.Cash.Proof.aj ℝ q4 q2387 q2354)
                                    let q2389 := RankCircuits.Cash.Proof.node q2384 q2308
                                    let q2390 := RankCircuits.Cash.Proof.node q2387 q2354
                                    have q2391 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2385 q2388 (@RankCircuits.Cash.Proof.aj ℝ q4 q2389 q2390)
                                    let q2392 := RankCircuits.Cash.Proof.node q2355 q2377
                                    let q2393 := RankCircuits.Cash.Proof.node q2331 q2392
                                    have q2394 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q2331 q2392) (@RankCircuits.Cash.Proof.aj ℝ q4 q2393 q2286)
                                    let q2395 := RankCircuits.Cash.Proof.node q2389 q2390
                                    let q2396 := RankCircuits.Cash.Proof.node q2393 q2286
                                    have q2397 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2391 q2394 (@RankCircuits.Cash.Proof.aj ℝ q4 q2395 q2396)
                                    have q2398 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2316 q2379) (RankCircuits.Cash.Proof.node q2395 q2396)
                                    have q2399 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q2316 q2379) q2397 q2398
                                    have q2400 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q2338 q2382 q2399
                                    let q2401 := RankCircuits.Cash.Proof.node q2255 q2379
                                    have q2402 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q2255 q2379) (@RankCircuits.Cash.Proof.aj ℝ q4 q2228 q2401)
                                    let q2403 := RankCircuits.Cash.Proof.node q2316 q2191
                                    let q2404 := RankCircuits.Cash.Proof.node q2228 q2401
                                    have q2405 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q2191 q2316) q2402 (@RankCircuits.Cash.Proof.aj ℝ q4 q2403 q2404)
                                    let q2406 := RankCircuits.Cash.Proof.node q2192 q2258
                                    let q2407 := RankCircuits.Cash.Proof.node q2406 q2393
                                    have q2408 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q2406 q2393) (@RankCircuits.Cash.Proof.aj ℝ q4 q2407 q2286)
                                    let q2409 := RankCircuits.Cash.Proof.node q2407 q2286
                                    have q2410 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2408 (@RankCircuits.Cash.Proof.aj ℝ q4 q2395 q2409)
                                    have q2411 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2403 q2404) (RankCircuits.Cash.Proof.node q2395 q2409)
                                    have q2412 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2405 q2410 q2411
                                    have q2413 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q2263 q2400 q2412
                                    let q2415 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q470 q1112) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1072)
                                    have q2416 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1111 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q2417 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q472 q2416 q132
                                    have q2418 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1072)
                                    have q2419 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2417 q2418
                                    have q2420 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1108 q466 q1070 q496 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1112 q470) q2419
                                    have q2421 := @RankCircuits.Cash.L.weaken ℝ _ q495 1 3 rfl (RankCircuits.Cash.L.refute _ _ q570)
                                    have q2423 := fun (q2414 : RankCircuits.Cash.L.D q2415 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2420 q2421 (@RankCircuits.Cash.L.negD ℝ _ q2415 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                      (@RankCircuits.Cash.Proof.both ℝ _ q470 q1112 _ _ _ _ _ q930 q1115 q132) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q1072 _ _ (@Eq.refl Bool true)) q132) q2414)
                                    have q2424 := @RankCircuits.Cash.L.unpackD ℝ q4 q2415 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2423)
                                    have q2425 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 327683244032, 0⟩) (⟨327683244032, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1072) rfl
                                    have q2426 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 327683244032, 0⟩) (⟨0, 327683244032, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q461) rfl
                                    have q2427 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 327683244032, 0⟩) (⟨0, 327683244032, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1111) rfl
                                    have q2428 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2426 q2427 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    let q2429 := RankCircuits.Cash.Proof.leaf ⟨0, 327683244032, 0⟩ q461
                                    let q2430 := RankCircuits.Cash.Proof.leaf ⟨0, 327683244032, 0⟩ q1111
                                    let q2431 := RankCircuits.Cash.Proof.leaf ⟨327683244032, 0, 0⟩ q1072
                                    have q2432 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2429 q2430) q2431
                                    have q2433 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2428 q2425 q2432
                                    have q2434 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1786 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2435 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1786 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2436 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1927)
                                    have q2437 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2435 q2436
                                    have q2438 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1782 q1926 q89 q2434 q2437
                                    have q2439 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1927 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q2440 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1786) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1927) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1786)
                                      (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1927) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2435 q2439 q132
                                    have q2441 := RankCircuits.Cash.L.negD _ _ 4 q2440 (RankCircuits.Cash.L.packD _ _ q2438)
                                    have q2442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1786) rfl
                                    have q2443 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1927) rfl
                                    let q2444 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1927
                                    have q2445 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2442 q2443 (@RankCircuits.Cash.Proof.aj ℝ q4 q1787 q2444)
                                    have q2446 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q433 q2445 q2441
                                    have q2447 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1787 q2444) RankCircuits.Cash.Proof.Kind.eq q2446
                                    have q2448 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40000, 0⟩) (⟨0, 40000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1786) rfl
                                    have q2449 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 40000, 0⟩) (⟨20000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1927) rfl
                                    let q2450 := RankCircuits.Cash.Proof.leaf ⟨0, 40000, 0⟩ q1786
                                    let q2451 := RankCircuits.Cash.Proof.leaf ⟨20000, 0, 0⟩ q1927
                                    have q2452 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2448 q2449 (@RankCircuits.Cash.Proof.aj ℝ q4 q2450 q2451)
                                    have q2453 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2074 q294 q132
                                    have q2454 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q10))
                                    have q2455 := RankCircuits.Cash.Proof.normNeg _ _ _ q1525 q2080
                                    have q2456 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q11)
                                    have q2457 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q2458 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Real.log q11) q295 q13 q2456 q2457
                                    have q2459 := @RankCircuits.Cash.Proof.normSub ℝ _ (-Real.log q10) (Real.log q11) q2083 q13 (RankCircuits.Cash.Proof.node q2083 q13) q2455 q2458 (@RankCircuits.Cash.Proof.aj ℝ q4 q2083 q13)
                                    have q2460 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q2459 q2454
                                    have q2461 := RankCircuits.Cash.L.negD _ _ 4 q2453 (RankCircuits.Cash.L.packD _ _ q2460)
                                    have q2462 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q2071 q295) RankCircuits.Cash.Proof.Kind.eq q2461
                                    have q2463 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q12) (@Eq.refl Bool true)
                                    have q2464 := @RankCircuits.Cash.Proof.mulL ℝ _ q2071 q295 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q2083 q13 (RankCircuits.Cash.Proof.node q2083 q13) q2088 q2463
                                      (@RankCircuits.Cash.Proof.aj ℝ q4 q2083 q13)
                                    have q2465 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2447 q2452) (RankCircuits.Cash.Proof.heqMul _ _ _ q2462 q2464)
                                      (@RankCircuits.Cash.Proof.right1 ℝ _ q2083 q13 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q2450 q2451 q13 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2451 q13) (@RankCircuits.Cash.Proof.aj ℝ _ q2450 _))
                                      (@RankCircuits.Cash.Proof.aj ℝ _ q2083 _))
                                    have q2466 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2424 q2433) q2465 (@RankCircuits.Cash.Proof.both ℝ _ _ q2431 q2083 _ _ _ _
                                      (@RankCircuits.Cash.Proof.left1 ℝ _ q2429 q2430 q2083 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2430 q2083) (@RankCircuits.Cash.Proof.aj ℝ _ q2429 _)) (@RankCircuits.Cash.Proof.right1 ℝ _ q2450 _ q2431 _ _
                                      (@RankCircuits.Cash.Proof.aj ℝ _ q2431 _) (@RankCircuits.Cash.Proof.aj ℝ _ q2450 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    have q2467 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q2292 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2468 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q2292 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2469 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q781)
                                    have q2470 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2468 q2469
                                    have q2471 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2294 q780 q30 q2467 q2470
                                    have q2472 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q781 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q2473 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2292) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q781) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2292)
                                      (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q781) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2468 q2472 q132
                                    have q2474 := RankCircuits.Cash.L.negD _ _ 4 q2473 (RankCircuits.Cash.L.packD _ _ q2471)
                                    have q2475 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q2292) rfl
                                    have q2476 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q781) rfl
                                    let q2477 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q781
                                    have q2478 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2475 q2476 (@RankCircuits.Cash.Proof.aj ℝ q4 q2297 q2477)
                                    have q2479 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q433 q2478 q2474
                                    have q2480 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q2297 q2477) RankCircuits.Cash.Proof.Kind.eq q2479
                                    have q2481 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q2292) rfl
                                    have q2482 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q781) rfl
                                    let q2483 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q2292
                                    let q2484 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q781
                                    have q2485 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2481 q2482 (@RankCircuits.Cash.Proof.aj ℝ q4 q2483 q2484)
                                    have q2486 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q2028 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2487 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q2028 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2488 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2028) q2266 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2028) RankCircuits.Cash.Proof.z q2266 q2487
                                      (@RankCircuits.Cash.Proof.azl ℝ q4 q2266)
                                    have q2489 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2024 q2268 q99 q2486 q2488
                                    have q2490 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2487 q2276 q132
                                    have q2491 := RankCircuits.Cash.L.negD _ _ 4 q2490 (RankCircuits.Cash.L.packD _ _ q2489)
                                    have q2492 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q2028) rfl
                                    have q2493 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q2265) rfl
                                    let q2494 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2265
                                    have q2495 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2492 q2493 (@RankCircuits.Cash.Proof.aj ℝ q4 q2029 q2494)
                                    have q2496 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q433 q2495 q2491
                                    have q2497 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q2029 q2494) RankCircuits.Cash.Proof.Kind.eq q2496
                                    have q2498 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 160000, 0⟩) (⟨0, 160000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q2028) rfl
                                    have q2499 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 160000, 0⟩) (⟨80000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q2265) rfl
                                    let q2500 := RankCircuits.Cash.Proof.leaf ⟨0, 160000, 0⟩ q2028
                                    let q2501 := RankCircuits.Cash.Proof.leaf ⟨80000, 0, 0⟩ q2265
                                    have q2502 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2498 q2499 (@RankCircuits.Cash.Proof.aj ℝ q4 q2500 q2501)
                                    have q2503 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2480 q2485) (RankCircuits.Cash.Proof.heqMul _ _ _ q2497 q2502)
                                      (@RankCircuits.Cash.Proof.right1 ℝ _ q2500 q2501 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q2483 q2484 q2501 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2484 q2501) (@RankCircuits.Cash.Proof.aj ℝ _ q2483 _))
                                      (@RankCircuits.Cash.Proof.aj ℝ _ q2500 _))
                                    have q2504 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q662 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2505 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q662 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2506 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q662) q1052 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q662) RankCircuits.Cash.Proof.z q1052 q2505
                                      (@RankCircuits.Cash.Proof.azl ℝ q4 q1052)
                                    have q2507 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q658 q1051 q65 q2504 q2506
                                    have q2508 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1049 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q2509 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2505 q2508 q132
                                    have q2510 := RankCircuits.Cash.L.negD _ _ 4 q2509 (RankCircuits.Cash.L.packD _ _ q2507)
                                    have q2511 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q662) rfl
                                    have q2512 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1049) rfl
                                    let q2513 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1049
                                    have q2514 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2511 q2512 (@RankCircuits.Cash.Proof.aj ℝ q4 q663 q2513)
                                    have q2515 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q433 q2514 q2510
                                    have q2516 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q663 q2513) RankCircuits.Cash.Proof.Kind.eq q2515
                                    have q2517 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q662) rfl
                                    have q2518 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2048, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1049) rfl
                                    let q2519 := RankCircuits.Cash.Proof.leaf ⟨0, 2048, 0⟩ q662
                                    let q2520 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q1049
                                    have q2521 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2517 q2518 (@RankCircuits.Cash.Proof.aj ℝ q4 q2519 q2520)
                                    have q2522 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q326 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2523 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q326 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2524 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q326) q881 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q326) RankCircuits.Cash.Proof.z q881 q2523
                                      (@RankCircuits.Cash.Proof.azl ℝ q4 q881)
                                    have q2525 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q322 q883 q895 q2522 q2524
                                    have q2526 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2523 q929 q132
                                    have q2527 := RankCircuits.Cash.L.negD _ _ 4 q2526 (RankCircuits.Cash.L.packD _ _ q2525)
                                    have q2528 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q326) rfl
                                    have q2529 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q880) rfl
                                    let q2530 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q880
                                    have q2531 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2528 q2529 (@RankCircuits.Cash.Proof.aj ℝ q4 q327 q2530)
                                    have q2532 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q433 q2531 q2527
                                    have q2533 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q327 q2530) RankCircuits.Cash.Proof.Kind.eq q2532
                                    have q2534 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 640006336, 0⟩) (⟨0, 640006336, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q326) rfl
                                    have q2535 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 640006336, 0⟩) (⟨320003168, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q880) rfl
                                    let q2536 := RankCircuits.Cash.Proof.leaf ⟨0, 640006336, 0⟩ q326
                                    let q2537 := RankCircuits.Cash.Proof.leaf ⟨320003168, 0, 0⟩ q880
                                    have q2538 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2534 q2535 (@RankCircuits.Cash.Proof.aj ℝ q4 q2536 q2537)
                                    have q2539 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1952 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2540 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1952 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q2541 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q799)
                                    have q2542 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2540 q2541
                                    have q2543 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1957 q796 q903 q2539 q2542
                                    have q2544 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q799 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q2545 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1952) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q799) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1952)
                                      (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q799) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2540 q2544 q132
                                    have q2546 := RankCircuits.Cash.L.negD _ _ 4 q2545 (RankCircuits.Cash.L.packD _ _ q2543)
                                    have q2547 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1952) rfl
                                    have q2548 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q799) rfl
                                    let q2549 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q799
                                    have q2550 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2547 q2548 (@RankCircuits.Cash.Proof.aj ℝ q4 q1959 q2549)
                                    have q2551 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q433 q2550 q2546
                                    have q2552 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1959 q2549) RankCircuits.Cash.Proof.Kind.eq q2551
                                    have q2553 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5120050688, 0⟩) (⟨0, 5120050688, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1952) rfl
                                    have q2554 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 5120050688, 0⟩) (⟨2560025344, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q799) rfl
                                    let q2555 := RankCircuits.Cash.Proof.leaf ⟨0, 5120050688, 0⟩ q1952
                                    let q2556 := RankCircuits.Cash.Proof.leaf ⟨2560025344, 0, 0⟩ q799
                                    have q2557 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2553 q2554 (@RankCircuits.Cash.Proof.aj ℝ q4 q2555 q2556)
                                    have q2558 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2533 q2538) (RankCircuits.Cash.Proof.heqMul _ _ _ q2552 q2557)
                                      (@RankCircuits.Cash.Proof.left1 ℝ _ q2536 q2537 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q2555 q2556 q2537 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2537 q2556) (@RankCircuits.Cash.Proof.aj ℝ _ q2555 _))
                                      (@RankCircuits.Cash.Proof.aj ℝ _ q2536 _))
                                    have q2559 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2516 q2521) q2558 (@RankCircuits.Cash.Proof.both ℝ _ q2519 q2520 q2536 _ _ _ _
                                      (@RankCircuits.Cash.Proof.ajs ℝ _ q2519 q2536) (@RankCircuits.Cash.Proof.right1 ℝ _ q2555 _ q2520 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2520 _) (@RankCircuits.Cash.Proof.aj ℝ _ q2555 _))
                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    let q2560 := RankCircuits.Cash.Proof.node q2484 q2501
                                    let q2561 := RankCircuits.Cash.Proof.node q2520 (RankCircuits.Cash.Proof.node q2537 q2556)
                                    let q2562 := RankCircuits.Cash.Proof.node q2560 q2561
                                    have q2563 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q2560 q2561) (@RankCircuits.Cash.Proof.aj ℝ q4 q2483 q2562)
                                    let q2564 := RankCircuits.Cash.Proof.node q2555 q2500
                                    let q2565 := RankCircuits.Cash.Proof.node q2483 q2562
                                    have q2566 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q2500 q2555) q2563 (@RankCircuits.Cash.Proof.aj ℝ q4 q2564 q2565)
                                    have q2567 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2536 q2519) (RankCircuits.Cash.Proof.node q2564 q2565)
                                    have q2568 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2566 q2567
                                    have q2569 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q2503 q2559 q2568
                                    let q2570 := RankCircuits.Cash.Proof.node q2519 q2429
                                    have q2571 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q2429 q2519) (@RankCircuits.Cash.Proof.aj ℝ q4 q2536 q2570)
                                    let q2572 := RankCircuits.Cash.Proof.node q2536 q2570
                                    let q2573 := RankCircuits.Cash.Proof.node q2430 q2083
                                    have q2574 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2571 (@RankCircuits.Cash.Proof.aj ℝ q4 q2572 q2573)
                                    let q2575 := RankCircuits.Cash.Proof.node q2431 (RankCircuits.Cash.Proof.node q2451 q13)
                                    let q2576 := RankCircuits.Cash.Proof.node q2575 q2562
                                    have q2577 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q2575 q2562) (@RankCircuits.Cash.Proof.aj ℝ q4 q2483 q2576)
                                    let q2578 := RankCircuits.Cash.Proof.node q2450 q2564
                                    let q2579 := RankCircuits.Cash.Proof.node q2483 q2576
                                    have q2580 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q2450 q2564) q2577 (@RankCircuits.Cash.Proof.aj ℝ q4 q2578 q2579)
                                    have q2581 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2572 q2573) (RankCircuits.Cash.Proof.node q2578 q2579)
                                    have q2582 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2574 q2580 q2581
                                    have q2583 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q2466 q2569 q2582
                                    let q2584 := RankCircuits.Cash.Proof.node q2536 q2316
                                    let q2585 := RankCircuits.Cash.Proof.node q2191 q2570
                                    have q2586 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q2316 q2536) (@RankCircuits.Cash.Proof.aj ℝ q4 q2191 q2570) (@RankCircuits.Cash.Proof.aj ℝ q4 q2584 q2585)
                                    let q2587 := RankCircuits.Cash.Proof.node q2083 q2401
                                    have q2588 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q2401 q2083) (@RankCircuits.Cash.Proof.aj ℝ q4 q2228 q2587)
                                    let q2589 := RankCircuits.Cash.Proof.node q2228 q2587
                                    have q2590 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2588 (@RankCircuits.Cash.Proof.aj ℝ q4 q2430 q2589)
                                    have q2591 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2584 q2585) (RankCircuits.Cash.Proof.node q2430 q2589)
                                    have q2592 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2586 q2590 q2591
                                    let q2593 := RankCircuits.Cash.Proof.node q2387 q2500
                                    have q2594 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q2387 q2500) (@RankCircuits.Cash.Proof.aj ℝ q4 q2593 q2354)
                                    let q2595 := RankCircuits.Cash.Proof.node q2593 q2354
                                    have q2596 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2594 (@RankCircuits.Cash.Proof.aj ℝ q4 q2555 q2595)
                                    have q2597 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2389 q2450) (RankCircuits.Cash.Proof.node q2555 q2595)
                                    have q2598 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q2389 q2450) q2596 q2597
                                    have q2599 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q2292 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                    have q2600 := @RankCircuits.Cash.Proof.left1 ℝ _ q2285 q2310 q2483 RankCircuits.Cash.Proof.z q2285 q2599 (@RankCircuits.Cash.Proof.azr ℝ q4 q2285)
                                    let q2601 := RankCircuits.Cash.Proof.node q2285 q9
                                    have q2602 := @RankCircuits.Cash.Proof.left0 ℝ _ q2330 q9 q2483 q2285 q2601 q2600 (@RankCircuits.Cash.Proof.aj ℝ q4 q2285 q9)
                                    have q2603 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2602 (@RankCircuits.Cash.Proof.aj ℝ q4 q2601 q2392)
                                    have q2604 := @RankCircuits.Cash.Proof.aj ℝ q4 q2406 (RankCircuits.Cash.Proof.node q2601 q2392)
                                    have q2605 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2603 q2604
                                    have q2606 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q2265 (⟨0, 80000, 0⟩) (⟨80000, 0, 0⟩) rfl
                                    have q2607 := @RankCircuits.Cash.Proof.right1 ℝ _ q2484 q2501 q2286 RankCircuits.Cash.Proof.z q2484 q2606 (@RankCircuits.Cash.Proof.azr ℝ q4 q2484)
                                    let q2608 := RankCircuits.Cash.Proof.node q2484 q2561
                                    have q2609 := @RankCircuits.Cash.Proof.right0 ℝ _ q2560 q2561 q2286 q2484 q2608 q2607 (@RankCircuits.Cash.Proof.aj ℝ q4 q2484 q2561)
                                    have q2610 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2609 (@RankCircuits.Cash.Proof.aj ℝ q4 q2575 q2608)
                                    have q2611 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2605 q2610 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q2612 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2598 q2611 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q2613 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2592 q2612 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q2614 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q2413 q2583 q2613
                                    have q2615 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q461 (⟨0, 5120050688, 0⟩) (⟨0, 327683244032, 0⟩) (⟨0, 332803294720, 0⟩) rfl
                                    let q2616 := RankCircuits.Cash.Proof.node q1883 q2519
                                    let q2617 := RankCircuits.Cash.Proof.leaf ⟨0, 332803294720, 0⟩ q461
                                    have q2618 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1883 q2519) q2615 (@RankCircuits.Cash.Proof.aj ℝ q4 q2616 q2617)
                                    let q2619 := RankCircuits.Cash.Proof.node q2616 q2617
                                    have q2620 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2618 (@RankCircuits.Cash.Proof.aj ℝ q4 q2619 q1848)
                                    let q2621 := RankCircuits.Cash.Proof.node q1847 q2191
                                    let q2622 := RankCircuits.Cash.Proof.node q2619 q1848
                                    have q2623 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1847 q2191) q2620 (@RankCircuits.Cash.Proof.aj ℝ q4 q2621 q2622)
                                    let q2624 := RankCircuits.Cash.Proof.node q2584 q2114
                                    have q2625 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q2114 q2584) (@RankCircuits.Cash.Proof.aj ℝ q4 q2624 q2019)
                                    have q2626 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2624 q2019) (RankCircuits.Cash.Proof.node q2621 q2622)
                                    have q2627 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2625 q2623 q2626
                                    have q2628 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1523 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                    have q2629 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1148 (⟨0, 1, 0⟩) (⟨96, 0, 0⟩) (⟨95, 0, 0⟩) rfl
                                    let q2630 := RankCircuits.Cash.Proof.leaf ⟨95, 0, 0⟩ q1148
                                    have q2631 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2629 (@RankCircuits.Cash.Proof.aj ℝ q4 q2630 q2379)
                                    let q2632 := RankCircuits.Cash.Proof.node q2630 q2379
                                    have q2633 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2628 q2631 (@RankCircuits.Cash.Proof.aj ℝ q4 q1528 q2632)
                                    let q2634 := RankCircuits.Cash.Proof.node q1528 q2632
                                    have q2635 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2633 (@RankCircuits.Cash.Proof.aj ℝ q4 q2228 q2634)
                                    let q2636 := RankCircuits.Cash.Proof.node q2430 q1362
                                    have q2637 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1362 q2430) (@RankCircuits.Cash.Proof.aj ℝ q4 q1921 q2636)
                                    have q2638 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1921 q2636) (RankCircuits.Cash.Proof.node q2228 q2634)
                                    have q2639 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2637 q2635 q2638
                                    have q2640 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2627 q2639 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q2641 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1786 (⟨40000, 0, 0⟩) (⟨0, 40000, 0⟩) rfl
                                    have q2642 := @RankCircuits.Cash.Proof.left0 ℝ _ q1793 q1832 q2450 RankCircuits.Cash.Proof.z q1832 q2641 (@RankCircuits.Cash.Proof.azl ℝ q4 q1832)
                                    have q2643 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q395 (⟨9360099, 0, 0⟩) (⟨0, 400000, 0⟩) (⟨8960099, 0, 0⟩) rfl
                                    have q2644 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1765 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                    have q2645 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2643 q2644 (@RankCircuits.Cash.Proof.azr ℝ _ _)
                                    let q2646 := RankCircuits.Cash.Proof.leaf ⟨8960099, 0, 0⟩ q395
                                    have q2647 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2645 q2642 (@RankCircuits.Cash.Proof.aj ℝ q4 q2646 q1832)
                                    have q2648 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2646 q1832) q1912
                                    have q2649 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2647 q2648
                                    have q2650 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1952 (⟨5120050688, 0, 0⟩) (⟨0, 5120050688, 0⟩) rfl
                                    have q2651 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2650 (@RankCircuits.Cash.Proof.azr ℝ q4 q1936)
                                    have q2652 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q2028 (⟨160000, 0, 0⟩) (⟨0, 160000, 0⟩) rfl
                                    have q2653 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q221 (⟨9488, 0, 0⟩) (⟨0, 272, 0⟩) (⟨9216, 0, 0⟩) rfl
                                    let q2654 := RankCircuits.Cash.Proof.leaf ⟨9216, 0, 0⟩ q221
                                    have q2655 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2653 (@RankCircuits.Cash.Proof.aj ℝ q4 q2654 q2000)
                                    let q2656 := RankCircuits.Cash.Proof.node q2654 q2000
                                    have q2657 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2655 (@RankCircuits.Cash.Proof.aj ℝ q4 q2656 q2020)
                                    let q2658 := RankCircuits.Cash.Proof.node q2656 q2020
                                    have q2659 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2657 q2652 (@RankCircuits.Cash.Proof.azr ℝ q4 q2658)
                                    have q2660 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q2054 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
                                    have q2661 := @RankCircuits.Cash.Proof.left1 ℝ _ q2048 (RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q2054) q2354 RankCircuits.Cash.Proof.z q2048 q2660 (@RankCircuits.Cash.Proof.azr ℝ q4 q2048)
                                    have q2662 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2661 (@RankCircuits.Cash.Proof.aj ℝ q4 q2048 q1097)
                                    let q2663 := RankCircuits.Cash.Proof.node q2048 q1097
                                    have q2664 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2659 q2662 (@RankCircuits.Cash.Proof.aj ℝ q4 q2658 q2663)
                                    have q2665 := @RankCircuits.Cash.Proof.aj ℝ q4 q1936 (RankCircuits.Cash.Proof.node q2658 q2663)
                                    have q2666 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2651 q2664 q2665
                                    have q2667 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2649 q2666 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q2668 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1953 (⟨0, 5120050688, 0⟩) (⟨5120050688, 0, 0⟩) rfl
                                    have q2669 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q2040 (⟨0, 20480202752, 0⟩) (⟨20480202752, 0, 0⟩) rfl
                                    have q2670 := @RankCircuits.Cash.Proof.right0 ℝ _ q2229 q2249 q2049 RankCircuits.Cash.Proof.z q2249 q2669 (@RankCircuits.Cash.Proof.azl ℝ q4 q2249)
                                    have q2671 := @RankCircuits.Cash.Proof.both ℝ _ q1977 q2049 q2192 q2258 RankCircuits.Cash.Proof.z q2249 q2249 q2668 q2670 (@RankCircuits.Cash.Proof.azl ℝ q4 q2249)
                                    have q2672 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1783 (⟨0, 80000, 0⟩) (⟨80000, 0, 0⟩) rfl
                                    have q2673 := @RankCircuits.Cash.Proof.right0 ℝ _ q2285 q9 q1794 RankCircuits.Cash.Proof.z q9 q2672 (@RankCircuits.Cash.Proof.azl ℝ q4 q9)
                                    have q2674 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1991 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                                    have q2675 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q2025 (⟨0, 320000, 0⟩) (⟨320000, 0, 0⟩) rfl
                                    have q2676 := @RankCircuits.Cash.Proof.both ℝ _ q2001 q2036 q2355 q2377 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2674 q2675 q132
                                    have q2677 := @RankCircuits.Cash.Proof.both ℝ _ q1794 q2110 q2601 q2392 q9 RankCircuits.Cash.Proof.z q9 q2673 q2676 (@RankCircuits.Cash.Proof.azr ℝ q4 q9)
                                    have q2678 := @RankCircuits.Cash.Proof.both ℝ _ q2125 q2169 q2406 (RankCircuits.Cash.Proof.node q2601 q2392) q2249 q9 (RankCircuits.Cash.Proof.node q2249 q9) q2671 q2677
                                      (@RankCircuits.Cash.Proof.aj ℝ q4 q2249 q9)
                                    have q2679 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1927 (⟨0, 20000, 0⟩) (⟨20000, 0, 0⟩) rfl
                                    have q2680 := @RankCircuits.Cash.Proof.right0 ℝ _ q2451 q13 q1937 RankCircuits.Cash.Proof.z q13 q2679 (@RankCircuits.Cash.Proof.azl ℝ q4 q13)
                                    have q2681 := @RankCircuits.Cash.Proof.right1 ℝ _ q2431 (RankCircuits.Cash.Proof.node q2451 q13) q1937 q13 (RankCircuits.Cash.Proof.node q2431 q13) q2680 (@RankCircuits.Cash.Proof.aj ℝ q4 q2431 q13)
                                    have q2682 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2431 q13) q2608
                                    have q2683 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2681 q2682
                                    have q2684 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2678 q2683 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q2685 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2667 q2684 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q2686 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2640 q2685 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q2687 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q2176 q2614 q2686
                                    have q2688 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q326 (⟨640006336, 0, 0⟩) (⟨0, 640006336, 0⟩) rfl
                                    have q2689 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q342 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                    have q2690 := @RankCircuits.Cash.Proof.both ℝ _ q333 q349 q2536 q2316 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2688 q2689 q132
                                    have q2691 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q206 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
                                    have q2692 := @RankCircuits.Cash.Proof.both ℝ _ q1002 q360 q2584 q2114 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2690 q2691 q132
                                    have q2693 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q392 (⟨2560000, 0, 0⟩) (⟨0, 2560000, 0⟩) rfl
                                    have q2694 := @RankCircuits.Cash.Proof.both ℝ _ q1004 q416 q2624 q2019 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2692 q2693 q132
                                    have q2695 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q437 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                    have q2696 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q457 (⟨10240101376, 0, 0⟩) (⟨0, 10240101376, 0⟩) rfl
                                    have q2697 := @RankCircuits.Cash.Proof.both ℝ _ q453 q590 q1847 q2191 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2695 q2696 q132
                                    have q2698 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q646 (⟨640000, 0, 0⟩) (⟨0, 640000, 0⟩) rfl
                                    have q2699 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q662 (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
                                    have q2700 := @RankCircuits.Cash.Proof.both ℝ _ q653 q669 q1883 q2519 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2698 q2699 q132
                                    have q2701 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q461 (⟨332803294720, 0, 0⟩) (⟨0, 332803294720, 0⟩) rfl
                                    have q2702 := @RankCircuits.Cash.Proof.both ℝ _ q1008 q1643 q2616 q2617 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2700 q2701 q132
                                    have q2703 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q716 (⟨10000099, 0, 0⟩) (⟨0, 10000099, 0⟩) rfl
                                    have q2704 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q731 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
                                    have q2705 := @RankCircuits.Cash.Proof.both ℝ _ q723 q738 q1846 q1818 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2703 q2704 q132
                                    have q2706 := @RankCircuits.Cash.Proof.both ℝ _ q1645 q742 q2619 q1848 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2702 q2705 q132
                                    have q2707 := @RankCircuits.Cash.Proof.both ℝ _ q1647 q1648 q2621 q2622 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2697 q2706 q132
                                    have q2708 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2694 q2707 q132
                                    have q2709 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1075 (⟨163841622016, 0, 0⟩) (⟨0, 163841622016, 0⟩) rfl
                                    have q2710 := @RankCircuits.Cash.Proof.both ℝ _ q1082 q1102 q1902 q1096 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2709 q1090 q132
                                    have q2711 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1111 (⟨327683244032, 0, 0⟩) (⟨0, 327683244032, 0⟩) rfl
                                    have q2712 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2711 q1418 q132
                                    have q2713 := @RankCircuits.Cash.Proof.both ℝ _ q1662 q1603 q1921 q2636 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2710 q2712 q132
                                    have q2714 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1345 (⟨40960405504, 0, 0⟩) (⟨0, 40960405504, 0⟩) rfl
                                    have q2715 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1523 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                    have q2716 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1148 (⟨0, 95, 0⟩) (⟨95, 0, 0⟩) rfl
                                    have q2717 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1556 (⟨320000, 0, 0⟩) (⟨0, 320000, 0⟩) rfl
                                    have q2718 := @RankCircuits.Cash.Proof.both ℝ _ q1618 q1563 q2630 q2379 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2716 q2717 q132
                                    have q2719 := @RankCircuits.Cash.Proof.both ℝ _ q1529 q1620 q1528 q2632 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2715 q2718 q132
                                    have q2720 := @RankCircuits.Cash.Proof.both ℝ _ q1352 (RankCircuits.Cash.Proof.node q1529 q1620) q2228 q2634 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2714 q2719 q132
                                    have q2721 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q1662 q1603) (RankCircuits.Cash.Proof.node q1352 (RankCircuits.Cash.Proof.node q1529 q1620))
                                      (RankCircuits.Cash.Proof.node q1921 q2636) (RankCircuits.Cash.Proof.node q2228 q2634) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2713 q2720 q132
                                    have q2722 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2708 q2721 q132
                                    have q2723 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q204 (⟨0, 10000, 0⟩) (⟨10000, 0, 0⟩) rfl
                                    have q2724 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q221 (⟨0, 9216, 0⟩) (⟨9216, 0, 0⟩) rfl
                                    have q2725 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q366 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
                                    have q2726 := @RankCircuits.Cash.Proof.both ℝ _ q1333 q377 q2654 q2000 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2724 q2725 q132
                                    have q2727 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q815 (⟨0, 1280000, 0⟩) (⟨1280000, 0, 0⟩) rfl
                                    have q2728 := @RankCircuits.Cash.Proof.both ℝ _ q1679 q832 q2656 q2020 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2726 q2727 q132
                                    have q2729 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q463 (⟨0, 10240101376, 0⟩) (⟨10240101376, 0, 0⟩) rfl
                                    have q2730 := @RankCircuits.Cash.Proof.both ℝ _ q593 q1103 q2048 q1097 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2729 q1094 q132
                                    have q2731 := @RankCircuits.Cash.Proof.both ℝ _ q1681 q1682 q2658 q2663 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2728 q2730 q132
                                    have q2732 := @RankCircuits.Cash.Proof.both ℝ _ q361 q1684 q1936 (RankCircuits.Cash.Proof.node q2658 q2663) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2723 q2731 q132
                                    have q2733 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q395 (⟨0, 8960099, 0⟩) (⟨8960099, 0, 0⟩) rfl
                                    have q2734 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2733 q1831 q132
                                    have q2735 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1553 (⟨0, 640000, 0⟩) (⟨640000, 0, 0⟩) rfl
                                    have q2736 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1342 (⟨0, 81920811008, 0⟩) (⟨81920811008, 0, 0⟩) rfl
                                    have q2737 := @RankCircuits.Cash.Proof.both ℝ _ q1564 q1353 q1881 q1903 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2735 q2736 q132
                                    have q2738 := @RankCircuits.Cash.Proof.both ℝ _ q1689 q1594 (RankCircuits.Cash.Proof.node q2646 q1832) q1912 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2734 q2737 q132
                                    have q2739 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2738 q2732 q132
                                    have q2740 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1510 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                    have q2741 := @RankCircuits.Cash.Proof.right0 ℝ _ q2249 q9 q1520 RankCircuits.Cash.Proof.z q9 q2740 (@RankCircuits.Cash.Proof.azl ℝ q4 q9)
                                    have q2742 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1072 (⟨0, 327683244032, 0⟩) (⟨327683244032, 0, 0⟩) rfl
                                    have q2743 := @RankCircuits.Cash.Proof.right0 ℝ _ q2431 q13 q1083 RankCircuits.Cash.Proof.z q13 q2742 (@RankCircuits.Cash.Proof.azl ℝ q4 q13)
                                    have q2744 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q781 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                    have q2745 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1049 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
                                    have q2746 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q880 (⟨0, 320003168, 0⟩) (⟨320003168, 0, 0⟩) rfl
                                    have q2747 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q799 (⟨0, 2560025344, 0⟩) (⟨2560025344, 0, 0⟩) rfl
                                    have q2748 := @RankCircuits.Cash.Proof.both ℝ _ q943 q810 q2537 q2556 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2746 q2747 q132
                                    have q2749 := @RankCircuits.Cash.Proof.both ℝ _ q1067 q958 q2520 (RankCircuits.Cash.Proof.node q2537 q2556) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2745 q2748 q132
                                    have q2750 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2744 q2749 q132
                                    have q2751 := @RankCircuits.Cash.Proof.both ℝ _ q1083 q1695 (RankCircuits.Cash.Proof.node q2431 q13) q2608 q13 RankCircuits.Cash.Proof.z q13 q2743 q2750 (@RankCircuits.Cash.Proof.azr ℝ q4 q13)
                                    have q2752 := @RankCircuits.Cash.Proof.both ℝ _ q1520 (RankCircuits.Cash.Proof.node q1083 q1695) (RankCircuits.Cash.Proof.node q2249 q9) (RankCircuits.Cash.Proof.node
                                      (RankCircuits.Cash.Proof.node q2431 q13) q2608) q9 q13 (RankCircuits.Cash.Proof.node q9 q13) q2741 q2751 (@RankCircuits.Cash.Proof.aj ℝ q4 q9 q13)
                                    have q2753 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2739 q2752 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                    have q2754 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2722 q2753 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                    have q2757 := fun (q1 : ¬v d ≤ q2 * half d) => have q1415 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q1414 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q1425 := (fun
                                      (q1355 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q1362 q1365) 5) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q1366 q1367 q1417 q1420 _ _ 1 6 (@RankCircuits.Cash.L.topD ℝ q4 q1363)
                                      (RankCircuits.Cash.L.refute _ _ q1407) (RankCircuits.Cash.L.packD _ _ q1415) (RankCircuits.Cash.L.negD _ _ _ q1423 q1355) (@Eq.refl Bool true) :); have q1426 := (RankCircuits.Cash.L.negD _ _ _ q1423
                                      (RankCircuits.Cash.L.refute _ _ q1425) :); have q1428 := (@RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1427 q1419) RankCircuits.Cash.Proof.Kind.gt q1426 :);
                                      have q1455 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q1428 q1454 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q1427 q1419 _ _ _
                                      (@RankCircuits.Cash.Proof.aj ℝ _ q1419 _) (@RankCircuits.Cash.Proof.aj ℝ _ q1427 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                      have q1477 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q1455 (RankCircuits.Cash.Proof.heqMul _ _ _ q1471 q1476) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                                      (@RankCircuits.Cash.Proof.both ℝ _ q1427 _ q1474 q1475 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1427 q1474) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1475) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q1487 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1349 q1354) q1477 q1486 :);
                                      have q1600 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1487 q1576 q1599 :);
                                      have q1638 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q1339 q1600 q1637 :);
                                      have q1701 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1046 q1638 q1700 :);
                                      have q2755 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q1701 q2687 q2754 :);
                                      have q2756 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q298 q2755 (@RankCircuits.Cash.Proof.both ℝ _ _ q295 q9 q13 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q8 _ _
                                      (@Eq.refl Bool true)) q2457 q132) :); (RankCircuits.Cash.Proof.hfalse q2756 :)
                                    exact Classical.byContradiction q2757)
