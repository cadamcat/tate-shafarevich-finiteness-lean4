-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Gate.Cash.Batch

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits Spectrum Gems _root_.OAI.NumberTheory.EllipticRank.Inv

namespace Script
variable {t : Script} {r s : Shard}

/-- Mask supplies. -/
structure Mist (t : Script) (r : Shard) where
  all : Pile t.toTheater r (t.Pair r)
  rate : all.e = (t.Pair r).vol
  cost : all.ht = 0
  set (u) : (t.item u).Entry r
  home (u) : (t.item u).Initial
  best (u) : (set u).Top

namespace Mist
variable (m : Mist t r)

abbrev supply : Option t.U → Pile t.toTheater r (t.Pair r)
  | none => m.all
  | some u => (m.set u).x

lemma origin (u) : (m.supply u).Origin := by
  cases u with
  | none => exact .full _ m.rate
  | some u => exact .tag (m.set u) (m.home u) (m.best u)

/-- Bill for a request. Uses the coupon's exact noise wiring. -/
abbrev bill (j : t.J) : Bill t.toTheater r t.roll where
  src := t.source r j
  dst i := t.adjust r ((t.demand j).dst i)
  I := (t.demand j).noise.I
  fog _ := t.Pair r
  pile i := m.supply ((t.demand j).noise.slot i)
  test := (t.request r j 0).test

lemma scope (j) : (m.bill j).Scope t.I.M where
  src := (t.demand j).src_le
  dst := (t.demand j).dst_le
  len := Nat.cast_le.mpr (t.demand j).noise_le
  fog _ := (t.vol_pair r).trans (by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := t.I
                                     let q3 : ℝ := Nat.cast q2.G
                                     let q4 : ℝ := Nat.cast q2.M
                                     let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                     let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 3 Cash.Proof.eps)
                                     let q8 := Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps
                                     let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                     let q10 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                     let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                     let q12 := Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps
                                     let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                     let q14 := Cash.Proof.node q9 q13
                                     let q17 := Cash.Proof.pre q3 64 Cash.Proof.eps
                                     let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                                     let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 32 Cash.Proof.eps)
                                     let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 16 Cash.Proof.eps)
                                     let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 8 Cash.Proof.eps)
                                     let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 4 Cash.Proof.eps)
                                     let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 2 Cash.Proof.eps)
                                     have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                       (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ _ _)
                                     have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q31 (@Cash.Proof.azr ℝ q6 q11)
                                     have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 (@Cash.Rules.natNonneg ℝ _ _)
                                     have q34 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q3)
                                     have q35 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                     have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                                     have q37 := Cash.Proof.preB q3 _ _ _ 2 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                     have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                                     have q39 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q34 q36) (@Cash.Proof.normAtom ℝ q6 q3) q38
                                     have q40 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q41 := @Cash.Proof.normNeg ℝ _ q4 q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (@Cash.Proof.normAtom ℝ q6 q4) q40
                                     have q42 := @Cash.Proof.aj ℝ q6 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                                     have q58 := Cash.Proof.preB q3 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                     have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
                                     have q60 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q34 q36) q59
                                     have q61 := Cash.Proof.preB q3 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                     have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                                     have q63 := Cash.Proof.preB q3 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                     have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
                                     have q65 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q60 q62) q64
                                     have q66 := Cash.Proof.preB q3 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                     have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
                                     have q68 := Cash.Proof.preB q3 _ _ _ 32 32 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                     have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
                                     have q70 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q65 q67) q69
                                     have q71 := @Cash.Proof.cLeaf ℝ q6 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q72 := @Cash.Proof.normNeg ℝ _ (q3 ^ 64 :) q18 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) q70 q71
                                     have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q72 (@Cash.Proof.ajs ℝ _ q11 _)
                                     have q74 := And.left (And.right (And.right (Dial.pay t.toDial)))
                                     have q75 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q73 q74
                                     have q76 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ q11 q18 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q17 _ _ rfl) q40 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.packD _ _ q75)
                                     have q82 := @Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
                                     have q83 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                     have q84 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q85 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                     have q86 := Cash.L.log2Upper _ _ q83 (Cash.Proof.left1 _ _ _ _ _ q84 q85)
                                     have q87 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                     have q88 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                     have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q88 rfl
                                     have q90 := Cash.Proof.mulL _ _ _ _ _ _ q87 q89 (@Cash.Proof.aj ℝ _ _ _)
                                     have q91 := Cash.L.posScaleD _ _ _ 1 q82 q90 (Cash.L.packD _ _ q86)
                                     have q92 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q91
                                     have q93 := @Cash.Proof.hpos ℝ q6 (⟨26077786394770181648379, 0, 13950781249⟩) rfl
                                     have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨26077786394770181648379, 0, 13950781249⟩) (⟨26077786394770181648379, 0, 13950781249⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                     have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨26077786394770181648379, 0, 13950781249⟩) (⟨0, 48156534523794048, 17856⟩) q88 rfl
                                     have q96 := Cash.Proof.mulL _ _ _ _ _ _ q94 q95 (@Cash.Proof.aj ℝ _ _ _)
                                     let q97 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                     let q98 := Cash.Proof.leaf ⟨1, 0, 0⟩ q97
                                     let q99 := Cash.Proof.pre (Cash.L.Lg q98) 1 Cash.Proof.eps
                                     have q100 := @Cash.Proof.aLeaf ℝ q6 q99 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q101 := @Cash.Proof.cLeaf ℝ q6 q99 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q102 := Cash.Proof.pre (Cash.L.Lg q28) 1 Cash.Proof.eps
                                     let q103 := Cash.Proof.leaf ⟨1, 0, 0⟩ q102
                                     have q104 := Cash.Proof.left1 _ _ _ _ _ q101 (@Cash.Proof.azr ℝ q6 q103)
                                     have q105 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q98) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q28) q36 q100 q104
                                     have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨31, 0, 0⟩) (⟨31, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q102) (@Eq.refl Bool true)
                                     have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨31, 0, 0⟩) (⟨0, 62, 0⟩) (@Cash.Proof.epsR ℝ q6 q99) rfl
                                     have q108 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨31, 0, 0⟩ q102) (Cash.Proof.leaf ⟨0, 62, 0⟩ q99)
                                     have q109 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q105)) (Cash.Proof.mulL _ _ _ _ _ _ q106 q107 q108)
                                     let q110 := Cash.Proof.pre (Cash.L.Lg q20) 1 Cash.Proof.eps
                                     have q111 := @Cash.Proof.aLeaf ℝ q6 q110 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q112 := @Cash.Proof.cLeaf ℝ q6 q110 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q113 := Cash.Proof.pre (Cash.L.Lg q18) 1 Cash.Proof.eps
                                     let q114 := Cash.Proof.leaf ⟨1, 0, 0⟩ q113
                                     have q115 := Cash.Proof.left1 _ _ _ _ _ q112 (@Cash.Proof.azr ℝ q6 q114)
                                     have q116 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q20) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q18) q69 q111 q115
                                     have q117 := Cash.Proof.hadd _ _ _ _ _ q109 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q116)) (@Cash.Proof.both ℝ _ _ _ q114 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q114) (@Cash.Proof.ajs ℝ _ _ _)
                                       (@Cash.Proof.aj ℝ _ _ _))
                                     let q118 := q2.L
                                     let q119 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q118 8 Cash.Proof.eps)
                                     let q120 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q118 16 Cash.Proof.eps)
                                     have q121 := Cash.Proof.preB q118 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                     have q122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q121 rfl
                                     let q123 := Cash.Proof.pre (Cash.L.Lg q119) 1 Cash.Proof.eps
                                     have q124 := @Cash.Proof.aLeaf ℝ q6 q123 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q125 := @Cash.Proof.cLeaf ℝ q6 q123 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q126 := Cash.Proof.pre (Cash.L.Lg q120) 1 Cash.Proof.eps
                                     let q127 := Cash.Proof.leaf ⟨1, 0, 0⟩ q126
                                     have q128 := Cash.Proof.left1 _ _ _ _ _ q125 (@Cash.Proof.azr ℝ q6 q127)
                                     have q129 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q119) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q120) q122 q124 q128
                                     have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨122, 0, 0⟩) (⟨122, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q126) (@Eq.refl Bool true)
                                     have q131 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨122, 0, 0⟩) (⟨0, 244, 0⟩) (@Cash.Proof.epsR ℝ q6 q123) (@Eq.refl Bool true)
                                     have q132 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨122, 0, 0⟩ q126) (Cash.Proof.leaf ⟨0, 244, 0⟩ q123)
                                     have q133 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q129)) (Cash.Proof.mulL _ _ _ _ _ _ q130 q131 q132)
                                     let q134 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q118 4 Cash.Proof.eps)
                                     have q135 := Cash.Proof.preB q118 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                     have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q135 rfl
                                     let q137 := Cash.Proof.pre (Cash.L.Lg q134) 1 Cash.Proof.eps
                                     have q138 := @Cash.Proof.aLeaf ℝ q6 q137 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q139 := @Cash.Proof.cLeaf ℝ q6 q137 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q140 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q123)
                                     have q141 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q134) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q119) q136 q138 (Cash.Proof.left1 _ _ _ _ _ q139 q140)
                                     have q142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨244, 0, 0⟩) (⟨244, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q123) rfl
                                     have q143 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨244, 0, 0⟩) (⟨0, 488, 0⟩) (@Cash.Proof.epsR ℝ q6 q137) (@Eq.refl Bool true)
                                     have q144 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨244, 0, 0⟩ q123) (Cash.Proof.leaf ⟨0, 488, 0⟩ q137)
                                     have q145 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q141)) (Cash.Proof.mulL _ _ _ _ _ _ q142 q143 q144)
                                     have q146 := Cash.Proof.hadd _ _ _ _ _ q133 q145 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q123 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
                                       (@Cash.Proof.aj ℝ _ _ _))
                                     have q147 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q117 q146 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                     have q148 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ q92 q93 q96) q147 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                                       (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                     let q149 := Cash.Proof.pre (Cash.L.Lg q24) 1 Cash.Proof.eps
                                     have q150 := @Cash.Proof.aLeaf ℝ q6 q149 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q151 := @Cash.Proof.cLeaf ℝ q6 q149 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q152 := Cash.Proof.pre (Cash.L.Lg q22) 1 Cash.Proof.eps
                                     let q153 := Cash.Proof.leaf ⟨1, 0, 0⟩ q152
                                     have q154 := Cash.Proof.left1 _ _ _ _ _ q151 (@Cash.Proof.azr ℝ q6 q153)
                                     have q155 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q24) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q22) q64 q150 q154
                                     have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q152) (@Eq.refl Bool true)
                                     have q157 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q6 q149) (@Eq.refl Bool true)
                                     let q158 := Cash.Proof.leaf ⟨0, 8, 0⟩ q149
                                     have q159 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨4, 0, 0⟩ q152) q158
                                     have q160 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q155)) (Cash.Proof.mulL _ _ _ _ _ _ q156 q157 q159)
                                     have q161 := @Cash.Proof.aLeaf ℝ q6 q126 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q162 := Cash.Proof.pre q118 32 Cash.Proof.eps
                                     let q163 := Cash.Proof.leaf ⟨1, 0, 0⟩ q162
                                     have q164 := Cash.Proof.preB q118 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                     have q165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q164 rfl
                                     have q166 := @Cash.Proof.cLeaf ℝ q6 q126 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q167 := Cash.Proof.pre (Cash.L.Lg q163) 1 Cash.Proof.eps
                                     let q168 := Cash.Proof.leaf ⟨1, 0, 0⟩ q167
                                     have q169 := Cash.Proof.left0 _ _ _ _ _ q166 (@Cash.Proof.azl ℝ q6 q168)
                                     have q170 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q120) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q163) q165 q161 q169
                                     have q171 := @Cash.Proof.cLeaf ℝ q6 q167 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q172 := Cash.Proof.both _ _ _ _ _ _ _ q166 q171 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q173 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q126) rfl
                                     have q174 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q167) rfl
                                     let q175 := Cash.Proof.leaf ⟨0, 1, 1⟩ q167
                                     have q176 := Cash.Proof.mulL _ _ _ _ _ _ q173 q174 (@Cash.Proof.aj ℝ q6 q127 q175)
                                     have q177 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q176 (Cash.L.negD _ _ 4 q172 (Cash.L.packD _ _ q170))
                                     have q178 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q127 q175) Cash.Proof.Kind.eq q177
                                     have q179 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 122, 0⟩) (⟨0, 122, 0⟩) (@Cash.Proof.epsR ℝ q6 q126) rfl
                                     have q180 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 122, 0⟩) (⟨61, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q167) rfl
                                     let q181 := Cash.Proof.leaf ⟨0, 122, 0⟩ q126
                                     have q182 := @Cash.Proof.aj ℝ q6 q181 (Cash.Proof.leaf ⟨61, 0, 0⟩ q167)
                                     have q183 := Cash.Proof.heqMul _ _ _ q178 (Cash.Proof.mulL _ _ _ _ _ _ q179 q180 q182)
                                     have q184 := Cash.Proof.hadd _ _ _ _ _ q160 q183 (@Cash.Proof.left0 ℝ _ _ q158 _ _ _ (@Cash.Proof.right1 ℝ _ q181 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q181 _))
                                       (@Cash.Proof.aj ℝ _ _ q158))
                                     have q185 := @Cash.Proof.aLeaf ℝ q6 q152 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q186 := @Cash.Proof.cLeaf ℝ q6 q152 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q187 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q110)
                                     have q188 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q22) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q20) q67 q185 (Cash.Proof.left0 _ _ _ _ _ q186 q187)
                                     have q189 := @Cash.Proof.cLeaf ℝ q6 q110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q190 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q152) (Cash.Proof.leaf ⟨1, 0, 0⟩ q110) (Cash.Proof.leaf ⟨2, 0, 0⟩ q152) (Cash.Proof.leaf
                                       ⟨0, 1, 0⟩ q110) Cash.Proof.z Cash.Proof.z Cash.Proof.z q186 q189 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q191 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q152) rfl
                                     have q192 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q110) (@Eq.refl Bool true)
                                     let q193 := Cash.Proof.leaf ⟨0, 1, 1⟩ q110
                                     have q194 := Cash.Proof.mulL _ _ _ _ _ _ q191 q192 (@Cash.Proof.aj ℝ q6 q153 q193)
                                     have q195 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q194 (Cash.L.negD _ _ 4 q190 (Cash.L.packD _ _ q188))
                                     have q196 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q153 q193) Cash.Proof.Kind.eq q195
                                     have q197 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q6 q152) rfl
                                     have q198 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q110) rfl
                                     let q199 := Cash.Proof.leaf ⟨0, 4, 0⟩ q152
                                     let q200 := Cash.Proof.leaf ⟨2, 0, 0⟩ q110
                                     have q201 := Cash.Proof.mulL _ _ _ _ _ _ q197 q198 (@Cash.Proof.aj ℝ q6 q199 q200)
                                     let q203 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                     let q204 := Cash.Proof.leaf ⟨1, 0, 0⟩ q99
                                     let q205 := Cash.Proof.node q103 (Cash.Proof.node q203 q204)
                                     have q206 := @Cash.Proof.cLeaf ℝ q6 q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q207 := @Cash.Proof.cLeaf ℝ q6 q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q208 := @Cash.Proof.left1 ℝ _ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q99) q204 Cash.Proof.z q9 q207 (@Cash.Proof.azr ℝ q6 q9)
                                     have q209 := Cash.Proof.both _ _ _ _ _ _ _ q206 q208 (@Cash.Proof.azl ℝ q6 q9)
                                     have q210 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q28) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q98) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q7) q38
                                       (@Cash.Proof.aj ℝ q6 q103 q204) q209
                                     have q212 := @Cash.Proof.cLeaf ℝ q6 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q213 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q214 := @Cash.Proof.cLeaf ℝ q6 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q215 := Cash.Proof.both _ _ _ _ _ _ _ q213 q214 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q216 := Cash.Proof.both _ _ _ _ _ _ _ q212 q215 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     let q220 := Cash.Proof.node q200 q203
                                     have q221 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q200 q203) (@Cash.Proof.aj ℝ q6 q220 q204)
                                     let q222 := Cash.Proof.node q220 q204
                                     have q223 := Cash.Proof.left1 _ _ _ _ _ q221 (@Cash.Proof.aj ℝ q6 q199 q222)
                                     have q224 := @Cash.Proof.aj ℝ q6 q103 (Cash.Proof.node q199 q222)
                                     let q226 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q118 2 Cash.Proof.eps)
                                     have q227 := Cash.Proof.preB q118 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                     have q228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q227 rfl
                                     let q229 := Cash.Proof.pre (Cash.L.Lg q226) 1 Cash.Proof.eps
                                     have q230 := @Cash.Proof.aLeaf ℝ q6 q229 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q231 := @Cash.Proof.cLeaf ℝ q6 q229 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q232 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q137)
                                     have q233 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q226) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q134) q228 q230 (Cash.Proof.left1 _ _ _ _ _ q231 q232)
                                     have q234 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨488, 0, 0⟩) (⟨488, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q137) rfl
                                     have q235 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨488, 0, 0⟩) (⟨0, 976, 0⟩) (@Cash.Proof.epsR ℝ q6 q229) (@Eq.refl Bool true)
                                     let q236 := Cash.Proof.leaf ⟨488, 0, 0⟩ q137
                                     let q237 := Cash.Proof.leaf ⟨0, 976, 0⟩ q229
                                     have q238 := Cash.Proof.mulL _ _ _ _ _ _ q234 q235 (@Cash.Proof.aj ℝ q6 q236 q237)
                                     have q239 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q233)) q238
                                     let q247 := Cash.Proof.pre q118 1 Cash.Proof.eps
                                     let q248 := Cash.Proof.leaf ⟨1, 0, 0⟩ q247
                                     have q249 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                     have q250 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                     have q251 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                     have q252 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                     have q253 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                     have q254 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q255 := Cash.L.assemble _ _ _ _ _ _ q83 q83 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q253 q254
                                     have q256 := Cash.L.assemble _ _ _ _ _ _ q255 q83 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q251 q252
                                     have q257 := Cash.L.assemble _ _ _ _ _ _ q256 q256 (@Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl) q249 q250
                                     have q258 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                     have q259 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                     have q260 := Cash.L.assemble _ _ _ _ _ _ q257 q258 (@Cash.Proof.hpos ℝ q6 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨15625, 0, 0⟩) rfl) q259 (@Cash.Proof.ajs ℝ _ _ _)
                                     have q261 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                     have q262 := Cash.Proof.left0 _ _ _ _ _ q261 (@Cash.Proof.azl ℝ q6 q248)
                                     have q263 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                     have q264 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
                                     have q265 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨1000000, 0, 0⟩) rfl) q263 q264
                                     have q266 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                     have q267 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 1000000) q266
                                     have q268 := @Cash.Proof.ajs ℝ q6 q248 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
                                     have q269 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q118) q267 q268
                                     have q270 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q269 (And.left (Dial.pay t.toDial))
                                     have q271 := @Cash.Proof.cLeaf ℝ q6 q247 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q272 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q248 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                       ⟨0, 1, 0⟩ q247) Cash.Proof.z Cash.Proof.z Cash.Proof.z q261 q271 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q273 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                     have q274 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ q6 q247) (@Eq.refl Bool true)
                                     have q275 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q247)
                                     have q276 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q273 q274 q275) (Cash.L.negD _ _ 5 q272 (Cash.L.packD _ _ q270))
                                     have q277 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q278 := @Cash.Proof.cLeaf ℝ q6 q247 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                     have q279 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q247) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                       ⟨1, 0, 999999⟩ q247) Cash.Proof.z Cash.Proof.z Cash.Proof.z q277 q278 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q280 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                     have q281 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q247) rfl
                                     have q282 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q248
                                     have q283 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ q247) (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                       ⟨0, 1000000, 0⟩ Cash.Proof.eps) q248 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q248) q280 q281 q282
                                     have q284 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q6 (⟨1000000, 0, 0⟩) rfl) q283 (Cash.L.negD _ _ _ q279 q276)
                                     have q285 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q286 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                     let q287 := Cash.Proof.pre (Cash.L.Lg q248) 1 Cash.Proof.eps
                                     have q288 := @Cash.Proof.cLeaf ℝ q6 q287 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q289 := Cash.Proof.both _ _ _ _ _ _ _ q286 q288 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q290 := Cash.Proof.both _ _ _ _ _ _ _ q285 q289 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     let q291 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨6, 0, 0⟩
                                       (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q287))
                                     have q292 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q293 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                     let q294 := Cash.Proof.leaf ⟨1, 0, 0⟩ q287
                                     have q295 := Cash.Proof.left0 _ _ _ _ _ q293 (@Cash.Proof.azl ℝ q6 q294)
                                     have q296 := Cash.Proof.both _ _ _ _ _ _ _ q292 q295 (@Cash.Proof.azl ℝ q6 q294)
                                     have q298 := fun (q246 : Cash.L.D q248 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q248) q260 q262 q296 _ _ _ 7 q246 q265 q284 (Cash.L.negD _ _ _ q290
                                       (@Cash.L.topD ℝ q6 q291)) (@Eq.refl Bool true)
                                     have q299 := Cash.Proof.preB q118 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                     have q300 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q299 rfl
                                     have q302 := fun (q245 : Cash.L.D q226 6) => Cash.L.Product.conflict _ _ _ q300 _ _ _ (Cash.L.refute _ _ q298) (Cash.L.refute _ _ q298) q245 (@Eq.refl Bool true)
                                     have q304 := fun (q244 : Cash.L.D q134 6) => Cash.L.Product.conflict _ _ _ q228 _ _ _ (Cash.L.refute _ _ q302) (Cash.L.refute _ _ q302) q244 rfl
                                     have q306 := fun (q243 : Cash.L.D q119 6) => Cash.L.Product.conflict _ _ _ q136 _ _ _ (Cash.L.refute _ _ q304) (Cash.L.refute _ _ q304) q243 rfl
                                     have q308 := fun (q242 : Cash.L.D q120 6) => Cash.L.Product.conflict _ _ _ q122 _ _ _ (Cash.L.refute _ _ q306) (Cash.L.refute _ _ q306) q242 rfl
                                     have q310 := fun (q241 : Cash.L.D q163 6) => Cash.L.Product.conflict _ _ _ q165 _ _ _ (Cash.L.refute _ _ q308) (Cash.L.refute _ _ q308) q241 rfl
                                     have q311 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q118)
                                     have q312 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q311 q300) q228
                                     have q313 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q312 q136) q122
                                     have q314 := @Cash.Proof.cLeaf ℝ q6 q162 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q315 := @Cash.Proof.normNeg ℝ _ (q118 ^ 32 :) q163 (Cash.Proof.leaf ⟨0, 1, 0⟩ q162) (Cash.Proof.powDouble _ _ _ _ q313 q165) q314
                                     have q316 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q315 (@Cash.Proof.ajs ℝ _ q98 _)
                                     have q317 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q316 (And.left (And.right (Dial.pay t.toDial)))
                                     have q318 := @Cash.Proof.cLeaf ℝ q6 q162 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q319 := @Cash.Proof.cLeaf ℝ q6 q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q320 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q162) q98 q163 (Cash.Proof.leaf ⟨0, 1, 0⟩ q97) Cash.Proof.z Cash.Proof.z Cash.Proof.z q318 q319 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q321 := @Cash.Proof.cLeaf ℝ q6 q97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q322 := @Cash.Proof.left1 ℝ _ q163 (Cash.Proof.leaf ⟨0, 1, 0⟩ q97) q98 Cash.Proof.z q163 q321 (@Cash.Proof.azr ℝ q6 q163)
                                     have q323 := @Cash.Proof.left1 ℝ _ q168 (Cash.Proof.leaf ⟨0, 1, 0⟩ q99) q204 Cash.Proof.z q168 q207 (@Cash.Proof.azr ℝ q6 q168)
                                     have q325 := fun (q240 : Cash.L.D (Cash.Proof.node q168 (Cash.Proof.leaf ⟨0, 1, 0⟩ q99)) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q163)
                                       (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q98) q322 q323 _ _ 6 _ (Cash.L.refute _ _ q310) (@Cash.L.topD ℝ q6 q98) (Cash.L.negD _ _ 5 q320 (Cash.L.packD _ _ q317)) q240 (@Eq.refl Bool true)
                                     have q326 := Cash.L.negD _ _ _ (@Cash.Proof.both ℝ _ q168 _ _ q204 _ _ _ q171 q207 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.refute _ _ q325)
                                     have q327 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q167) q204) Cash.Proof.Kind.ge q326
                                     have q328 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨61, 0, 0⟩) (⟨0, 61, 0⟩) (@Cash.Proof.epsR ℝ q6 q167) rfl
                                     have q329 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨61, 0, 0⟩) (⟨61, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q99) rfl
                                     have q330 := Cash.Proof.mulL _ _ _ _ _ _ q328 q329 (@Cash.Proof.aj ℝ _ _ _)
                                     have q331 := Cash.Proof.hmul _ _ _ _ _ q327 (@Cash.Proof.hpos ℝ q6 (⟨61, 0, 0⟩) rfl) q330
                                     have q332 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q239 q331 (@Cash.Proof.left0 ℝ _ q236 q237 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q236 _ _ (@Cash.Proof.aj ℝ _ q236 _) (@Cash.Proof.aj ℝ _ _ _))
                                       (@Cash.Proof.aj ℝ _ _ q237))
                                     have q333 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                     have q334 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q333 rfl
                                     have q335 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                     have q336 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q335 (@Eq.refl Bool true)
                                     have q337 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                     have q338 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨17857, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                     have q339 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q83 q258 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨15625, 0, 0⟩) rfl) q334 q336 (Cash.Proof.left1 _ _ _ _ _ q337 q338)
                                       (@Eq.refl Bool true)
                                     have q340 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q88 rfl
                                     have q341 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                     have q342 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q341 (@Eq.refl Bool true)
                                     have q343 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 248776, 17856⟩
                                       (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                     have q344 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 17856⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q342 q340 q343) (Cash.L.packD _ _ q339)
                                     have q345 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                       ⟨0, 248776, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q344
                                     have q346 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨1952, 0, 0⟩) (⟨0, 485610752, 17856⟩) q88 rfl
                                     have q347 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1952, 0, 0⟩) (⟨1952, 0, 0⟩) q341 rfl
                                     have q348 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1952, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 485610752, 17856⟩
                                       (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                     have q349 := Cash.Proof.hmul _ _ _ _ _ q345 (@Cash.Proof.hpos ℝ q6 (⟨1952, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q347 q346 q348)
                                     have q350 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q332 q349 (@Cash.Proof.both ℝ _ _ q237 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ q237 _) (@Cash.Proof.aj ℝ _ _ _))
                                     have q351 := @Cash.Proof.aLeaf ℝ q6 q99 (⟨1, 0, 0⟩) (⟨61, 0, 0⟩) (⟨62, 0, 0⟩) rfl
                                     let q352 := Cash.Proof.leaf ⟨62, 0, 0⟩ q99
                                     have q353 := Cash.Proof.right1 _ _ _ _ _ q351 (@Cash.Proof.aj ℝ q6 q236 q352)
                                     let q354 := Cash.Proof.node q236 q352
                                     have q355 := @Cash.Proof.aj ℝ q6 q354 (Cash.Proof.leaf ⟨1952, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                     let q356 := Cash.Proof.node q354 (Cash.Proof.leaf ⟨1952, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                     have q357 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q353 q355) (@Cash.Proof.aj ℝ q6 q220 q356)
                                     let q358 := Cash.Proof.leaf ⟨0, 61, 0⟩ q167
                                     let q359 := Cash.Proof.node q199 q358
                                     let q360 := Cash.Proof.node q220 q356
                                     have q361 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q199 q358) q357 (@Cash.Proof.aj ℝ q6 q359 q360)
                                     have q362 := Cash.Proof.left1 _ _ _ _ _ q361 (@Cash.Proof.aj ℝ _ q103 _)
                                     have q363 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q103 (Cash.Proof.node q359 q360)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 485610752, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q237)
                                     have q365 := @Cash.Proof.cLeaf ℝ q6 q152 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                     have q366 := @Cash.Proof.cLeaf ℝ q6 q167 (⟨61, 0, 0⟩) (⟨0, 61, 0⟩) rfl
                                     have q367 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨4, 0, 0⟩ q152) (Cash.Proof.leaf ⟨61, 0, 0⟩ q167) q199 q358 Cash.Proof.z Cash.Proof.z Cash.Proof.z q365 q366 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q368 := Cash.Proof.right0 _ _ _ _ _ q367 (@Cash.Proof.azl ℝ q6 q360)
                                     let q369 := Cash.Proof.node q103 q181
                                     have q370 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q181 q103) q368 (@Cash.Proof.aj ℝ q6 q369 q360)
                                     have q371 := @Cash.Proof.ajs ℝ q6 q158 (Cash.Proof.leaf ⟨0, 485610752, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                     let q372 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 485610752, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q158
                                     have q373 := Cash.Proof.right0 _ _ _ _ _ q371 (@Cash.Proof.aj ℝ q6 q372 q237)
                                     have q374 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q369 q360) (Cash.Proof.node q372 q237)
                                     have q376 := @Cash.Proof.cLeaf ℝ q6 q126 (⟨122, 0, 0⟩) (⟨0, 122, 0⟩) rfl
                                     have q377 := @Cash.Proof.aLeaf ℝ q6 q102 (⟨31, 0, 0⟩) (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) rfl
                                     let q378 := Cash.Proof.leaf ⟨32, 0, 0⟩ q102
                                     have q379 := Cash.Proof.left0 _ _ _ _ _ q377 (@Cash.Proof.aj ℝ q6 q378 q114)
                                     let q380 := Cash.Proof.node q378 q114
                                     have q381 := Cash.Proof.both _ _ _ _ _ _ _ q379 q376 (@Cash.Proof.azr ℝ q6 q380)
                                     have q382 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨26077786394770181648379, 0, 13950781249⟩ Cash.Proof.eps) q380
                                     have q383 := @Cash.Proof.right0 ℝ _ q200 q203 (Cash.Proof.leaf ⟨0, 2, 0⟩ q110) Cash.Proof.z q203 q112 (@Cash.Proof.azl ℝ q6 q203)
                                     have q384 := @Cash.Proof.cLeaf ℝ q6 q137 (⟨0, 488, 0⟩) (⟨488, 0, 0⟩) rfl
                                     have q385 := @Cash.Proof.cLeaf ℝ q6 q99 (⟨0, 62, 0⟩) (⟨62, 0, 0⟩) rfl
                                     have q386 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 488, 0⟩ q137) (Cash.Proof.leaf ⟨0, 62, 0⟩ q99) q236 q352 Cash.Proof.z Cash.Proof.z Cash.Proof.z q384 q385 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q387 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1952, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                     have q388 := @Cash.Proof.aj ℝ q6 q203 (Cash.Proof.leaf ⟨1952, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                     have q389 := Cash.Proof.both _ _ _ _ _ _ _ q383 (Cash.Proof.right0 _ _ _ _ _ q386 q387) q388
                                     have q390 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q381 q382) q389 (@Cash.Proof.aj ℝ _ _ _)
                                     have q391 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 48156534523794048, 17856⟩) (⟨0, 485610752, 17856⟩)
                                       (⟨0, 48156535009404800, 17856⟩) rfl
                                     have q392 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 48156535009404800, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q158
                                     let q393 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 48156535009404800, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q158
                                     have q394 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q391 q392) (@Cash.Proof.aj ℝ q6 q393 q237)
                                     have q395 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨26077786394770181648379, 0, 13950781249⟩ Cash.Proof.eps) q380) (Cash.Proof.node q203 (Cash.Proof.leaf ⟨1952, 0, 0⟩
                                       (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.node q393 q237)
                                     have q397 := @Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
                                     have q398 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                     have q399 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                     have q400 := Cash.L.log2Lower _ _ q83 (Cash.Proof.left0 _ _ _ _ _ q398 q399)
                                     have q401 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q402 := Cash.Proof.both _ _ _ _ _ _ _ q398 q401 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q403 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                     have q404 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q88 rfl
                                     have q405 := Cash.Proof.mulL _ _ _ _ _ _ q403 q404 (@Cash.Proof.aj ℝ _ _ _)
                                     have q406 := Cash.L.posScaleD _ _ _ 2 q397 q405 (Cash.L.negD _ _ 1 q402 (Cash.L.packD _ _ q400))
                                     have q407 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                     have q408 := Cash.Proof.both _ _ _ _ _ _ _ q277 q407 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q409 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q408 q406)
                                     have q410 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨26077786394770181648379, 0, 13950781249⟩) (⟨0, 26077786394770181648379, 13950781249⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                     have q411 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨26077786394770181648379, 0, 13950781249⟩) (⟨48156535218545984, 0, 17856⟩) q88 rfl
                                     have q412 := Cash.Proof.mulL _ _ _ _ _ _ q410 q411 (@Cash.Proof.aj ℝ _ _ _)
                                     have q413 := @Cash.Proof.aLeaf ℝ q6 q102 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q414 := @Cash.Proof.cLeaf ℝ q6 q102 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q415 := Cash.Proof.pre (Cash.L.Lg q26) 1 Cash.Proof.eps
                                     let q416 := Cash.Proof.leaf ⟨1, 0, 0⟩ q415
                                     have q417 := Cash.Proof.left0 _ _ _ _ _ q414 (@Cash.Proof.azl ℝ q6 q416)
                                     have q418 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q28) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q26) q59 q413 q417
                                     have q419 := @Cash.Proof.cLeaf ℝ q6 q415 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q420 := Cash.Proof.both _ _ _ _ _ _ _ q414 q419 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q421 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q102) rfl
                                     have q422 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q415) rfl
                                     let q423 := Cash.Proof.leaf ⟨0, 1, 1⟩ q415
                                     have q424 := Cash.Proof.mulL _ _ _ _ _ _ q421 q422 (@Cash.Proof.aj ℝ q6 q103 q423)
                                     have q425 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q424 (Cash.L.negD _ _ 4 q420 (Cash.L.packD _ _ q418))
                                     have q426 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q103 q423) Cash.Proof.Kind.eq q425
                                     have q427 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q6 q102) rfl
                                     have q428 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q415) rfl
                                     let q429 := Cash.Proof.leaf ⟨0, 32, 0⟩ q102
                                     have q430 := @Cash.Proof.aj ℝ q6 q429 (Cash.Proof.leaf ⟨16, 0, 0⟩ q415)
                                     have q431 := Cash.Proof.heqMul _ _ _ q426 (Cash.Proof.mulL _ _ _ _ _ _ q427 q428 q430)
                                     have q432 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q409 q93 q412) q431 (@Cash.Proof.both ℝ _ _ _ q429 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q429) (@Cash.Proof.aj ℝ _ _ _)
                                       (@Cash.Proof.aj ℝ _ _ _))
                                     have q433 := @Cash.Proof.aLeaf ℝ q6 q415 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q434 := @Cash.Proof.cLeaf ℝ q6 q415 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q435 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q149)
                                     have q436 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q26) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q24) q62 q433 (Cash.Proof.left0 _ _ _ _ _ q434 q435)
                                     have q437 := @Cash.Proof.cLeaf ℝ q6 q149 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q438 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q415) (Cash.Proof.leaf ⟨1, 0, 0⟩ q149) (Cash.Proof.leaf ⟨2, 0, 0⟩ q415) (Cash.Proof.leaf
                                       ⟨0, 1, 0⟩ q149) Cash.Proof.z Cash.Proof.z Cash.Proof.z q434 q437 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q439 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q415) rfl
                                     have q440 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q149) rfl
                                     let q441 := Cash.Proof.leaf ⟨0, 1, 1⟩ q149
                                     have q442 := Cash.Proof.mulL _ _ _ _ _ _ q439 q440 (@Cash.Proof.aj ℝ q6 q416 q441)
                                     have q443 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q442 (Cash.L.negD _ _ 4 q438 (Cash.L.packD _ _ q436))
                                     have q444 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q416 q441) Cash.Proof.Kind.eq q443
                                     have q445 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q6 q415) rfl
                                     have q446 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q149) rfl
                                     let q447 := Cash.Proof.leaf ⟨8, 0, 0⟩ q149
                                     have q448 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 16, 0⟩ q415) q447
                                     have q449 := Cash.Proof.heqMul _ _ _ q444 (Cash.Proof.mulL _ _ _ _ _ _ q445 q446 q448)
                                     have q450 := @Cash.Proof.cLeaf ℝ q6 q415 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                     have q451 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨48156535218545984, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                     have q452 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨48156535218545984, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q447
                                     have q453 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q450 q451) q452
                                     have q454 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 26077786394770181648379, 13950781249⟩ Cash.Proof.eps) q429) (Cash.Proof.node (Cash.Proof.leaf ⟨48156535218545984, 0, 17856⟩
                                       (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q447)
                                     have q455 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q432 q449 (Cash.Proof.left1 _ _ _ _ _ q453 q454)
                                     have q458 := fun (q456 : Cash.L.D q291 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q248) q260 q262 q296 _ _ _ 2 (@Cash.L.topD ℝ q6 q248) q265 q284
                                       (@Cash.L.negD ℝ _ q291 _ 1 q290 q456) rfl
                                     have q459 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node
                                       (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q294)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q290 (Cash.L.refute _ _ q458))
                                     have q460 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1952, 0, 0⟩) (⟨0, 1952, 0⟩) q341 rfl
                                     have q461 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨1952, 0, 0⟩) (⟨0, 11712, 0⟩) q88 rfl
                                     have q462 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1952, 0, 0⟩) (⟨1952, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q287) rfl
                                     have q463 := Cash.Proof.mulL _ _ _ _ _ _ q461 q462 (@Cash.Proof.aj ℝ _ _ _)
                                     have q464 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1952, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
                                       ⟨0, 11712, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1952, 0, 0⟩ q287))
                                     have q465 := Cash.Proof.hmul _ _ _ _ _ q459 (@Cash.Proof.hpos ℝ q6 (⟨1952, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q460 q463 q464)
                                     have q466 := @Cash.Proof.aLeaf ℝ q6 q287 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q467 := @Cash.Proof.cLeaf ℝ q6 q287 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q468 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q229)
                                     have q469 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q248) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q226) q300 q466 (Cash.Proof.left0 _ _ _ _ _ q467 q468)
                                     have q470 := @Cash.Proof.cLeaf ℝ q6 q229 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q471 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q287) (Cash.Proof.leaf ⟨1, 0, 0⟩ q229) (Cash.Proof.leaf ⟨2, 0, 0⟩ q287) (Cash.Proof.leaf
                                       ⟨0, 1, 0⟩ q229) Cash.Proof.z Cash.Proof.z Cash.Proof.z q467 q470 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q472 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q287) rfl
                                     have q473 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q229) rfl
                                     let q474 := Cash.Proof.leaf ⟨0, 1, 1⟩ q229
                                     have q475 := Cash.Proof.mulL _ _ _ _ _ _ q472 q473 (@Cash.Proof.aj ℝ q6 q294 q474)
                                     have q476 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q475 (Cash.L.negD _ _ 4 q471 (Cash.L.packD _ _ q469))
                                     have q477 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q294 q474) Cash.Proof.Kind.eq q476
                                     have q478 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1952, 0⟩) (⟨0, 1952, 0⟩) (@Cash.Proof.epsR ℝ q6 q287) rfl
                                     have q479 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1952, 0⟩) (⟨976, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q229) rfl
                                     let q480 := Cash.Proof.leaf ⟨976, 0, 0⟩ q229
                                     have q481 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1952, 0⟩ q287) q480
                                     have q482 := Cash.Proof.heqMul _ _ _ q477 (Cash.Proof.mulL _ _ _ _ _ _ q478 q479 q481)
                                     have q483 := @Cash.Proof.cLeaf ℝ q6 q287 (⟨1952, 0, 0⟩) (⟨0, 1952, 0⟩) rfl
                                     have q484 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1952, 0⟩ q287) q480 (Cash.Proof.leaf ⟨1952, 0, 0⟩ q287) Cash.Proof.z q480 q483 (@Cash.Proof.azl ℝ q6 q480)
                                     have q485 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 11712, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q480
                                     have q486 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1952, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
                                       ⟨0, 11712, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q480)
                                     have q487 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q484 q485) q486
                                     have q488 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q465 q482 q487
                                     have q490 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q491 := @Cash.Proof.left1 ℝ _ q18 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q11 Cash.Proof.z q18 q490 (@Cash.Proof.azr ℝ q6 q18)
                                     have q492 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q493 := Cash.Proof.left1 _ _ _ _ _ q492 (@Cash.Proof.azr ℝ q6 q114)
                                     have q496 := @Cash.Proof.cLeaf ℝ q6 q113 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q497 := Cash.Proof.both _ _ _ _ _ _ _ q496 q492 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     let q498 := Cash.Proof.leaf ⟨0, 1, 0⟩ q113
                                     let q499 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                     let q502 := Cash.Proof.node q429 q498
                                     have q503 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 26077786394770181648379, 13950781249⟩ Cash.Proof.eps) q502
                                     have q504 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q429 q498) q503
                                     let q505 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 26077786394770181648379, 13950781249⟩ Cash.Proof.eps) q502
                                     have q506 := @Cash.Proof.aj ℝ q6 q505 (Cash.Proof.leaf ⟨0, 1952, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                     have q507 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨48156535218545984, 0, 17856⟩) (⟨0, 11712, 0⟩)
                                       (⟨48156535009404800, 0, 17856⟩) rfl
                                     have q508 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨48156535009404800, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q447
                                     let q509 := Cash.Proof.node (Cash.Proof.leaf ⟨48156535009404800, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q447
                                     let q510 := Cash.Proof.node q480 q499
                                     have q511 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q507 q508) (@Cash.Proof.aj ℝ q6 q509 q510)
                                     have q512 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q505 (Cash.Proof.leaf ⟨0, 1952, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                       (Cash.Proof.node q509 q510)
                                     have q513 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q504 q506) q511 q512
                                     have q515 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨26077786394770181648379, 0, 13950781249⟩) (⟨0, 26077786394770181648379, 13950781249⟩) rfl
                                     have q516 := @Cash.Proof.cLeaf ℝ q6 q102 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                     have q517 := @Cash.Proof.both ℝ _ q378 q114 q429 q498 Cash.Proof.z Cash.Proof.z Cash.Proof.z q516 q496 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q518 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨26077786394770181648379, 0, 13950781249⟩ Cash.Proof.eps) q380 (Cash.Proof.leaf
                                       ⟨0, 26077786394770181648379, 13950781249⟩ Cash.Proof.eps) q502 Cash.Proof.z Cash.Proof.z Cash.Proof.z q515 q517 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q519 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1952, 0, 0⟩) (⟨0, 1952, 0⟩) rfl
                                     have q520 := Cash.Proof.left1 _ _ _ _ _ q519 (@Cash.Proof.azr ℝ q6 q203)
                                     have q521 := Cash.Proof.both _ _ _ _ _ _ _ q518 q520 (@Cash.Proof.azl ℝ q6 q203)
                                     have q522 := @Cash.Proof.cLeaf ℝ q6 q229 (⟨0, 976, 0⟩) (⟨976, 0, 0⟩) rfl
                                     have q523 := @Cash.Proof.right0 ℝ _ q480 q499 q237 Cash.Proof.z q499 q522 (@Cash.Proof.azl ℝ q6 q499)
                                     have q524 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 48156535009404800, 17856⟩) (⟨48156535009404800, 0, 17856⟩) rfl
                                     have q525 := @Cash.Proof.cLeaf ℝ q6 q149 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                     have q526 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 48156535009404800, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q158 (Cash.Proof.leaf
                                       ⟨48156535009404800, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q447 Cash.Proof.z Cash.Proof.z Cash.Proof.z q524 q525
                                       (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q527 := Cash.Proof.both _ _ _ _ _ _ _ q526 q523 (@Cash.Proof.azl ℝ q6 q499)
                                     have q528 := @Cash.Proof.both ℝ _ (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨26077786394770181648379, 0, 13950781249⟩ Cash.Proof.eps) q380) (Cash.Proof.node q203 (Cash.Proof.leaf ⟨1952, 0, 0⟩
                                       (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.node q393 q237) (Cash.Proof.node q505 (Cash.Proof.leaf ⟨0, 1952, 0⟩ (Cash.Proof.pre
                                       (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node q509 q510) q203 q499 (Cash.Proof.node q203 q499) q521 q527 (@Cash.Proof.aj ℝ q6 q203 q499)
                                     have q530 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q531 := Cash.Proof.both _ _ _ _ _ _ _ q530 q492 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q533 := fun (q1 : (¬q3 ^ 3 ≤ q4 :)) => have q43 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q39 q41 q42) (@Cash.Proof.negLE ℝ _ _ q4 q1) :); have q45 := (fun
                                       (q30 : Cash.L.D q7 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q7) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q11) (@Cash.Proof.left1 ℝ _ q7 _ q11 _ q7
                                       (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@Cash.Proof.azr ℝ _ q7)) (@Cash.Proof.left1 ℝ _ q9 q13 _ _ q9 (@Cash.Proof.cLeaf ℝ _ q12 _ _ rfl) (@Cash.Proof.azr ℝ _ q9)) _ 5 1 _ q30 (Cash.L.packD _ _ q33)
                                       (Cash.L.packD _ _ q43) (@Cash.L.topD ℝ q6 q14) rfl :); have q47 := (fun (q27 : Cash.L.D q28 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 2 1
                                       (@Cash.Proof.epsL ℝ _ _)) rfl) _ 5 _ q27 (Cash.L.packD _ _ q29) (Cash.L.refute _ _ q45) rfl :); have q49 := (fun (q25 : Cash.L.D q26 6) => Cash.L.Product.conflict _ _ _
                                       (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q47) (Cash.L.refute _ _ q47) q25 rfl :); have q51 := (fun
                                       (q23 : Cash.L.D q24 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q49)
                                       (Cash.L.refute _ _ q49) q23 rfl :); have q53 := (fun (q21 : Cash.L.D q22 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 8 8
                                       (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q51) (Cash.L.refute _ _ q51) q21 rfl :); have q55 := (fun (q19 : Cash.L.D q20 6) => Cash.L.Product.conflict _ _ _
                                       (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 16 16 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q53) (Cash.L.refute _ _ q53) q19 rfl :); have q57 := (fun
                                       (q16 : Cash.L.D q18 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ q17 _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 32 32 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q55)
                                       (Cash.L.refute _ _ q55) q16 rfl :); have q78 := (fun (q15 : Cash.L.D q11 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q11)
                                       (@Cash.Proof.left1 ℝ _ _ _ q11 _ _ (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.left1 ℝ _ _ q13 _ _ _ (@Cash.Proof.cLeaf ℝ _ q12 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ 6 _
                                       (Cash.L.refute _ _ q57) q15 q76 (@Cash.L.topD ℝ _ _) rfl :); have q80 := (fun (q5 : Cash.L.D q14 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q7)
                                       (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q11) (@Cash.Proof.left1 ℝ _ q7 _ q11 _ q7 (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@Cash.Proof.azr ℝ _ q7)) (@Cash.Proof.left1 ℝ _ q9 q13 _ _ q9
                                       (@Cash.Proof.cLeaf ℝ _ q12 _ _ rfl) (@Cash.Proof.azr ℝ _ q9)) _ _ 1 _ (@Cash.L.topD ℝ q6 q7) (Cash.L.refute _ _ q78) (Cash.L.packD _ _ q43) q5 rfl :);
                                       have q81 := (@Cash.L.unpackD ℝ q6 q14 Cash.Proof.Kind.gt (Cash.L.refute _ _ q80) :); have q211 := (@Cash.L.weaken ℝ _ q7 1 3 rfl (Cash.L.refute _ _ q45) :); have q218 := (fun
                                       (q202 : Cash.L.D q205 3) => Cash.L.orClash _ _ _ _ q210 q211 (Cash.L.negD _ _ _ q216 q202) :); have q219 := (@Cash.L.unpackD ℝ q6 q205 Cash.Proof.Kind.eq (Cash.L.refute _ _ q218) :);
                                       have q225 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q196 q201) q219 (Cash.Proof.right1 _ _ _ _ _ q223 q224) :);
                                       have q364 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q225 q350 (Cash.Proof.right0 _ _ _ _ _ q362 q363) :);
                                       have q375 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q184 q364 (Cash.Proof.both _ _ _ _ _ _ _ q370 q373 q374) :);
                                       have q396 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q148 q375 (Cash.Proof.both _ _ _ _ _ _ _ q390 q394 q395) :); have q495 := (fun (q489 : Cash.L.D
                                       (Cash.Proof.node q114 q13) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q18) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q11) q491 q493 _ _ 6 _
                                       (Cash.L.refute _ _ q57) (@Cash.L.topD ℝ q6 q11) q76 q489 (@Eq.refl Bool true) :); have q500 := (@Cash.L.unpackD ℝ q6 (Cash.Proof.node q498 q499) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q497
                                       (Cash.L.refute _ _ q495)) :); have q501 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q488 q500 (@Cash.Proof.both ℝ _ _ _ q498 q499 _ _ _ (@Cash.Proof.ajs ℝ _ _ q498)
                                       (@Cash.Proof.left1 ℝ _ _ q480 q499 _ _ (@Cash.Proof.aj ℝ _ q480 q499) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                       have q514 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q455 q501 q513 :); have q529 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q396 q514 q528 :);
                                       have q532 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q81 q529 q531 :); (Cash.Proof.hfalse q532 :)
                                     exact Classical.byContradiction q533))
  origin _ := m.origin _

variable [WAPI]

abbrev copy (C : t.Rolling) (v : Shard.Lift r s) : Mist t s where
  all := m.all.copy v
  rate := (Pile.copy_e ..).trans m.rate
  cost := le_antisymm ((Pile.copy_ht ..).trans m.cost.le) (Pile.ht_nn _)
  set u := (m.set u).copy C v
  home := m.home
  best u := (m.set u).copy_top (m.best u) C v

lemma copy_supply (C : t.Rolling) (v : Shard.Lift r s) (u) :
    (m.copy C v).supply u = (m.supply u).copy v := by cases u <;> rfl

lemma copy_bill (C : t.Rolling) (v : Shard.Lift r s) (j) :
    (m.copy C v).bill j = (m.bill j).lift v := by
  unfold bill Bill.lift
  dsimp
  congr 1
  exact funext fun i => m.copy_supply C v _

/-- Assemble masks on common shards by repetition. -/
lemma fill (C : t.Rolling) (init : ∀ u, (t.item u).Initial)
    (all : ∀ r, ∃ x : Pile t.toTheater r (t.Pair r), x.e = (t.Pair r).vol ∧ x.ht = 0) :
    ∃ r, Nonempty (Mist t r) := by
  choose r p h using fun u => (t.item u).winner (init u)
  obtain ⟨s,v⟩ := Shard.common r
  obtain ⟨x,e,z⟩ := all s
  exact ⟨s,⟨x,e,z,
    fun u => (p u).copy C (v u).some,
    init, fun u => (p u).copy_top (h u) C (v u).some⟩⟩

end Mist

/-- Mask supplies and demand winners. -/
structure Play (t : Script) (r : Shard) where
  m : Mist t r
  win (j) : (m.bill j).receipt.Entry
  near (j) : (m.bill j).receipt.Near (win j)

/-- Lift supplies to common multiple and play. -/
lemma Mist.play [WAPI] (m : Mist t r) (C : t.Rolling) :
    ∃ s, Nonempty (Play t s) := by
  obtain ⟨s,v,h⟩ := Receipt.play_all (fun j => (m.bill j).receipt) (t.I.dust^64) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                      let q2 := t.toDial
                                                                                      let q3 := q2.I
                                                                                      let q4 := Scale.dust q3 ^ 64
                                                                                      let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                      let q7 := Scale.H q3
                                                                                      let q8 := q7⁻¹
                                                                                      have q14 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q7))
                                                                                      let q20 := Cash.Proof.pre q7 1 Cash.Proof.eps
                                                                                      have q21 := @Cash.Proof.cLeaf ℝ q6 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                      have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q7) q21
                                                                                      have q23 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
                                                                                      have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q22 q23
                                                                                      let q28 : ℝ := Cash.Proof.pre (Nat.cast q2.n) 1 Cash.Proof.eps
                                                                                      let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                                                                                      let q31 : ℝ := Nat.cast q2.N
                                                                                      let q32 := Cash.Proof.pre q31 10000 Cash.Proof.eps
                                                                                      let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
                                                                                      let q51 := Cash.Proof.pre q31 1 Cash.Proof.eps
                                                                                      let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
                                                                                      let q54 : ℝ := Nat.cast q3.G
                                                                                      let q55 := Cash.Proof.pre q54 10000 Cash.Proof.eps
                                                                                      let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
                                                                                      let q74 := Cash.Proof.pre q54 1 Cash.Proof.eps
                                                                                      let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ q74
                                                                                      let q77 := q3.L
                                                                                      let q78 := Cash.Proof.pre q77 32 Cash.Proof.eps
                                                                                      let q79 := Cash.Proof.leaf ⟨1, 0, 0⟩ q78
                                                                                      let q85 := Cash.Proof.pre q77 1 Cash.Proof.eps
                                                                                      let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ q85
                                                                                      have q87 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                                      have q88 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                                      have q89 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                        (⟨3, 0, 0⟩) rfl
                                                                                      have q90 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _)
                                                                                        (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)
                                                                                        (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q87 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q88 q89
                                                                                      have q91 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                                      have q92 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
                                                                                        (⟨6, 0, 0⟩) rfl
                                                                                      have q93 := Cash.L.assemble _ _ _ _ _ _ q90 q90 (@Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl) q91 q92
                                                                                      have q94 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                                                                      have q95 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                                      have q96 := Cash.L.assemble _ _ _ _ _ _ q93 q94 (@Cash.Proof.hpos ℝ q6 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨15625, 0, 0⟩) rfl) q95
                                                                                        (@Cash.Proof.ajs ℝ _ _ _)
                                                                                      have q97 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                                                                      have q98 := Cash.Proof.left0 _ _ _ _ _ q97 (@Cash.Proof.azl ℝ q6 q86)
                                                                                      have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                                      have q100 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
                                                                                      have q101 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨1000000, 0, 0⟩) rfl) q99 q100
                                                                                      have q102 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                                                                      have q103 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 1000000) q102
                                                                                      have q104 := @Cash.Proof.ajs ℝ q6 q86 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
                                                                                      have q105 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q77) q103 q104
                                                                                      have q106 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q105 (And.left (Dial.pay q2))
                                                                                      have q107 := @Cash.Proof.cLeaf ℝ q6 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                      have q108 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q86 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                                        ⟨0, 1, 0⟩ q85) Cash.Proof.z Cash.Proof.z Cash.Proof.z q97 q107 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                                      have q109 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                                      have q110 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ q6 q85) (@Eq.refl Bool true)
                                                                                      have q111 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q85)
                                                                                      have q112 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q109 q110 q111) (Cash.L.negD _ _ 5 q108
                                                                                        (Cash.L.packD _ _ q106))
                                                                                      have q113 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                      have q114 := @Cash.Proof.cLeaf ℝ q6 q85 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                                                                      have q115 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q85) (Cash.Proof.leaf
                                                                                        ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ q85) Cash.Proof.z Cash.Proof.z Cash.Proof.z q113 q114 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                                      have q116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                                      have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q85) rfl
                                                                                      have q118 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q86
                                                                                      have q119 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ q85) (Cash.Proof.leaf
                                                                                        ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q86 (Cash.Proof.node (Cash.Proof.leaf
                                                                                        ⟨0, 1000000, 0⟩ Cash.Proof.eps) q86) q116 q117 q118
                                                                                      have q120 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q6 (⟨1000000, 0, 0⟩) rfl) q119 (Cash.L.negD _ _ _ q115 q112)
                                                                                      have q121 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩)
                                                                                        (⟨0, 1, 0⟩) rfl
                                                                                      have q122 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                                                                      let q123 := Cash.Proof.pre (Cash.L.Lg q86) 1 Cash.Proof.eps
                                                                                      have q124 := @Cash.Proof.cLeaf ℝ q6 q123 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                      have q125 := Cash.Proof.both _ _ _ _ _ _ _ q124 q122 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                                      have q126 := Cash.Proof.both _ _ _ _ _ _ _ q121 q125 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                                      have q127 := @Cash.L.topD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                        ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q123) (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre
                                                                                        (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
                                                                                      have q129 := fun (q84 : Cash.L.D q86 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q86) q96 q98
                                                                                        (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                                        (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) _ _ _ 7 q84 q101 q120 (Cash.L.negD _ _ _ q126 q127) rfl
                                                                                      have q131 := fun (q83 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q77 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q77 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q129)
                                                                                        (Cash.L.refute _ _ q129) q83 rfl
                                                                                      have q133 := fun (q82 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q77 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q77 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q131)
                                                                                        (Cash.L.refute _ _ q131) q82 rfl
                                                                                      have q135 := fun (q81 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q77 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q77 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q133)
                                                                                        (Cash.L.refute _ _ q133) q81 rfl
                                                                                      have q137 := fun (q80 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q77 16 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q77 _ _ _ 8 8 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q135)
                                                                                        (Cash.L.refute _ _ q135) q80 rfl
                                                                                      have q139 := fun (q76 : Cash.L.D q79 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ q78 _ _ _ (@Cash.Proof.preB ℝ _ q77 _ _ _ 16 16
                                                                                        (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q137) (Cash.L.refute _ _ q137) q76 rfl
                                                                                      have q140 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q77)
                                                                                      have q141 := Cash.Proof.preB q77 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q141 rfl
                                                                                      have q143 := Cash.Proof.preB q77 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q143 rfl
                                                                                      have q145 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q140 q142) q144
                                                                                      have q146 := Cash.Proof.preB q77 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q146 rfl
                                                                                      have q148 := Cash.Proof.preB q77 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q148 rfl
                                                                                      have q150 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q145 q147) q149
                                                                                      have q151 := Cash.Proof.preB q77 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q151 rfl
                                                                                      have q153 := @Cash.Proof.cLeaf ℝ q6 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                      have q154 := @Cash.Proof.normNeg ℝ _ (q77 ^ 32 :) q79 (Cash.Proof.leaf ⟨0, 1, 0⟩ q78) (Cash.Proof.powDouble _ _ _ _ q150 q152) q153
                                                                                      have q155 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q54) q154 (@Cash.Proof.ajs ℝ _ q75 _)
                                                                                      have q156 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q155 (And.left (And.right (Dial.pay q2)))
                                                                                      have q157 := @Cash.Proof.cLeaf ℝ q6 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                      have q158 := @Cash.Proof.cLeaf ℝ q6 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                      have q159 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q78) q75 q79 (Cash.Proof.leaf ⟨0, 1, 0⟩ q74) Cash.Proof.z Cash.Proof.z Cash.Proof.z q157 q158
                                                                                        (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                                      have q160 := @Cash.Proof.cLeaf ℝ q6 q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                      have q161 := @Cash.Proof.both ℝ _ q79 (Cash.Proof.leaf ⟨0, 1, 0⟩ q74) (Cash.Proof.leaf ⟨0, 1, 0⟩ q78) q75 Cash.Proof.z Cash.Proof.z Cash.Proof.z q153 q160
                                                                                        (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                                      have q162 := Cash.L.negD _ _ 6 q161 (Cash.L.negD _ _ 5 q159 (Cash.L.packD _ _ q156))
                                                                                      have q163 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q78) q75 q79 Cash.Proof.z q75 q157 (@Cash.Proof.azl ℝ q6 q75)
                                                                                      let q164 := Cash.Proof.pre (Cash.L.Lg q79) 1 Cash.Proof.eps
                                                                                      have q165 := @Cash.Proof.cLeaf ℝ q6 q164 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                      let q166 := Cash.Proof.pre (Cash.L.Lg q75) 1 Cash.Proof.eps
                                                                                      have q167 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q166)
                                                                                      have q168 := @Cash.Proof.cLeaf ℝ q6 q164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                      have q169 := @Cash.Proof.cLeaf ℝ q6 q166 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                      have q170 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q164) (Cash.Proof.leaf ⟨0, 1, 0⟩ q166) (Cash.Proof.leaf ⟨0, 1, 0⟩ q164) (Cash.Proof.leaf
                                                                                        ⟨1, 0, 0⟩ q166) Cash.Proof.z Cash.Proof.z Cash.Proof.z q168 q169 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                                      have q171 := @Cash.L.topD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q164) (Cash.Proof.leaf ⟨0, 1, 0⟩ q166))
                                                                                      have q173 := fun (q73 : Cash.L.D q75 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q75)
                                                                                        (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q79) q163 (Cash.Proof.left0 _ _ _ _ _ q165 q167) _ _ 5 7 q73 (Cash.L.refute _ _ q139) q162
                                                                                        (Cash.L.negD _ _ _ q170 q171) (@Eq.refl Bool true)
                                                                                      have q175 := fun (q72 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q54 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q54 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q173)
                                                                                        (Cash.L.refute _ _ q173) q72 rfl
                                                                                      have q177 := fun (q71 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q54 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q54 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q175)
                                                                                        (Cash.L.refute _ _ q175) q71 rfl
                                                                                      have q179 := fun (q70 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q54 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q54 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q177)
                                                                                        (Cash.L.refute _ _ q177) q70 rfl
                                                                                      have q181 := fun (q69 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q54 9 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q54 _ _ _ 8 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q179)
                                                                                        (Cash.L.refute _ _ q173) q69 rfl
                                                                                      have q183 := fun (q68 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q54 18 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q54 _ _ _ 9 9 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q181)
                                                                                        (Cash.L.refute _ _ q181) q68 rfl
                                                                                      have q185 := fun (q67 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q54 19 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q54 _ _ _ 18 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q183)
                                                                                        (Cash.L.refute _ _ q173) q67 rfl
                                                                                      have q187 := fun (q66 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q54 38 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q54 _ _ _ 19 19 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q185)
                                                                                        (Cash.L.refute _ _ q185) q66 rfl
                                                                                      have q189 := fun (q65 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q54 39 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q54 _ _ _ 38 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q187)
                                                                                        (Cash.L.refute _ _ q173) q65 rfl
                                                                                      have q191 := fun (q64 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q54 78 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q54 _ _ _ 39 39 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q189)
                                                                                        (Cash.L.refute _ _ q189) q64 rfl
                                                                                      have q193 := fun (q63 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q54 156 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q54 _ _ _ 78 78 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q191)
                                                                                        (Cash.L.refute _ _ q191) q63 rfl
                                                                                      have q195 := fun (q62 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q54 312 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q54 _ _ _ 156 156 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q193)
                                                                                        (Cash.L.refute _ _ q193) q62 rfl
                                                                                      have q197 := fun (q61 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q54 624 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q54 _ _ _ 312 312 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q195)
                                                                                        (Cash.L.refute _ _ q195) q61 rfl
                                                                                      have q199 := fun (q60 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q54 625 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q54 _ _ _ 624 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q197)
                                                                                        (Cash.L.refute _ _ q173) q60 rfl
                                                                                      have q201 := fun (q59 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q54 1250 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q54 _ _ _ 625 625 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q199)
                                                                                        (Cash.L.refute _ _ q199) q59 rfl
                                                                                      have q203 := fun (q58 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q54 2500 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q54 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q201)
                                                                                        (Cash.L.refute _ _ q201) q58 rfl
                                                                                      have q205 := fun (q57 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q54 5000 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q54 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q203)
                                                                                        (Cash.L.refute _ _ q203) q57 rfl
                                                                                      have q207 := fun (q53 : Cash.L.D q56 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ q55 _ _ _ (@Cash.Proof.preB ℝ _ q54 _ _ _ 5000 5000
                                                                                        (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q205) (Cash.L.refute _ _ q205) q53 rfl
                                                                                      have q208 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q54)
                                                                                      have q209 := Cash.Proof.preB q54 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q209 rfl
                                                                                      have q211 := Cash.Proof.preB q54 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q212 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q211 rfl
                                                                                      have q213 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q208 q210) q212
                                                                                      have q214 := Cash.Proof.preB q54 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q215 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q214 rfl
                                                                                      have q216 := Cash.Proof.preB q54 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q217 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q216 rfl
                                                                                      have q218 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q213 q215) (@Cash.Proof.normAtom ℝ q6 q54) q217
                                                                                      have q219 := Cash.Proof.preB q54 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q220 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q219 rfl
                                                                                      have q221 := Cash.Proof.preB q54 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q222 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q221 rfl
                                                                                      have q223 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q218 q220) (@Cash.Proof.normAtom ℝ q6 q54) q222
                                                                                      have q224 := Cash.Proof.preB q54 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q225 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q224 rfl
                                                                                      have q226 := Cash.Proof.preB q54 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q227 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q226 rfl
                                                                                      have q228 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q223 q225) (@Cash.Proof.normAtom ℝ q6 q54) q227
                                                                                      have q229 := Cash.Proof.preB q54 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q230 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q229 rfl
                                                                                      have q231 := Cash.Proof.preB q54 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q231 rfl
                                                                                      have q233 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q228 q230) q232
                                                                                      have q234 := Cash.Proof.preB q54 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q235 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q234 rfl
                                                                                      have q236 := Cash.Proof.preB q54 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q237 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q236 rfl
                                                                                      have q238 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q233 q235) q237
                                                                                      have q239 := Cash.Proof.preB q54 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q240 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q239 rfl
                                                                                      have q241 := Cash.Proof.powSucc _ _ _ _ _ q238 (@Cash.Proof.normAtom ℝ q6 q54) q240
                                                                                      have q242 := Cash.Proof.preB q54 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q243 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q242 rfl
                                                                                      have q244 := Cash.Proof.preB q54 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q245 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q244 rfl
                                                                                      have q246 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q241 q243) q245
                                                                                      have q247 := Cash.Proof.preB q54 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q248 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q247 rfl
                                                                                      have q249 := Cash.Proof.preB q54 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q250 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q249 rfl
                                                                                      have q251 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q246 q248) q250
                                                                                      have q252 := @Cash.Proof.cLeaf ℝ q6 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                      have q253 := @Cash.Proof.normNeg ℝ _ (q54 ^ 10000 :) q56 (Cash.Proof.leaf ⟨0, 1, 0⟩ q55) q251 q252
                                                                                      have q254 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q31) q253 (@Cash.Proof.ajs ℝ _ q52 _)
                                                                                      have q255 := And.left (And.right (And.right (And.right (Dial.pay q2))))
                                                                                      have q256 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q254 q255
                                                                                      have q257 := @Cash.Proof.cLeaf ℝ q6 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                      have q258 := @Cash.Proof.cLeaf ℝ q6 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                      have q259 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q55) q52 q56 (Cash.Proof.leaf ⟨0, 1, 0⟩ q51) Cash.Proof.z Cash.Proof.z Cash.Proof.z q257 q258
                                                                                        (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                                      have q260 := @Cash.Proof.cLeaf ℝ q6 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                      have q261 := @Cash.Proof.both ℝ _ q56 (Cash.Proof.leaf ⟨0, 1, 0⟩ q51) (Cash.Proof.leaf ⟨0, 1, 0⟩ q55) q52 Cash.Proof.z Cash.Proof.z Cash.Proof.z q252 q260
                                                                                        (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                                      have q262 := Cash.L.negD _ _ 6 q261 (Cash.L.negD _ _ 5 q259 (Cash.L.packD _ _ q256))
                                                                                      have q263 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q55) q52 q56 Cash.Proof.z q52 q257 (@Cash.Proof.azl ℝ q6 q52)
                                                                                      let q264 := Cash.Proof.pre (Cash.L.Lg q56) 1 Cash.Proof.eps
                                                                                      have q265 := @Cash.Proof.cLeaf ℝ q6 q264 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                      let q266 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q52) 1 Cash.Proof.eps)
                                                                                      have q267 := Cash.Proof.left1 _ _ _ _ _ q265 (@Cash.Proof.azr ℝ q6 q266)
                                                                                      have q268 := @Cash.L.topD ℝ q6 (Cash.Proof.node q266 (Cash.Proof.leaf ⟨0, 1, 0⟩ q264))
                                                                                      have q270 := fun (q50 : Cash.L.D q52 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q52)
                                                                                        (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q56) q263 q267 _ _ 5 _ q50 (Cash.L.refute _ _ q207) q262 q268 (@Eq.refl Bool true)
                                                                                      have q272 := fun (q49 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q31 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q31 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q270)
                                                                                        (Cash.L.refute _ _ q270) q49 rfl
                                                                                      have q274 := fun (q48 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q31 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q31 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q272)
                                                                                        (Cash.L.refute _ _ q272) q48 rfl
                                                                                      have q276 := fun (q47 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q31 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q31 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q274)
                                                                                        (Cash.L.refute _ _ q274) q47 rfl
                                                                                      have q278 := fun (q46 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q31 9 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q31 _ _ _ 8 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q276)
                                                                                        (Cash.L.refute _ _ q270) q46 rfl
                                                                                      have q280 := fun (q45 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q31 18 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q31 _ _ _ 9 9 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q278)
                                                                                        (Cash.L.refute _ _ q278) q45 rfl
                                                                                      have q282 := fun (q44 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q31 19 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q31 _ _ _ 18 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q280)
                                                                                        (Cash.L.refute _ _ q270) q44 rfl
                                                                                      have q284 := fun (q43 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q31 38 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q31 _ _ _ 19 19 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q282)
                                                                                        (Cash.L.refute _ _ q282) q43 rfl
                                                                                      have q286 := fun (q42 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q31 39 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q31 _ _ _ 38 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q284)
                                                                                        (Cash.L.refute _ _ q270) q42 rfl
                                                                                      have q288 := fun (q41 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q31 78 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q31 _ _ _ 39 39 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q286)
                                                                                        (Cash.L.refute _ _ q286) q41 rfl
                                                                                      have q290 := fun (q40 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q31 156 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q31 _ _ _ 78 78 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q288)
                                                                                        (Cash.L.refute _ _ q288) q40 rfl
                                                                                      have q292 := fun (q39 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q31 312 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q31 _ _ _ 156 156 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q290)
                                                                                        (Cash.L.refute _ _ q290) q39 rfl
                                                                                      have q294 := fun (q38 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q31 624 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q31 _ _ _ 312 312 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q292)
                                                                                        (Cash.L.refute _ _ q292) q38 rfl
                                                                                      have q296 := fun (q37 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q31 625 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q31 _ _ _ 624 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q294)
                                                                                        (Cash.L.refute _ _ q270) q37 rfl
                                                                                      have q298 := fun (q36 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q31 1250 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q31 _ _ _ 625 625 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q296)
                                                                                        (Cash.L.refute _ _ q296) q36 rfl
                                                                                      have q300 := fun (q35 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q31 2500 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q31 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q298)
                                                                                        (Cash.L.refute _ _ q298) q35 rfl
                                                                                      have q302 := fun (q34 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q31 5000 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q31 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q300)
                                                                                        (Cash.L.refute _ _ q300) q34 rfl
                                                                                      have q304 := fun (q30 : Cash.L.D q33 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ q32 _ _ _ (@Cash.Proof.preB ℝ _ q31 _ _ _ 5000 5000
                                                                                        (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q302) (Cash.L.refute _ _ q302) q30 rfl
                                                                                      have q305 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q31)
                                                                                      have q306 := Cash.Proof.preB q31 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q307 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q306 rfl
                                                                                      have q308 := Cash.Proof.preB q31 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q309 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q308 rfl
                                                                                      have q310 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q305 q307) q309
                                                                                      have q311 := Cash.Proof.preB q31 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q312 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q311 rfl
                                                                                      have q313 := Cash.Proof.preB q31 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q314 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q313 rfl
                                                                                      have q315 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q310 q312) (@Cash.Proof.normAtom ℝ q6 q31) q314
                                                                                      have q316 := Cash.Proof.preB q31 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q317 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q316 rfl
                                                                                      have q318 := Cash.Proof.preB q31 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q319 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q318 rfl
                                                                                      have q320 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q315 q317) (@Cash.Proof.normAtom ℝ q6 q31) q319
                                                                                      have q321 := Cash.Proof.preB q31 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q322 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q321 rfl
                                                                                      have q323 := Cash.Proof.preB q31 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q324 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q323 rfl
                                                                                      have q325 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q320 q322) (@Cash.Proof.normAtom ℝ q6 q31) q324
                                                                                      have q326 := Cash.Proof.preB q31 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q327 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q326 rfl
                                                                                      have q328 := Cash.Proof.preB q31 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q329 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q328 rfl
                                                                                      have q330 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q325 q327) q329
                                                                                      have q331 := Cash.Proof.preB q31 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q332 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q331 rfl
                                                                                      have q333 := Cash.Proof.preB q31 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q334 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q333 rfl
                                                                                      have q335 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q330 q332) q334
                                                                                      have q336 := Cash.Proof.preB q31 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q337 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q336 rfl
                                                                                      have q338 := Cash.Proof.powSucc _ _ _ _ _ q335 (@Cash.Proof.normAtom ℝ q6 q31) q337
                                                                                      have q339 := Cash.Proof.preB q31 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q340 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q339 rfl
                                                                                      have q341 := Cash.Proof.preB q31 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q342 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q341 rfl
                                                                                      have q343 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q338 q340) q342
                                                                                      have q344 := Cash.Proof.preB q31 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q345 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q344 rfl
                                                                                      have q346 := Cash.Proof.preB q31 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q347 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q346 rfl
                                                                                      have q348 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q343 q345) q347
                                                                                      have q349 := @Cash.Proof.cLeaf ℝ q6 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                      have q350 := @Cash.Proof.normNeg ℝ _ (q31 ^ 10000 :) q33 (Cash.Proof.leaf ⟨0, 1, 0⟩ q32) q348 q349
                                                                                      have q351 := @Cash.Proof.ajs ℝ q6 q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ q32)
                                                                                      have q352 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast q2.n)) q350 q351
                                                                                      have q353 := And.right (And.right (And.right (And.right (Dial.pay q2))))
                                                                                      have q354 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q352 (And.left q353)
                                                                                      have q355 := @Cash.Proof.cLeaf ℝ q6 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                      have q356 := @Cash.Proof.cLeaf ℝ q6 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                      have q357 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q32) q29 q33 (Cash.Proof.leaf ⟨0, 1, 0⟩ q28) Cash.Proof.z Cash.Proof.z Cash.Proof.z q355 q356
                                                                                        (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                                      have q358 := @Cash.Proof.cLeaf ℝ q6 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                      have q359 := @Cash.Proof.both ℝ _ q33 (Cash.Proof.leaf ⟨0, 1, 0⟩ q28) (Cash.Proof.leaf ⟨0, 1, 0⟩ q32) q29 Cash.Proof.z Cash.Proof.z Cash.Proof.z q349 q358
                                                                                        (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                                      have q360 := Cash.L.negD _ _ 6 q359 (Cash.L.negD _ _ 5 q357 (Cash.L.packD _ _ q354))
                                                                                      have q361 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q32) q29 q33 Cash.Proof.z q29 q355 (@Cash.Proof.azl ℝ q6 q29)
                                                                                      let q362 := Cash.Proof.pre (Cash.L.Lg q33) 1 Cash.Proof.eps
                                                                                      have q363 := @Cash.Proof.cLeaf ℝ q6 q362 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                      let q364 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q29) 1 Cash.Proof.eps)
                                                                                      have q365 := Cash.Proof.left1 _ _ _ _ _ q363 (@Cash.Proof.azr ℝ q6 q364)
                                                                                      have q366 := @Cash.L.topD ℝ q6 (Cash.Proof.node q364 (Cash.Proof.leaf ⟨0, 1, 0⟩ q362))
                                                                                      have q368 := fun (q27 : Cash.L.D q29 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q29)
                                                                                        (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q33) q361 q365 _ _ 5 _ q27 (Cash.L.refute _ _ q304) q360 q366 (@Eq.refl Bool true)
                                                                                      have q369 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q7 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q7)
                                                                                        (@Cash.Proof.normNeg ℝ _ _ q29 _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast q2.n)) q356) (@Cash.Proof.ajs ℝ _ _ _)) (And.left (And.right q353))
                                                                                      have q370 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ q29 _ _ _ _ q358 q21 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.packD _ _ q369)
                                                                                      have q371 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q7) (@Cash.Proof.normAtom ℝ _ _)
                                                                                      have q372 := @Cash.Proof.cLeaf ℝ q6 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                      have q373 := @Cash.Proof.left1 ℝ _ q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20) (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) Cash.Proof.z q29 q372 (@Cash.Proof.azr ℝ q6 q29)
                                                                                      let q374 := Cash.Proof.pre (Real.log q7) 1 Cash.Proof.eps
                                                                                      have q375 := @Cash.Proof.cLeaf ℝ q6 q374 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                      have q376 := Cash.Proof.left1 _ _ _ _ _ q375 (@Cash.Proof.azr ℝ q6 q364)
                                                                                      have q377 := @Cash.L.topD ℝ q6 (Cash.Proof.node q364 (Cash.Proof.leaf ⟨0, 1, 0⟩ q374))
                                                                                      have q379 := fun (q26 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                                        (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q29) q371 q373 q376 _ _ 6 _ (Cash.L.refute _ _ q368) q26 q370 q377 (@Eq.refl Bool true)
                                                                                      have q381 := fun (q19 : q7 ≤ 0) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 q19 :); have q380 := (Cash.L.intersect _ 5 2
                                                                                        (Cash.L.packD _ _ q25) (Cash.L.negD _ _ _ q21 (Cash.L.refute _ _ q379)) :); (Cash.L.botD _ q380 :)
                                                                                      have q382 := fun (q13 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 1 Cash.Proof.eps)) 6) => have q18 := (fun (q15 : 0 < q7⁻¹) =>
                                                                                        have q16 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q7 q7 _ _
                                                                                        (@Cash.Proof.normAtom ℝ _ q7) (@Cash.Proof.normAtom ℝ _ q7) (@Cash.Proof.normAtom ℝ _ q8)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                                                        (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q15 :); have q17 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q16) q13 :); (Cash.L.botD _ q17 :) :);
                                                                                        (Or.elim (And.left q14) q18 q381 :)
                                                                                      have q384 := fun (q12 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q382)
                                                                                        (Cash.L.refute _ _ q382) q12 rfl
                                                                                      have q386 := fun (q11 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q384)
                                                                                        (Cash.L.refute _ _ q384) q11 rfl
                                                                                      have q388 := fun (q10 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q386)
                                                                                        (Cash.L.refute _ _ q386) q10 rfl
                                                                                      have q390 := fun (q9 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 16 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 8 8 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q388)
                                                                                        (Cash.L.refute _ _ q388) q9 rfl
                                                                                      have q392 := fun (q5 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 32 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 16 16 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q390)
                                                                                        (Cash.L.refute _ _ q390) q5 rfl
                                                                                      have q393 := Cash.Proof.preB q8 _ _ _ 32 32 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q394 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q393 rfl
                                                                                      have q395 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q8)
                                                                                      have q396 := Cash.Proof.preB q8 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q397 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q396 rfl
                                                                                      have q398 := Cash.Proof.preB q8 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q399 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q398 rfl
                                                                                      have q400 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q395 q397) q399
                                                                                      have q401 := Cash.Proof.preB q8 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q402 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q401 rfl
                                                                                      have q403 := Cash.Proof.preB q8 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q404 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q403 rfl
                                                                                      have q405 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q400 q402) q404
                                                                                      have q406 := Cash.Proof.preB q8 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                                                                      have q407 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q406 rfl
                                                                                      have q408 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q405 q407) q394
                                                                                      let q409 := Cash.Proof.pre q8 64 Cash.Proof.eps
                                                                                      have q410 := @Cash.Proof.cLeaf ℝ q6 q409 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                      have q411 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (Cash.Proof.normNeg q4 _ _ q408 q410) (@Cash.Proof.azl ℝ _ _)
                                                                                      have q413 := @Cash.Proof.cLeaf ℝ q6 q409 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                      have q416 := fun (q1 : ¬0 < q4) => have q412 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q411 (Cash.Proof.negLT _ _ _ q1) :);
                                                                                        have q414 := (Cash.L.intersect _ 5 6 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q394)) (Cash.L.negD _ _ 5 q413 (Cash.L.packD _ _ q412)) :);
                                                                                        (Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ _ _ _ _ 32 32 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                                                                           (Cash.L.refute _ _ q392) (Cash.L.refute _ _ q392) q414 rfl :)
                                                                                      exact Classical.byContradiction q416))
  have k (j) : ∃ x, ((m.copy C v).bill j).receipt.Near x := by
    rw [m.copy_bill]
    obtain ⟨x,n⟩ := h j
    exact ⟨x,(m.bill j).near_lift v C x
      (((m.bill j).receipt.award_lift C v).trans n)⟩
  choose x n using k
  exact ⟨s,⟨m.copy C v,x,n⟩⟩
