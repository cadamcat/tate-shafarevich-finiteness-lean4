-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.SeedExchange
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Floor
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Single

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

namespace Kite

open Filter Analytic

variable (k : Kite) {D u v : ℝ}

/-- Lag coefficient for seed. -/
def lag (K : Type) [Field K] [NumberField K] (D : ℝ) :=
  (3 * D + rdLog K + 20) * log (3*k.base.L/k.r)

theorem lag_pos (d : 1 ≤ D) : 1 ≤ k.lag K D := by
  unfold lag
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
   let q4 : ℝ := Nat.cast k.base.L
   let q5 := log (3 * q4 / k.r)
   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q8 := Cash.Proof.pre q5 1 Cash.Proof.eps
   let q9 := Cash.Proof.pre D 1 q8
   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   have q11 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q8)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
   let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps)
   have q15 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q16 := Cash.Proof.left0 _ _ _ _ _ q15 (@Cash.Proof.azl ℝ q7 q14)
   have q17 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl)
   have q18 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q19 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre D 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q21 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre D 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := Cash.Proof.both _ _ _ _ _ _ _ q15 q21 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ D _ q14 _ _ (@Cash.Proof.normAtom ℝ _ D) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q18) (@Cash.Proof.ajs ℝ _ q14 _)) d
   have q24 := Cash.L.negD _ _ 6 q20 (Cash.L.negD _ _ 5 q22 (Cash.L.packD _ _ q23))
   have q26 := fun (q13 : Cash.L.D q14 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q14) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q16 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q13 q17 q24
     (@Cash.L.topD ℝ _ _) rfl
   let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   let q29 := Cash.Proof.pre q4 1 Cash.Proof.eps
   let q30 := Cash.Proof.leaf ⟨3, 0, 0⟩ q29
   let q31 := Cash.Proof.pre (Cash.L.Lg q30) 1 Cash.Proof.eps
   let q32 := Cash.Proof.pre (log k.r⁻¹) 1 Cash.Proof.eps
   let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q32
   let q34 := Cash.Proof.node (Cash.Proof.node q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)) q33
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q29) rfl
   have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 3) (@Cash.Proof.normAtom ℝ q7 q4) q35
   let q37 := Cash.Proof.pre k.r⁻¹ 1 Cash.Proof.eps
   have q38 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q37)
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q38 rfl
   have q40 := Cash.Proof.normMul _ _ _ _ _ q36 (@Cash.Proof.normAtom ℝ q7 (k.r⁻¹)) q39
   have q41 := Eq.trans (@Cash.Rules.div_rule ℝ q7 (3 * q4) k.r) q40
   have q42 := Cash.L.linkGiven _ _ _ q41 (@Cash.Proof.normAtom ℝ q7 q5)
   have q43 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q7 (k.r⁻¹))) (@Cash.Proof.normAtom ℝ q7 (log k.r⁻¹))
   let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
   let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
   have q46 := @Cash.Proof.cLeaf ℝ q7 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q47 := @Cash.Proof.cLeaf ℝ q7 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q48 := Cash.Proof.left1 _ _ _ _ _ q47 (@Cash.Proof.azr ℝ q7 q28)
   have q49 := Cash.Proof.both _ _ _ _ _ _ _ q48 q46 (@Cash.Proof.azr ℝ q7 q28)
   have q50 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q30) q43 q42 q39 (@Cash.Proof.aj ℝ q7 q44 q45) q49
   let q52 := Cash.Proof.pre q4 1 q37
   let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
   let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
   let q58 : ℝ := Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps
   let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
   have q60 := Cash.Proof.left0 _ _ _ _ _ q15 (@Cash.Proof.azl ℝ q7 q59)
   have q61 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q59 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q18) (@Cash.Proof.ajs ℝ _ q59 _)) (And.left (mL k.base))
   have q62 := @Cash.Proof.cLeaf ℝ q7 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q63 := Cash.Proof.both _ _ _ _ _ _ _ q15 q62 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q64 := @Cash.Proof.cLeaf ℝ q7 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q65 := Cash.Proof.both _ _ _ _ _ _ _ q18 q64 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q66 := Cash.L.negD _ _ 6 q65 (Cash.L.negD _ _ 5 q63 (Cash.L.packD _ _ q61))
   have q68 := fun (q57 : Cash.L.D q59 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q59) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q60 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q57 q17 q66
     (@Cash.L.topD ℝ _ _) rfl
   have q69 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ q56 _ _ (@Cash.Proof.normAtom ℝ q7 q4) (@Cash.Proof.normNeg ℝ _ _ q59 _ (@Cash.Proof.normAtom ℝ _ _) q62) (@Cash.Proof.ajs ℝ _ q56 _)) (Lm k.base)
   have q70 := @Cash.Proof.cLeaf ℝ q7 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := Cash.Proof.both _ _ _ _ _ _ _ q64 q70 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q72 := @Cash.Proof.cLeaf ℝ q7 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q73 := @Cash.Proof.left1 ℝ _ q59 (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) q56 Cash.Proof.z q59 q72 (@Cash.Proof.azr ℝ q7 q59)
   let q74 := Cash.Proof.pre (Cash.L.Lg q56) 1 Cash.Proof.eps
   have q75 := @Cash.Proof.cLeaf ℝ q7 q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q76 := Cash.Proof.pre (Cash.L.Lg q59) 1 Cash.Proof.eps
   have q77 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q76)
   have q78 := @Cash.Proof.cLeaf ℝ q7 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q79 := @Cash.Proof.cLeaf ℝ q7 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q74
   let q81 := Cash.Proof.leaf ⟨0, 1, 0⟩ q74
   have q82 := @Cash.Proof.both ℝ _ q80 (Cash.Proof.leaf ⟨0, 1, 0⟩ q76) q81 (Cash.Proof.leaf ⟨1, 0, 0⟩ q76) Cash.Proof.z Cash.Proof.z Cash.Proof.z q78 q79 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q83 := @Cash.L.topD ℝ q7 (Cash.Proof.node q80 (Cash.Proof.leaf ⟨0, 1, 0⟩ q76))
   have q85 := fun (q55 : Cash.L.D q56 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q59) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q56) q73 (Cash.Proof.left0 _ _ _ _ _ q75 q77) _ _ 6 7
     (Cash.L.refute _ _ q68) q55 (Cash.L.negD _ _ 5 q71 (Cash.L.packD _ _ q69)) (Cash.L.negD _ _ _ q82 q83) (@Eq.refl Bool true)
   have q87 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 k.r))
   let q93 := Cash.Proof.pre k.r 1 Cash.Proof.eps
   have q94 := @Cash.Proof.cLeaf ℝ q7 q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q95 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 k.r) q94
   have q96 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q93)
   have q97 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q95 q96
   have q99 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q100 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q93)
   have q101 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 k.r) q99 q100
   have q102 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q101 (And.left (spread k))
   have q104 := fun (q92 : k.r ≤ 0) => have q98 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q97 q92 :); have q103 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q98) (Cash.L.negD _ _ 1 q94 (Cash.L.packD _ _ q102)) :);
     (Cash.L.botD _ q103 :)
   have q105 := fun (q86 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) 6) => have q91 := (fun (q88 : 0 < k.r⁻¹) => have q89 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (k.r⁻¹))
     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q88 :); have q90 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q89) q86 :); (Cash.L.botD _ q90 :) :);
     (Or.elim (And.left q87) q91 q104 :)
   have q107 := fun (q51 : Cash.L.D q53 6) => Cash.L.Product.conflict _ _ _ q54 _ _ _ (Cash.L.refute _ _ q85) (Cash.L.refute _ _ q105) q51 rfl
   have q108 := @Cash.L.weaken ℝ _ q53 1 3 rfl (Cash.L.refute _ _ q107)
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q52) (@Eq.refl Bool true)
   have q110 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨3, 0, 0⟩) rfl) q109 q108
   have q111 := fun (q27 : Cash.L.D q34 3) => Cash.L.orClash _ _ _ _ q50 q110 q27
   have q112 := @Cash.L.unpackD ℝ q7 q34 Cash.Proof.Kind.eq (Cash.L.refute _ _ q111)
   let q114 := Cash.Proof.node (Cash.Proof.node q44 q81) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q115 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
   have q116 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q80
   have q117 := @Cash.Proof.left1 ℝ _ q44 q81 q80 Cash.Proof.z q44 q75 (@Cash.Proof.azr ℝ q7 q44)
   have q118 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q119 := @Cash.Proof.both ℝ _ (Cash.Proof.node q44 q81) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q80 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q44 Cash.Proof.z q44 q117 q118 (@Cash.Proof.azr ℝ q7 q44)
   have q120 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q115 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q56) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q30) q35 q116 q119
   have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q29) rfl
   have q122 := @Cash.L.weaken ℝ _ q56 1 3 rfl (Cash.L.refute _ _ q85)
   have q123 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨3, 0, 0⟩) rfl) q121 q122
   have q124 := fun (q113 : Cash.L.D q114 3) => Cash.L.orClash _ _ _ _ q120 q123 q113
   have q125 := @Cash.L.unpackD ℝ q7 q114 Cash.Proof.Kind.eq (Cash.L.refute _ _ q124)
   have q126 := @Cash.Proof.right0 ℝ _ q44 q81 (Cash.Proof.leaf ⟨0, 1, 0⟩ q31) Cash.Proof.z q81 q47 (@Cash.Proof.azl ℝ q7 q81)
   have q127 := Cash.Proof.left1 _ _ _ _ _ q126 (@Cash.Proof.aj ℝ q7 q28 q81)
   let q128 := Cash.Proof.node q28 q81
   have q129 := @Cash.Proof.aj ℝ q7 q128 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q130 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q128 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q33
   have q131 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q127 q129) q130
   let q133 := Cash.Proof.pre (log k.r) 1 Cash.Proof.eps
   let q134 := Cash.Proof.leaf ⟨1, 0, 0⟩ q133
   let q135 := Cash.Proof.pre (Wing.p k.base) 1 Cash.Proof.eps
   let q136 := Cash.Proof.leaf ⟨1, 0, 9999⟩ q135
   let q137 := Cash.Proof.pre (Cash.L.Lg q136) 1 Cash.Proof.eps
   let q138 := Cash.Proof.leaf ⟨0, 1, 0⟩ q137
   have q139 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 k.r) (@Cash.Proof.normAtom ℝ q7 (log k.r))
   have q140 := @Cash.Proof.cLeaf ℝ q7 q93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q141 := @Cash.Proof.left1 ℝ _ q136 (Cash.Proof.leaf ⟨0, 1, 0⟩ q93) (Cash.Proof.leaf ⟨1, 0, 0⟩ q93) Cash.Proof.z q136 q140 (@Cash.Proof.azr ℝ q7 q136)
   have q142 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
   have q143 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q144 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q7 10000) q143
   have q145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 9999⟩) (@Cash.Proof.epsR ℝ q7 q135) rfl
   have q146 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Wing.p k.base)) q144 q145
   have q147 := Eq.trans (@Cash.Rules.div_rule ℝ q7 (Wing.p k.base) 10000) q146
   have q148 := @Cash.Proof.aj ℝ q7 q136 (Cash.Proof.leaf ⟨0, 1, 0⟩ q93)
   have q149 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q147 q95 q148) (And.left (And.right (spread k)))
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9999⟩) (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q135) rfl
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsR ℝ q7 q93) rfl
   have q152 := Cash.Proof.mulL _ _ _ _ _ _ q150 q151 (@Cash.Proof.aj ℝ _ _ _)
   have q153 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q7 (⟨10000, 0, 0⟩) rfl) q152 (Cash.L.packD _ _ q149)
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000, 0⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q93) rfl
   have q155 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 9999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q145 q154 q148) q153
   have q156 := @Cash.Proof.cLeaf ℝ q7 q133 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q157 := Cash.Proof.leaf ⟨1, 0, 0⟩ q137
   have q158 := Cash.Proof.left0 _ _ _ _ _ q156 (@Cash.Proof.azl ℝ q7 q157)
   have q159 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 9999⟩) rfl) q145 (@Cash.L.topD ℝ _ _)
   have q160 := @Cash.Proof.cLeaf ℝ q7 q133 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q161 := @Cash.Proof.cLeaf ℝ q7 q137 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q162 := Cash.Proof.both _ _ _ _ _ _ _ q160 q161 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q164 := fun (q132 : Cash.L.D (Cash.Proof.node q134 q138) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q136) q139 q141 q158 _ 1 _ 2 q159 (Cash.L.packD _ _ q102) q155
     (Cash.L.negD _ _ _ q162 q132) (@Eq.refl Bool true)
   let q165 := Cash.Proof.leaf ⟨0, 1, 0⟩ q133
   have q166 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q165 q157) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q162 (Cash.L.refute _ _ q164))
   have q167 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q168 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)
   have q169 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q170 := Cash.Proof.mLeaf _ _ _ (⟨232192, 0, 0⟩) (⟨1, 0, 0⟩) (⟨232192, 0, 0⟩) q169 rfl
   have q171 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q172 := Cash.Proof.mLeaf _ _ _ (⟨25000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨25000, 0, 0⟩) q171 rfl
   have q173 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 232192, 0⟩) (⟨232192, 0, 0⟩) rfl
   have q174 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨25000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q175 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q167 q168 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨625, 0, 0⟩) rfl) q170 q172 (Cash.Proof.left1 _ _ _ _ _ q173 q174) (@Eq.refl Bool true)
   have q176 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q177 := Cash.Proof.mLeaf _ _ _ (⟨25000, 0, 0⟩) (⟨1, 0, 24999⟩) (⟨1, 0, 0⟩) q176 rfl
   have q178 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q179 := Cash.Proof.mLeaf _ _ _ (⟨0, 232192, 0⟩) (⟨1, 0, 24999⟩) (⟨0, 29024, 3124⟩) q178 rfl
   have q180 := Cash.Proof.mulL _ _ _ _ _ _ q177 q179 (@Cash.Proof.aj ℝ _ _ _)
   have q181 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 24999⟩) rfl) q180 (Cash.L.packD _ _ q175)
   have q182 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 29024, 3124⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q181
   have q183 := Cash.Proof.mLeaf _ _ _ (⟨198120, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198120, 0, 0⟩) q169 rfl
   have q184 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q185 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q184 rfl
   have q186 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 198120, 0⟩) (⟨198120, 0, 0⟩) rfl
   have q187 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨125000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q188 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q167 q115 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨3, 0, 0⟩) rfl) q183 q185 (Cash.Proof.left1 _ _ _ _ _ q186 q187) (@Eq.refl Bool true)
   have q189 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q190 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 124999⟩) (⟨1, 0, 0⟩) q189 rfl
   have q191 := Cash.Proof.mLeaf _ _ _ (⟨0, 198120, 0⟩) (⟨1, 0, 124999⟩) (⟨0, 4953, 3124⟩) q178 rfl
   have q192 := Cash.Proof.mulL _ _ _ _ _ _ q190 q191 (@Cash.Proof.aj ℝ _ _ _)
   have q193 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 124999⟩) rfl) q192 (Cash.L.packD _ _ q188)
   have q194 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4953, 3124⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q193
   have q195 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 29024, 3124⟩) (⟨0, 4953, 3124⟩) (⟨0, 33977, 3124⟩) rfl
   have q196 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q197 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 33977, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q198 := Cash.Proof.hadd _ _ _ _ _ q182 q194 (Cash.Proof.both _ _ _ _ _ _ _ q196 q195 q197)
   have q199 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q166 q198 (@Cash.Proof.both ℝ _ q165 q157 _ _ _ _ _ (@Cash.Proof.aj ℝ _ q165 _) (@Cash.Proof.aj ℝ _ q157 _) (@Cash.Proof.aj ℝ _ _ _))
   have q200 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q201 := @Cash.Proof.aj ℝ q7 q165 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q202 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q118 q200) q201
   let q203 := Cash.Proof.node q165 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q204 := Cash.Proof.left1 _ _ _ _ _ q202 (@Cash.Proof.aj ℝ q7 q128 q203)
   let q205 := Cash.Proof.node q157 q33
   have q206 := @Cash.Proof.aj ℝ q7 q205 (Cash.Proof.leaf ⟨0, 33977, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q207 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q33 q157) q206
   have q208 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q128 q203) (Cash.Proof.node q205 (Cash.Proof.leaf ⟨0, 33977, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q209 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hadd _ _ _ _ _ q112 q125 q131) q199 (Cash.Proof.both _ _ _ _ _ _ _ q204 q207 q208)
   have q211 := Cash.Proof.left0 _ _ _ _ _ q15 (@Cash.Proof.azl ℝ q7 q56)
   have q216 := fun (q213 : q4 = 0) => have q214 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q4 _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.normNeg ℝ _ q4 q56 _ (@Cash.Proof.normAtom ℝ q7 q4) q70)
     (@Cash.Proof.azl ℝ _ _)) q213 :); have q215 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q214) (@Cash.L.negD ℝ _ q56 _ 3 q70 q122) :); (Cash.L.botD _ q215 :)
   have q221 := fun (q212 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q29)) 1) => have q220 := (fun (q217 : 1 ≤ q4) => have q218 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _
     (@Cash.Proof.normSub ℝ _ q4 _ q56 _ _ (@Cash.Proof.normAtom ℝ q7 q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q18) (@Cash.Proof.ajs ℝ _ q56 _)) q217 :); have q219 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q218)
     (@Cash.L.negD ℝ _ _ _ 1 (@Cash.Proof.both ℝ _ _ _ _ q56 _ _ _ q18 q72 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) q212) :); (Cash.L.botD _ q219 :) :); (Or.elim (Cash.L.Rules.natGap k.base.L) q216 q220 :)
   have q222 := Cash.L.negD _ _ _ (@Cash.Proof.both ℝ _ _ _ _ q56 _ _ _ q18 q72 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (Cash.L.refute _ _ q221)
   have q224 := fun (q210 : Cash.L.D q80 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q56) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q211 (@Cash.Proof.azr ℝ q7 q80) _ 1 5 _
     (@Cash.L.topD ℝ q7 q56) q17 q222 q210 rfl
   have q225 := @Cash.L.unpackD ℝ q7 q80 Cash.Proof.Kind.ge (Cash.L.refute _ _ q224)
   let q227 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q135)) 1 Cash.Proof.eps
   let q228 := Cash.Proof.leaf ⟨1, 0, 0⟩ q227
   have q229 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Wing.p k.base)) q99 (@Cash.Proof.azr ℝ _ _)) (And.left (Protocols.price k.base))
   have q230 := @Cash.L.topD ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q231 := @Cash.Proof.cLeaf ℝ q7 q135 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q232 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (Wing.p k.base)) q231
   have q233 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q135)
   have q234 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) q232 q233
   have q235 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q234 (And.right (And.right (spread k)))
   have q236 := @Cash.Proof.cLeaf ℝ q7 q135 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q237 := Cash.Proof.both _ _ _ _ _ _ _ q18 q236 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q239 := fun (q226 : Cash.L.D q228 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q15 (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.azr ℝ q7 q228) 1 _ 6 _ (Cash.L.packD _ _ q229) q230 (Cash.L.negD _ _ 5 q237 (Cash.L.packD _ _ q235)) q226 rfl
   have q240 := @Cash.Proof.cLeaf ℝ q7 q227 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q241 := Cash.Proof.leaf ⟨0, 1, 0⟩ q227
   have q242 := @Cash.L.unpackD ℝ q7 q241 Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q240 (Cash.L.refute _ _ q239))
   have q243 := Cash.Proof.hadd _ _ _ _ _ q225 q242 (@Cash.Proof.aj ℝ q7 q80 q241)
   let q245 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node q241 q157) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q246 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨625, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q247 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q248 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
   have q249 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q250 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q251 := Cash.L.assemble _ _ _ _ _ _ q167 q167 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q249 q250
   have q252 := Cash.L.assemble _ _ _ _ _ _ q251 q251 (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q247 q248
   have q253 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q254 := Cash.L.assemble _ _ _ _ _ _ q252 q168 (@Cash.Proof.hpos ℝ q7 (⟨16, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨625, 0, 0⟩) rfl) q246 q253
   have q255 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9999⟩) (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q256 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q257 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q258 := Cash.Proof.both _ _ _ _ _ _ _ q256 q257 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q259 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q254 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 9999⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨10000, 0, 0⟩) rfl) q255 q258
   have q260 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q261 := @Cash.Proof.cLeaf ℝ q7 q227 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q262 := Cash.Proof.left0 _ _ _ _ _ q261 (@Cash.Proof.azl ℝ q7 q157)
   have q263 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q264 := @Cash.Proof.both ℝ _ (Cash.Proof.node q241 q157) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q228 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q157 Cash.Proof.z q157 q262 q263 (@Cash.Proof.azr ℝ q7 q157)
   have q265 := Cash.Proof.both _ _ _ _ _ _ _ q260 q264 (@Cash.Proof.azl ℝ q7 q157)
   have q266 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) q259 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q136) q145 (@Cash.Proof.right1 ℝ _ _ _ q228 _ _ (@Cash.Proof.aj ℝ _ q228 _) (@Cash.Proof.aj ℝ _ _ _)) q265
   have q268 := fun (q244 : Cash.L.D q245 3) => Cash.L.orClash _ _ _ _ q266 (@Cash.L.posScaleD ℝ _ _ q136 _ 3 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 9999⟩) rfl) q145 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (Cash.L.packD _ _ q229))) q244
   have q269 := @Cash.L.unpackD ℝ q7 q245 Cash.Proof.Kind.eq (Cash.L.refute _ _ q268)
   have q270 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q176 rfl
   have q271 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) q178 rfl
   have q272 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q227) rfl
   have q273 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q137) rfl
   have q274 := Cash.Proof.mulL _ _ _ _ _ _ q272 q273 (@Cash.Proof.aj ℝ q7 q228 q138)
   have q275 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q228 q138) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q276 := Cash.Proof.mulL _ _ _ _ _ _ q270 (Cash.Proof.mulL _ _ _ _ _ _ q274 q271 q275) (@Cash.Proof.aj ℝ _ _ _)
   have q277 := Cash.Proof.both _ _ _ _ _ _ _ q156 q46 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q278 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log k.r)) q160
   have q279 := @Cash.Proof.cLeaf ℝ q7 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q280 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log k.r⁻¹)) q279
   have q281 := @Cash.Proof.normSub ℝ _ (-log k.r) (log k.r⁻¹) q165 q33 (Cash.Proof.node q165 q33) q278 q280 (@Cash.Proof.aj ℝ q7 q165 q33)
   have q282 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q281 (And.right (And.right (Cash.L.Rules.inv k.r)))
   have q283 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q134 q45) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q277 (Cash.L.packD _ _ q282))
   have q284 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q134
   let q285 := Cash.Proof.node q138 q45
   have q286 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q138 q45) (@Cash.Proof.aj ℝ q7 q228 q285)
   let q287 := Cash.Proof.node q228 q285
   have q288 := @Cash.Proof.aj ℝ q7 q287 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q289 := Cash.Proof.node q134 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q290 := @Cash.Proof.aj ℝ q7 q289 (Cash.Proof.node q287 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q291 := Cash.Proof.both _ _ _ _ _ _ _ q284 (Cash.Proof.left0 _ _ _ _ _ q286 q288) q290
   have q292 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q269 q276) q283 q291
   have q293 := @Cash.Proof.right0 ℝ _ q228 q285 q241 Cash.Proof.z q285 q261 (@Cash.Proof.azl ℝ q7 q285)
   have q294 := @Cash.Proof.aj ℝ q7 q285 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q295 := Cash.Proof.node q80 q289
   have q296 := @Cash.Proof.aj ℝ q7 q295 (Cash.Proof.node q285 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q297 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q80 q289) (Cash.Proof.right0 _ _ _ _ _ q293 q294) q296
   have q298 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q243 q292 q297
   have q299 := @Cash.Proof.hpos ℝ q7 (⟨100000000, 0, 69314718⟩) rfl
   have q300 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q301 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q302 := Cash.L.log2Upper _ _ q167 (Cash.Proof.left1 _ _ _ _ _ q300 q301)
   have q303 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q304 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q178 rfl
   have q305 := Cash.Proof.mulL _ _ _ _ _ _ q303 q304 (@Cash.Proof.aj ℝ _ _ _)
   have q306 := Cash.L.posScaleD _ _ _ 1 q299 q305 (Cash.L.packD _ _ q302)
   have q307 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q306
   have q308 := @Cash.Proof.hpos ℝ q7 (⟨111650075069762682717, 0, 156249999999⟩) rfl
   have q309 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨111650075069762682717, 0, 156249999999⟩) (⟨111650075069762682717, 0, 156249999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q310 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨111650075069762682717, 0, 156249999999⟩) (⟨0, 3221540148486, 3124⟩) q178 rfl
   have q311 := Cash.Proof.mulL _ _ _ _ _ _ q309 q310 (@Cash.Proof.aj ℝ _ _ _)
   have q312 := @Cash.Proof.hpos ℝ q7 (⟨50000000, 0, 34657358⟩) rfl
   have q313 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q314 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q315 := Cash.L.log2Lower _ _ q167 (Cash.Proof.left0 _ _ _ _ _ q313 q314)
   have q316 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q317 := Cash.Proof.both _ _ _ _ _ _ _ q313 q316 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q318 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q319 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q178 rfl
   have q320 := Cash.Proof.mulL _ _ _ _ _ _ q318 q319 (@Cash.Proof.aj ℝ _ _ _)
   have q321 := Cash.L.posScaleD _ _ _ 2 q312 q320 (Cash.L.negD _ _ 1 q317 (Cash.L.packD _ _ q315))
   have q322 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q323 := Cash.Proof.both _ _ _ _ _ _ _ q18 q322 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q324 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q323 q321)
   have q325 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨111650075069762682717, 0, 156249999999⟩) (⟨0, 111650075069762682717, 156249999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q326 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨111650075069762682717, 0, 156249999999⟩) (⟨3221540194963, 0, 3124⟩) q178 rfl
   have q327 := Cash.Proof.mulL _ _ _ _ _ _ q325 q326 (@Cash.Proof.aj ℝ _ _ _)
   have q328 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨111650075069762682717, 0, 156249999999⟩) (⟨0, 111650075069762682717, 156249999999⟩) rfl
   have q329 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3221540148486, 3124⟩) (⟨3221540194963, 0, 3124⟩) (⟨46477, 0, 3124⟩) rfl
   have q330 := Cash.Proof.both _ _ _ _ _ _ _ q328 q329 (@Cash.Proof.azl ℝ _ _)
   have q331 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q307 q308 q311) (Cash.Proof.hmul _ _ _ _ _ q324 q308 q327) q330
   have q332 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨46477, 0, 3124⟩) (⟨33977, 0, 3124⟩) rfl
   have q333 := @Cash.Proof.aj ℝ q7 q285 (Cash.Proof.leaf ⟨33977, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q334 := @Cash.Proof.aj ℝ q7 q295 (Cash.Proof.node q285 (Cash.Proof.leaf ⟨33977, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q335 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q332 q333) q334
   have q336 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q298 q331 q335
   have q337 := Cash.Proof.left1 _ _ _ _ _ q75 (@Cash.Proof.azr ℝ q7 q28)
   have q338 := Cash.Proof.both _ _ _ _ _ _ _ q337 (@Cash.Proof.both ℝ _ q165 _ q134 _ _ _ _ q156 q260 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ q7 q28)
   have q339 := @Cash.Proof.cLeaf ℝ q7 q137 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q340 := Cash.Proof.both _ _ _ _ _ _ _ q339 q46 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q341 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 33977, 3124⟩) (⟨33977, 0, 3124⟩) rfl
   have q342 := @Cash.Proof.both ℝ _ q205 (Cash.Proof.leaf ⟨0, 33977, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q285 (Cash.Proof.leaf ⟨33977, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z Cash.Proof.z Cash.Proof.z q340 q341 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q343 := Cash.Proof.both _ _ _ _ _ _ _ q338 q342 (@Cash.Proof.azr ℝ q7 q28)
   have q344 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q209 q336 q343
   have q346 := fun (q6 : Cash.L.D q10 6) => Cash.L.Product.conflict _ _ _ q12 _ 1 _ (Cash.L.refute _ _ q26) (Cash.L.packD _ Cash.Proof.Kind.gt q344) q6 rfl
   have q347 := @Cash.L.unpackD ℝ q7 q10 Cash.Proof.Kind.gt (Cash.L.refute _ _ q346)
   have q348 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 2⟩) (⟨0, 20, 2⟩) (@Cash.Proof.epsR ℝ q7 q32) rfl
   have q349 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 2⟩) (⟨20, 0, 2⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
   have q350 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 2⟩) (⟨0, 20, 2⟩) (@Cash.Proof.epsR ℝ q7 q31) rfl
   have q351 := Cash.Proof.mulL _ _ _ _ _ _ q349 q350 (@Cash.Proof.aj ℝ _ _ _)
   let q352 := Cash.Proof.leaf ⟨20, 0, 2⟩ q8
   let q353 := Cash.Proof.leaf ⟨0, 20, 2⟩ q32
   have q354 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q352 (Cash.Proof.leaf ⟨0, 20, 2⟩ q31)) q353
   have q355 := Cash.Proof.heqMul _ _ _ q112 (Cash.Proof.mulL _ _ _ _ _ _ q351 q348 q354)
   have q356 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 2⟩) (⟨0, 20, 2⟩) q189 rfl
   have q357 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 2⟩) (⟨20, 0, 2⟩) (@Cash.Proof.epsR ℝ q7 q31) rfl
   have q358 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 2⟩) (⟨0, 20, 2⟩) (@Cash.Proof.epsR ℝ q7 q74) rfl
   have q359 := Cash.Proof.mulL _ _ _ _ _ _ q357 q358 (@Cash.Proof.aj ℝ _ _ _)
   let q360 := Cash.Proof.leaf ⟨0, 20, 2⟩ q74
   have q361 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨20, 0, 2⟩ q31) q360) (Cash.Proof.leaf ⟨0, 20, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q362 := Cash.Proof.heqMul _ _ _ q125 (Cash.Proof.mulL _ _ _ _ _ _ q359 q356 q361)
   have q363 := @Cash.Proof.cLeaf ℝ q7 q31 (⟨0, 20, 2⟩) (⟨20, 0, 2⟩) rfl
   have q364 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨20, 0, 2⟩ q31) q360 (Cash.Proof.leaf ⟨0, 20, 2⟩ q31) Cash.Proof.z q360 q363 (@Cash.Proof.azl ℝ q7 q360)
   have q365 := Cash.Proof.left1 _ _ _ _ _ q364 (@Cash.Proof.aj ℝ q7 q352 q360)
   let q366 := Cash.Proof.node q352 q360
   have q367 := @Cash.Proof.aj ℝ q7 q366 (Cash.Proof.leaf ⟨0, 20, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q368 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q366 (Cash.Proof.leaf ⟨0, 20, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q353
   have q369 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q365 q367) q368
   have q370 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 2⟩) (⟨0, 20, 2⟩) (@Cash.Proof.epsR ℝ q7 q133) rfl
   have q371 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 2⟩) (⟨20, 0, 2⟩) (@Cash.Proof.epsR ℝ q7 q137) rfl
   have q372 := Cash.Proof.mulL _ _ _ _ _ _ q370 q371 (@Cash.Proof.aj ℝ _ _ _)
   have q373 := Cash.Proof.hmul _ _ _ _ _ q166 (@Cash.Proof.hpos ℝ q7 (⟨20, 0, 2⟩) rfl) q372
   have q374 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 2⟩) (⟨20, 0, 2⟩) q176 rfl
   have q375 := Cash.Proof.mLeaf _ _ _ (⟨0, 29024, 3124⟩) (⟨20, 0, 2⟩) (⟨0, 116096, 1874⟩) q178 rfl
   have q376 := Cash.Proof.mulL _ _ _ _ _ _ q374 q375 (@Cash.Proof.aj ℝ _ _ _)
   have q377 := Cash.Proof.hmul _ _ _ _ _ q182 (@Cash.Proof.hpos ℝ q7 (⟨20, 0, 2⟩) rfl) q376
   have q378 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 2⟩) (⟨20, 0, 2⟩) q189 rfl
   have q379 := Cash.Proof.mLeaf _ _ _ (⟨0, 4953, 3124⟩) (⟨20, 0, 2⟩) (⟨0, 6604, 624⟩) q178 rfl
   have q380 := Cash.Proof.mulL _ _ _ _ _ _ q378 q379 (@Cash.Proof.aj ℝ _ _ _)
   have q381 := Cash.Proof.hmul _ _ _ _ _ q194 (@Cash.Proof.hpos ℝ q7 (⟨20, 0, 2⟩) rfl) q380
   have q382 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 116096, 1874⟩) (⟨0, 6604, 624⟩) (⟨0, 135908, 1874⟩) rfl
   have q383 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨20, 0, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨20, 0, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q384 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨20, 0, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨20, 0, 2⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 135908, 1874⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q385 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q377 q381 (Cash.Proof.both _ _ _ _ _ _ _ q383 q382 q384)
   have q386 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q373 q385 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q387 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 20, 2⟩) (⟨20, 0, 2⟩) rfl
   have q388 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨20, 0, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q389 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 20, 2⟩ q133) (Cash.Proof.leaf ⟨20, 0, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q390 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q387 q388) q389
   let q391 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 20, 2⟩ q133) (Cash.Proof.leaf ⟨20, 0, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q392 := Cash.Proof.left1 _ _ _ _ _ q390 (@Cash.Proof.aj ℝ q7 q366 q391)
   let q393 := Cash.Proof.leaf ⟨20, 0, 2⟩ q137
   let q394 := Cash.Proof.node q393 q353
   have q395 := @Cash.Proof.aj ℝ q7 q394 (Cash.Proof.leaf ⟨0, 135908, 1874⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q396 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q353 q393) q395
   have q397 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q366 q391) (Cash.Proof.node q394 (Cash.Proof.leaf ⟨0, 135908, 1874⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q398 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hadd _ _ _ _ _ q355 q362 q369) q386 (Cash.Proof.both _ _ _ _ _ _ _ q392 q396 q397)
   have q399 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 2⟩) (⟨0, 20, 2⟩) q176 rfl
   have q400 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨0, 20, 2⟩) (⟨0, 80, 2⟩) q178 rfl
   have q401 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 20, 2⟩) (⟨20, 0, 2⟩) (@Cash.Proof.epsR ℝ q7 q227) rfl
   have q402 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 2⟩) (⟨0, 20, 2⟩) (@Cash.Proof.epsR ℝ q7 q137) rfl
   have q403 := Cash.Proof.mulL _ _ _ _ _ _ q401 q402 (@Cash.Proof.aj ℝ _ _ _)
   let q404 := Cash.Proof.leaf ⟨20, 0, 2⟩ q227
   let q405 := Cash.Proof.leaf ⟨0, 20, 2⟩ q137
   let q406 := Cash.Proof.node q404 q405
   have q407 := @Cash.Proof.aj ℝ q7 q406 (Cash.Proof.leaf ⟨0, 80, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q408 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 20, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q406 (Cash.Proof.leaf ⟨0, 80, 2⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q409 := Cash.Proof.mulL _ _ _ _ _ _ q399 (Cash.Proof.mulL _ _ _ _ _ _ q403 q400 q407) q408
   have q410 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨0, 20, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨20, 0, 2⟩ q133)
   let q411 := Cash.Proof.leaf ⟨20, 0, 2⟩ q32
   let q412 := Cash.Proof.node q405 q411
   have q413 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q405 q411) (@Cash.Proof.aj ℝ q7 q404 q412)
   let q414 := Cash.Proof.node q404 q412
   have q415 := @Cash.Proof.aj ℝ q7 q414 (Cash.Proof.leaf ⟨0, 80, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q416 := Cash.Proof.node (Cash.Proof.leaf ⟨20, 0, 2⟩ q133) (Cash.Proof.leaf ⟨0, 20, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q417 := @Cash.Proof.aj ℝ q7 q416 (Cash.Proof.node q414 (Cash.Proof.leaf ⟨0, 80, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q418 := Cash.Proof.both _ _ _ _ _ _ _ q410 (Cash.Proof.left0 _ _ _ _ _ q413 q415) q417
   have q419 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 2⟩) (⟨20, 0, 2⟩) (@Cash.Proof.epsR ℝ q7 q133) rfl
   have q420 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 2⟩) (⟨20, 0, 2⟩) (@Cash.Proof.epsR ℝ q7 q32) rfl
   have q421 := Cash.Proof.mulL _ _ _ _ _ _ q419 q420 (@Cash.Proof.aj ℝ _ _ q411)
   have q422 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q269 q409) (Cash.Proof.heqMul _ _ _ q283 q421) q418
   let q423 := Cash.Proof.leaf ⟨20, 0, 2⟩ q74
   have q424 := @Cash.Proof.cLeaf ℝ q7 q227 (⟨0, 20, 2⟩) (⟨20, 0, 2⟩) rfl
   have q425 := @Cash.Proof.right0 ℝ _ q404 q412 (Cash.Proof.leaf ⟨0, 20, 2⟩ q227) Cash.Proof.z q412 q424 (@Cash.Proof.azl ℝ q7 q412)
   have q426 := @Cash.Proof.aj ℝ q7 q412 (Cash.Proof.leaf ⟨0, 80, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q427 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q423 q416) (Cash.Proof.node q412 (Cash.Proof.leaf ⟨0, 80, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q428 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q423 q416) (Cash.Proof.right0 _ _ _ _ _ q425 q426) q427
   have q429 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 2⟩) (⟨20, 0, 2⟩) (@Cash.Proof.epsR ℝ q7 q74) rfl
   have q430 := Cash.Proof.hmul _ _ _ _ _ q225 (@Cash.Proof.hpos ℝ q7 (⟨20, 0, 2⟩) rfl) q429
   have q431 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 2⟩) (⟨0, 20, 2⟩) (@Cash.Proof.epsR ℝ q7 q227) rfl
   have q432 := Cash.Proof.hmul _ _ _ _ _ q242 (@Cash.Proof.hpos ℝ q7 (⟨20, 0, 2⟩) rfl) q431
   have q433 := @Cash.Proof.aj ℝ q7 q423 (Cash.Proof.leaf ⟨0, 20, 2⟩ q227)
   have q434 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q430 q432 q433
   have q435 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q434 q422 q428
   let q437 := Cash.Proof.pre (rdLog K) 1 q8
   let q438 := Cash.Proof.leaf ⟨1, 0, 0⟩ q437
   have q439 := Cash.Proof.preL (rdLog K) _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q8)
   have q440 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q439 rfl
   have q441 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q99 (@Cash.Proof.azr ℝ _ _)) (@rdLog_nonneg _ _ qi2)
   have q443 := fun (q436 : Cash.L.D q438 2) => Cash.L.Product.conflict _ _ _ q440 5 1 _ (Cash.L.packD _ _ q441) (Cash.L.packD _ Cash.Proof.Kind.gt q344) q436 (@Eq.refl Bool true)
   have q444 := @Cash.L.unpackD ℝ q7 q438 Cash.Proof.Kind.ge (Cash.L.refute _ _ q443)
   have q445 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ q7 q437) (@Eq.refl Bool true)
   have q446 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt q438 (Cash.Proof.leaf ⟨1, 0, 2⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 2⟩ q437) q444 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 2⟩) rfl) q445
   have q447 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre D 1 Cash.Proof.eps)
   have q448 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q447 rfl
   have q449 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 3) (@Cash.Proof.normAtom ℝ q7 D) q448
   have q450 := Cash.Proof.normAdd _ _ _ _ _ q449 (@Cash.Proof.normAtom ℝ q7 (rdLog K)) (@Cash.Proof.ajs ℝ _ _ _)
   have q451 := Cash.Proof.normAdd _ _ _ _ _ q450 (@Cash.Proof.normNat ℝ q7 20) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q452 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q11 rfl
   have q453 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q8) rfl
   have q454 := Cash.Proof.mulL _ _ _ _ _ _ q453 q440 (@Cash.Proof.aj ℝ _ _ q438)
   have q455 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨20, 0, 0⟩ q8) q438) (Cash.Proof.leaf ⟨3, 0, 0⟩ q9)
   have q456 := Cash.Proof.normMul _ _ _ _ _ q451 (@Cash.Proof.normAtom ℝ q7 q5) (Cash.Proof.mulL _ _ _ _ _ _ q454 q452 q455)
   have q457 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have q458 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
   have q459 := @Cash.Proof.cLeaf ℝ q7 q437 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q460 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨20, 0, 0⟩ q8) q438 (Cash.Proof.leaf ⟨0, 20, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q437) Cash.Proof.z Cash.Proof.z Cash.Proof.z q458 q459 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q461 := Cash.Proof.both _ _ _ _ _ _ _ q460 q457 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q462 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) (Cash.Proof.normNeg _ _ _ q456 q461) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   have q464 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q9) (@Eq.refl Bool true)
   have q465 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ q7 q437) rfl
   have q466 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q467 := Cash.Proof.mLeaf _ _ _ (⟨0, 20, 0⟩) (⟨1, 0, 2⟩) (⟨0, 20, 2⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
   have q468 := Cash.Proof.mulL _ _ _ _ _ _ q466 q467 (@Cash.Proof.aj ℝ _ _ _)
   let q469 := Cash.Proof.leaf ⟨0, 20, 2⟩ q8
   let q470 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 2⟩ Cash.Proof.eps) q469
   let q471 := Cash.Proof.leaf ⟨0, 1, 2⟩ q437
   have q472 := Cash.Proof.mulL _ _ _ _ _ _ q468 q465 (@Cash.Proof.aj ℝ q7 q470 q471)
   let q473 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   have q474 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q470 q471) q473
   have q477 := @Cash.Proof.hpos ℝ q7 (⟨111108553827575182717, 0, 23437499999⟩) rfl
   have q478 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨111108553827575182717, 0, 23437499999⟩) (⟨111108553827575182717, 0, 23437499999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q479 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨111108553827575182717, 0, 23437499999⟩) (⟨0, 12823660593944, 1874⟩) q178 rfl
   have q480 := Cash.Proof.mulL _ _ _ _ _ _ q478 q479 (@Cash.Proof.aj ℝ _ _ _)
   have q481 := @Cash.Proof.hpos ℝ q7 (⟨37036184611795894239, 0, 7812499999⟩) rfl
   have q482 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨37036184611795894239, 0, 7812499999⟩) (⟨0, 37036184611795894239, 7812499999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q483 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨37036184611795894239, 0, 7812499999⟩) (⟨4274553593284, 0, 624⟩) q178 rfl
   have q484 := Cash.Proof.mulL _ _ _ _ _ _ q482 q483 (@Cash.Proof.aj ℝ _ _ _)
   have q485 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨111108553827575182717, 0, 23437499999⟩) (⟨0, 37036184611795894239, 7812499999⟩) (⟨0, 1, 2⟩) rfl
   have q486 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 12823660593944, 1874⟩) (⟨4274553593284, 0, 624⟩) (⟨185908, 0, 1874⟩) rfl
   have q487 := Cash.Proof.both _ _ _ _ _ _ _ q485 q486 (@Cash.Proof.aj ℝ _ _ _)
   have q488 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q307 q477 q480) (Cash.Proof.hmul _ _ _ _ _ q324 q481 q484) q487
   let q490 := Cash.Proof.node q469 q423
   have q491 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q423 q469) (@Cash.Proof.aj ℝ q7 q490 q416)
   have q492 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 80, 2⟩) (⟨185908, 0, 1874⟩) (⟨135908, 0, 1874⟩) rfl
   have q493 := @Cash.Proof.aj ℝ q7 q473 (Cash.Proof.leaf ⟨135908, 0, 1874⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q494 := Cash.Proof.node q473 (Cash.Proof.leaf ⟨135908, 0, 1874⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q495 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q492 q493) (@Cash.Proof.aj ℝ q7 q412 q494)
   have q496 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q490 q416) (Cash.Proof.node q412 q494)
   have q498 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨20, 0, 2⟩) (⟨0, 20, 2⟩) rfl
   have q499 := @Cash.Proof.cLeaf ℝ q7 q74 (⟨0, 20, 2⟩) (⟨20, 0, 2⟩) rfl
   have q500 := Cash.Proof.both _ _ _ _ _ _ _ q498 q499 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q501 := @Cash.Proof.cLeaf ℝ q7 q133 (⟨0, 20, 2⟩) (⟨20, 0, 2⟩) rfl
   have q502 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨20, 0, 2⟩) (⟨0, 20, 2⟩) rfl
   have q503 := Cash.Proof.both _ _ _ _ _ _ _ q501 q502 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q504 := Cash.Proof.both _ _ _ _ _ _ _ q500 q503 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q505 := @Cash.Proof.cLeaf ℝ q7 q137 (⟨20, 0, 2⟩) (⟨0, 20, 2⟩) rfl
   have q506 := @Cash.Proof.cLeaf ℝ q7 q32 (⟨0, 20, 2⟩) (⟨20, 0, 2⟩) rfl
   have q507 := Cash.Proof.both _ _ _ _ _ _ _ q505 q506 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q508 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 135908, 1874⟩) (⟨135908, 0, 1874⟩) rfl
   have q509 := @Cash.Proof.right1 ℝ _ q473 (Cash.Proof.leaf ⟨135908, 0, 1874⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 135908, 1874⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q473 q508 (@Cash.Proof.azr ℝ q7 q473)
   have q510 := Cash.Proof.both _ _ _ _ _ _ _ q507 q509 (@Cash.Proof.azl ℝ q7 q473)
   have q511 := Cash.Proof.both _ _ _ _ _ _ _ q504 q510 (@Cash.Proof.azl ℝ q7 q473)
   have q513 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q515 := fun (q1 : ¬1 ≤ (3 * D + rdLog K + 20) * q5) => have q463 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q462 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q475 := (Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _
     (Cash.L.packD _ _ q463)) (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q472 q464 q474) :); have q476 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q446 q475
     (@Cash.Proof.right0 ℝ _ _ q473 _ q470 _ (@Cash.Proof.right1 ℝ _ q470 q471 _ _ q470 (@Cash.Proof.cLeaf ℝ _ q437 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q470)) (@Cash.Proof.aj ℝ _ q470 q473)) :);
     have q489 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q476 q488 (@Cash.Proof.both ℝ _ q470 q473 _ _ q469 _ _ (@Cash.Proof.left0 ℝ _ _ q469 _ _ q469 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ _ q469)) (@Cash.Proof.aj ℝ _ q473 _) (@Cash.Proof.aj ℝ _ q469 _)) :); have q497 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q435 q489 (Cash.Proof.both _ _ _ _ _ _ _ q491 q495 q496) :);
     have q512 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q398 q497 q511 :); have q514 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q347 q512 q513 :); (Cash.Proof.hfalse q514 :)
   exact Classical.byContradiction q515)

theorem affordable (d : 1 ≤ D) : 12 * log (3/k.base.p) ≤ k.lag K D := by
  have i : log (3/k.base.p) ≤ log (3*k.base.L/k.r) := by (set_option backward.isDefEq.respectTransparency false in
                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                          let q3 := Wing.p k.base
                                                          let q4 := log (3 / q3)
                                                          let q5 : ℝ := Nat.cast k.base.L
                                                          let q6 := log (3 * q5 / k.r)
                                                          let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                          let q9 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                          let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                          let q11 := Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps
                                                          let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                          have q13 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q14 := Cash.Proof.left0 _ _ _ _ _ q13 (@Cash.Proof.azl ℝ q8 q10)
                                                          have q15 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 0⟩) rfl)
                                                          let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                                          have q19 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) q19
                                                          have q21 := @Cash.Proof.normSub ℝ _ 0 q5 Cash.Proof.z q17 q17 (@Cash.Proof.normZero ℝ q8) q20 (@Cash.Proof.azl ℝ q8 q17)
                                                          let q25 : ℝ := Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps
                                                          let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                                                          have q27 := Cash.Proof.left0 _ _ _ _ _ q13 (@Cash.Proof.azl ℝ q8 q26)
                                                          have q28 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q8) q28
                                                          have q30 := @Cash.Proof.ajs ℝ q8 q26 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                          have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Nat.cast k.base.m)) q29 q30
                                                          have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 (And.left (mL k.base))
                                                          have q33 := @Cash.Proof.cLeaf ℝ q8 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q34 := Cash.Proof.both _ _ _ _ _ _ _ q13 q33 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                          have q35 := @Cash.Proof.cLeaf ℝ q8 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q36 := Cash.Proof.both _ _ _ _ _ _ _ q28 q35 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                          have q37 := Cash.L.negD _ _ 6 q36 (Cash.L.negD _ _ 5 q34 (Cash.L.packD _ _ q32))
                                                          have q39 := fun (q24 : Cash.L.D q26 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q26)
                                                            (@Cash.L.linkOne ℝ q8 Cash.L.Rules.realLaw) q27 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q24 q15 q37 (@Cash.L.topD ℝ _ _) rfl
                                                          have q40 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ q10 _ _ (@Cash.Proof.normAtom ℝ q8 q5) (@Cash.Proof.normNeg ℝ _ _ q26 _
                                                            (@Cash.Proof.normAtom ℝ q8 (Nat.cast k.base.m)) q33) (@Cash.Proof.aj ℝ _ q10 _)) (Lm k.base)
                                                          have q41 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ q10 _ q17 q26 _ _ _ q19 q35 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (Cash.L.packD _ _ q40)
                                                          have q42 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q43 := @Cash.Proof.left0 ℝ _ q17 q26 q10 Cash.Proof.z q26 q42 (@Cash.Proof.azl ℝ q8 q26)
                                                          have q44 := @Cash.Proof.cLeaf ℝ q8 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q26) 1 Cash.Proof.eps)
                                                          have q46 := Cash.Proof.left1 _ _ _ _ _ q44 (@Cash.Proof.azr ℝ q8 q45)
                                                          let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                                          have q49 := fun (q23 : Cash.L.D q10 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q26)
                                                            (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q10) q43 q46 _ _ 6 _ (Cash.L.refute _ _ q39) q23 q41 (@Cash.L.topD ℝ q8 (Cash.Proof.node q45 q47)) (@Eq.refl Bool true)
                                                          have q50 := @Cash.L.weaken ℝ _ q10 1 3 rfl (Cash.L.refute _ _ q49)
                                                          have q52 := fun (q18 : q5 = 0) => have q22 := (@Cash.Proof.certify ℝ _ Cash.Proof.Kind.eq q5 0 q17 q21 q18 :); have q51 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q22)
                                                            (Cash.L.negD _ _ _ q19 q50) :); (Cash.L.botD _ q51 :)
                                                          have q57 := fun (q16 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q17) 1) => have q56 := (fun (q53 : 1 ≤ q5) =>
                                                            have q54 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ q10 _ _ (@Cash.Proof.normAtom ℝ q8 q5) q29 (@Cash.Proof.ajs ℝ _ q10 _)) q53 :);
                                                            have q55 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q54) (@Cash.L.negD ℝ _ _ _ 1 (@Cash.Proof.both ℝ _ _ q17 _ q10 _ _ _ q28 q42 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q16) :);
                                                            (Cash.L.botD _ q55 :) :); (Or.elim (Cash.L.Rules.natGap k.base.L) q52 q56 :)
                                                          have q58 := Cash.Proof.both _ _ _ _ _ _ _ q28 q42 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                          have q60 := fun (q7 : Cash.L.D q12 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q10) (@Cash.L.linkOne ℝ q8 Cash.L.Rules.realLaw) q14
                                                            (@Cash.Proof.azr ℝ q8 q12) _ 1 5 _ (@Cash.L.topD ℝ q8 q10) q15 (Cash.L.negD _ _ _ q58 (Cash.L.refute _ _ q57)) q7 rfl
                                                          have q61 := @Cash.L.unpackD ℝ q8 q12 Cash.Proof.Kind.ge (Cash.L.refute _ _ q60)
                                                          let q63 := Cash.Proof.leaf ⟨3, 0, 0⟩ q9
                                                          let q64 := Cash.Proof.pre (Cash.L.Lg q63) 1 Cash.Proof.eps
                                                          let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q64
                                                          let q66 := Cash.Proof.node q65 (Cash.Proof.node q47 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                          have q67 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
                                                          have q68 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q9) rfl
                                                          have q69 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q12
                                                          have q70 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q71 := Cash.Proof.both _ _ _ _ _ _ _ q44 q70 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                          have q72 := Cash.Proof.left1 _ _ _ _ _ q71 (@Cash.Proof.azr ℝ q8 q65)
                                                          have q73 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q67 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q10) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q63) q68 q69 q72
                                                          have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q9) rfl
                                                          have q75 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 0⟩) rfl) q74 q50
                                                          have q77 := fun (q62 : Cash.L.D q66 3) => @Cash.L.orClash ℝ _ q63 q66 Cash.Proof.Kind.eq Cash.Proof.Kind.eq q73 q75 q62
                                                          have q78 := @Cash.L.unpackD ℝ q8 q66 Cash.Proof.Kind.eq (Cash.L.refute _ _ q77)
                                                          let q79 := Cash.Proof.pre (log k.r) 1 Cash.Proof.eps
                                                          have q80 := @Cash.Proof.cLeaf ℝ q8 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q81 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log k.r)) q80
                                                          let q82 := Cash.Proof.pre (log k.r⁻¹) 1 Cash.Proof.eps
                                                          have q83 := @Cash.Proof.cLeaf ℝ q8 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q84 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log k.r⁻¹)) q83
                                                          let q85 := Cash.Proof.leaf ⟨0, 1, 0⟩ q82
                                                          have q86 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q79) q85
                                                          have q87 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q81 q84 q86) (And.right (And.right (Cash.L.Rules.inv k.r)))
                                                          have q88 := @Cash.Proof.cLeaf ℝ q8 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q89 := @Cash.Proof.cLeaf ℝ q8 q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q90 := Cash.Proof.both _ _ _ _ _ _ _ q88 q89 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                          let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q79
                                                          let q92 := Cash.Proof.leaf ⟨1, 0, 0⟩ q82
                                                          have q93 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q91 q92) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q90 (Cash.L.packD _ _ q87))
                                                          have q94 := @Cash.Proof.hpos ℝ q8 (⟨100000000, 0, 69314718⟩) rfl
                                                          have q95 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                          have q96 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q97 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                          have q98 := Cash.L.log2Upper _ _ q95 (Cash.Proof.left1 _ _ _ _ _ q96 q97)
                                                          have q99 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                          have q100 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                          have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q100 rfl
                                                          have q102 := Cash.Proof.mulL _ _ _ _ _ _ q99 q101 (@Cash.Proof.aj ℝ _ _ _)
                                                          have q103 := Cash.L.posScaleD _ _ _ 1 q94 q102 (Cash.L.packD _ _ q98)
                                                          have q104 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                            ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q103
                                                          have q105 := @Cash.Proof.hpos ℝ q8 (⟨24937914006911083101, 0, 39062499999⟩) rfl
                                                          have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨24937914006911083101, 0, 39062499999⟩) (⟨24937914006911083101, 0, 39062499999⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                          have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨24937914006911083101, 0, 39062499999⟩) (⟨0, 2878224350232, 3124⟩) q100 rfl
                                                          have q108 := Cash.Proof.mulL _ _ _ _ _ _ q106 q107 (@Cash.Proof.aj ℝ _ _ _)
                                                          let q110 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                          let q111 := Cash.Proof.leaf ⟨1, 0, 9999⟩ q110
                                                          let q112 := Cash.Proof.pre (Cash.L.Lg q111) 1 Cash.Proof.eps
                                                          let q113 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                                                          let q114 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node
                                                            (Cash.Proof.leaf ⟨1, 0, 3⟩ q112) (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.leaf
                                                            ⟨0, 1, 3⟩ q113)
                                                          have q115 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)
                                                          have q116 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨625, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                          have q117 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                          have q118 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                          have q119 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                          have q120 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                          have q121 := Cash.L.assemble _ _ _ _ _ _ q95 q95 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q119 q120
                                                          have q122 := Cash.L.assemble _ _ _ _ _ _ q121 q121 (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) q117 q118
                                                          have q123 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                            (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                          have q124 := Cash.L.assemble _ _ _ _ _ _ q122 q115 (@Cash.Proof.hpos ℝ q8 (⟨16, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨625, 0, 0⟩) rfl) q116 q123
                                                          have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9999⟩) (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                          have q126 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                          have q127 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q128 := Cash.Proof.both _ _ _ _ _ _ _ q126 q127 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                          have q129 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q8 Cash.L.Rules.realLaw) q124 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 9999⟩) rfl) (@Cash.Proof.hpos ℝ q8
                                                            (⟨10000, 0, 0⟩) rfl) q125 q128
                                                          have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 9999⟩) (@Cash.Proof.epsR ℝ q8 q110) rfl
                                                          have q131 := @Cash.Proof.cLeaf ℝ q8 q113 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q132 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                          have q133 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          let q134 := Cash.Proof.leaf ⟨1, 0, 0⟩ q112
                                                          have q135 := Cash.Proof.left1 _ _ _ _ _ q133 (@Cash.Proof.azr ℝ q8 q134)
                                                          have q136 := Cash.Proof.both _ _ _ _ _ _ _ q132 q135 (@Cash.Proof.azl ℝ q8 q134)
                                                          have q137 := Cash.Proof.both _ _ _ _ _ _ _ q136 q131 (@Cash.Proof.azr ℝ q8 q134)
                                                          have q138 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q3 _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ _)) q129
                                                            (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q111) q130 (@Cash.Proof.ajs ℝ _ _ _) q137
                                                          have q139 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q8)
                                                            (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Protocols.price k.base))
                                                          have q140 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 9999⟩) rfl) q130 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q139))
                                                          have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q100 rfl
                                                          have q142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q112) rfl
                                                          have q143 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                          have q144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) q143 rfl
                                                          have q145 := Cash.Proof.mulL _ _ _ _ _ _ q142 q144 (@Cash.Proof.aj ℝ _ q134 _)
                                                          have q146 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q134
                                                            (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                          have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q113) rfl
                                                          have q148 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q141 q145 q146) q147 (@Cash.Proof.aj ℝ _ _ _)
                                                          have q150 := fun (q109 : Cash.L.D q114 3) => have q149 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) q148 q109 :); (Cash.L.orClash _ _ _ _ q138 q140 q149 :)
                                                          have q151 := @Cash.L.unpackD ℝ q8 q114 Cash.Proof.Kind.eq (Cash.L.refute _ _ q150)
                                                          have q152 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q113) rfl
                                                          have q153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) q100 rfl
                                                          have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q112) rfl
                                                          have q155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) q143 rfl
                                                          have q156 := Cash.Proof.mulL _ _ _ _ _ _ q154 q155 (@Cash.Proof.aj ℝ _ _ _)
                                                          let q157 := Cash.Proof.leaf ⟨0, 1, 0⟩ q112
                                                          let q158 := Cash.Proof.node q157 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                          have q159 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q158
                                                          let q160 := Cash.Proof.leaf ⟨1, 0, 0⟩ q113
                                                          have q161 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q158) q160
                                                          have q162 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q153 q156 q159) q152 q161
                                                          have q163 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2878224350232, 3124⟩) (⟨0, 4, 0⟩)
                                                            (⟨0, 2878224362732, 3124⟩) rfl
                                                          have q164 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨24937914006911083101, 0, 39062499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2878224362732, 3124⟩ (Cash.Proof.pre (Cash.L.Lg
                                                            (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                          have q165 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨24937914006911083101, 0, 39062499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2878224362732, 3124⟩ (Cash.Proof.pre
                                                            (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q158
                                                          have q166 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q163 q164) q165
                                                          have q167 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨24937914006911083101, 0, 39062499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2878224362732, 3124⟩
                                                            (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q158) q160
                                                          have q168 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q104 q105 q108) (Cash.Proof.heqMul _ _ _ q151 q162) (Cash.Proof.right0 _ _ _ _ _ q166 q167)
                                                          let q169 := Cash.Proof.node q91 q157
                                                          have q170 := @Cash.Proof.aj ℝ q8 q169 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                          have q171 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q91 q157) q170
                                                          let q172 := Cash.Proof.node q169 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                          have q173 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨24937914006911083101, 0, 39062499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2878224362732, 3124⟩ (Cash.Proof.pre
                                                            (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q172
                                                          have q174 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨24937914006911083101, 0, 39062499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2878224362732, 3124⟩
                                                            (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q172) (Cash.Proof.node q92 q160)
                                                          have q175 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q171 q173) (@Cash.Proof.aj ℝ q8 q92 q160) q174
                                                          have q176 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q93 q168 q175
                                                          have q177 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                          have q178 := Cash.Proof.mLeaf _ _ _ (⟨232192, 0, 0⟩) (⟨1, 0, 0⟩) (⟨232192, 0, 0⟩) q177 rfl
                                                          have q179 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                          have q180 := Cash.Proof.mLeaf _ _ _ (⟨25000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨25000, 0, 0⟩) q179 rfl
                                                          have q181 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 232192, 0⟩) (⟨232192, 0, 0⟩) rfl
                                                          have q182 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨25000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                          have q183 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q95 q115 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨625, 0, 0⟩) rfl) q178 q180
                                                            (Cash.Proof.left0 _ _ _ _ _ q181 q182) (@Eq.refl Bool true)
                                                          have q184 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨25000, 0, 0⟩) (⟨0, 25000, 0⟩) rfl
                                                          have q185 := Cash.Proof.both _ _ _ _ _ _ _ q181 q184 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                          have q186 := Cash.Proof.mLeaf _ _ _ (⟨232192, 0, 0⟩) (⟨1, 0, 232191⟩) (⟨1, 0, 0⟩) q100 rfl
                                                          have q187 := Cash.Proof.mLeaf _ _ _ (⟨0, 25000, 0⟩) (⟨1, 0, 232191⟩) (⟨0, 3125, 29023⟩) q143 rfl
                                                          have q188 := Cash.Proof.mulL _ _ _ _ _ _ q186 q187 (@Cash.Proof.aj ℝ _ _ _)
                                                          have q189 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 232191⟩) rfl) q188 (Cash.L.negD _ _ 1 q185 (Cash.L.packD _ _ q183))
                                                          have q190 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q191 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3125, 29023⟩) (⟨3125, 0, 29023⟩) rfl
                                                          have q192 := Cash.Proof.both _ _ _ _ _ _ _ q190 q191 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                          have q193 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                            (Cash.Proof.leaf ⟨3125, 0, 29023⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q192 q189)
                                                          have q194 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨29024, 0, 3124⟩) (⟨0, 29024, 3124⟩) q100 rfl
                                                          have q195 := Cash.Proof.mLeaf _ _ _ (⟨3125, 0, 29023⟩) (⟨29024, 0, 3124⟩) (⟨1, 0, 0⟩) q143 rfl
                                                          have q196 := Cash.Proof.mulL _ _ _ _ _ _ q194 q195 (@Cash.Proof.aj ℝ _ _ _)
                                                          have q197 := Cash.Proof.hmul _ _ _ _ _ q193 (@Cash.Proof.hpos ℝ q8 (⟨29024, 0, 3124⟩) rfl) q196
                                                          let q198 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                                          have q199 := @Cash.Proof.cLeaf ℝ q8 q198 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q200 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) q199
                                                          let q201 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                          let q202 := Cash.Proof.leaf ⟨1, 0, 0⟩ q201
                                                          let q203 := Cash.Proof.leaf ⟨0, 1, 0⟩ q198
                                                          have q204 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) q200 (@Cash.Proof.aj ℝ q8 q202 q203)
                                                          have q208 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 k.r) (@Cash.Proof.normAtom ℝ q8 (log k.r))
                                                          let q209 := Cash.Proof.pre k.r 1 Cash.Proof.eps
                                                          have q210 := @Cash.Proof.cLeaf ℝ q8 q209 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q211 := @Cash.Proof.left1 ℝ _ q111 (Cash.Proof.leaf ⟨0, 1, 0⟩ q209) (Cash.Proof.leaf ⟨1, 0, 0⟩ q209) Cash.Proof.z q111 q210 (@Cash.Proof.azr ℝ q8 q111)
                                                          have q212 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                          have q213 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q209)
                                                          have q214 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 k.r) q212 q213
                                                          have q215 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q214 (And.left (spread k))
                                                          have q216 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                                          have q217 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                          have q218 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q8 10000) q217
                                                          have q219 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) q218 q130
                                                          have q220 := Eq.trans (@Cash.Rules.div_rule ℝ q8 q3 10000) q219
                                                          have q221 := @Cash.Proof.cLeaf ℝ q8 q209 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q222 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 k.r) q221
                                                          have q223 := @Cash.Proof.aj ℝ q8 q111 (Cash.Proof.leaf ⟨0, 1, 0⟩ q209)
                                                          have q224 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q220 q222 q223) (And.left (And.right (spread k)))
                                                          have q225 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9999⟩) (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q110) rfl
                                                          have q226 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsR ℝ q8 q209) rfl
                                                          have q227 := Cash.Proof.mulL _ _ _ _ _ _ q225 q226 (@Cash.Proof.aj ℝ _ _ _)
                                                          have q228 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q8 (⟨10000, 0, 0⟩) rfl) q227 (Cash.L.packD _ _ q224)
                                                          have q229 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000, 0⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q209) rfl
                                                          have q230 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 9999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q130 q229 q223) q228
                                                          have q231 := Cash.Proof.left0 _ _ _ _ _ q88 (@Cash.Proof.azl ℝ q8 q134)
                                                          have q232 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 9999⟩) rfl) q130 (@Cash.L.topD ℝ _ _)
                                                          have q233 := @Cash.Proof.cLeaf ℝ q8 q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q234 := Cash.Proof.both _ _ _ _ _ _ _ q80 q233 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                          have q236 := fun (q207 : Cash.L.D q169 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q111) q208 q211 q231 _ 1 _ 2 q232
                                                            (Cash.L.packD _ _ q215) q230 (Cash.L.negD _ _ _ q234 q207) (@Eq.refl Bool true)
                                                          let q237 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q79) q134
                                                          have q238 := @Cash.L.unpackD ℝ q8 q237 Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q234 (Cash.L.refute _ _ q236))
                                                          have q239 := @Cash.Proof.hpos ℝ q8 (⟨50000000, 0, 34657358⟩) rfl
                                                          have q240 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                          have q241 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                          have q242 := Cash.L.log2Lower _ _ q95 (Cash.Proof.left0 _ _ _ _ _ q240 q241)
                                                          have q243 := Cash.Proof.both _ _ _ _ _ _ _ q240 q190 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                          have q244 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                          have q245 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q100 rfl
                                                          have q246 := Cash.Proof.mulL _ _ _ _ _ _ q244 q245 (@Cash.Proof.aj ℝ _ _ _)
                                                          have q247 := Cash.L.posScaleD _ _ _ 2 q239 q246 (Cash.L.negD _ _ 1 q243 (Cash.L.packD _ _ q242))
                                                          have q248 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                          have q249 := Cash.Proof.both _ _ _ _ _ _ _ q28 q248 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                          have q250 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                            ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q249 q247)
                                                          have q251 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨24937914006911083101, 0, 39062499999⟩) (⟨0, 24937914006911083101, 39062499999⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                          have q252 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨24937914006911083101, 0, 39062499999⟩) (⟨2878224391756, 0, 3124⟩) q100 rfl
                                                          have q253 := Cash.Proof.mulL _ _ _ _ _ _ q251 q252 (@Cash.Proof.aj ℝ _ _ _)
                                                          have q254 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q238 (Cash.Proof.hmul _ _ _ _ _ q250 q105 q253) (@Cash.Proof.ajs ℝ _ q237 _)
                                                          let q256 := Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps
                                                          let q257 := Cash.Proof.leaf ⟨0, 1, 0⟩ q256
                                                          let q258 := Cash.Proof.node q202 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q257)
                                                          let q259 := Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps
                                                          have q260 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q259) rfl
                                                          have q261 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 3) (@Cash.Proof.normAtom ℝ q8 (q3⁻¹)) q260
                                                          have q262 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 3 q3) q261) (@Cash.Proof.normAtom ℝ q8 q4)
                                                          have q263 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q3 q3 _ _ (@Cash.Proof.normAtom ℝ q8 q3) (@Cash.Proof.normAtom ℝ q8 q3) (@Cash.Proof.normAtom ℝ q8 (q3⁻¹)))
                                                            (@Cash.Proof.normAtom ℝ q8 (log q3⁻¹))
                                                          let q264 := Cash.Proof.leaf ⟨1, 0, 0⟩ q256
                                                          have q265 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q264
                                                          have q266 := @Cash.Proof.cLeaf ℝ q8 q256 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q267 := Cash.Proof.both _ _ _ _ _ _ _ q70 q266 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                          have q268 := Cash.Proof.left1 _ _ _ _ _ q267 (@Cash.Proof.azr ℝ q8 q202)
                                                          have q269 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q67 q263 q262 q260 q265 q268
                                                          have q270 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q259) rfl
                                                          let q272 := Cash.Proof.leaf ⟨1, 0, 0⟩ q259
                                                          have q273 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q3))
                                                          have q275 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                          have q276 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (q3⁻¹)) q275 (@Cash.Proof.azr ℝ q8 q272)
                                                          have q281 := @Cash.Proof.cLeaf ℝ q8 q110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q282 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) q281
                                                          have q283 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q110)
                                                          have q284 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q282 q283
                                                          have q287 := fun (q280 : q3 ≤ 0) => have q285 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q284 q280 :); have q286 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q285)
                                                            (@Cash.L.negD ℝ _ _ _ 1 q281 (Cash.L.packD _ _ q139)) :); (Cash.L.botD _ q286 :)
                                                          have q288 := fun (q271 : Cash.L.D q272 6) => have q279 := (fun (q274 : 0 < q3⁻¹) => have q277 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q276 q274 :);
                                                            have q278 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q277) q271 :); (Cash.L.botD _ q278 :) :); (Or.elim (And.left q273) q279 q287 :)
                                                          have q289 := @Cash.L.weaken ℝ _ q272 1 3 rfl (Cash.L.refute _ _ q288)
                                                          have q290 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 0⟩) rfl) q270 q289
                                                          have q291 := fun (q255 : Cash.L.D q258 3) => Cash.L.orClash _ _ _ _ q269 q290 q255
                                                          have q292 := @Cash.L.unpackD ℝ q8 q258 Cash.Proof.Kind.eq (Cash.L.refute _ _ q291)
                                                          have q293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q201) (@Eq.refl Bool true)
                                                          have q294 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                          have q295 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q294 rfl
                                                          have q296 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q256) rfl
                                                          let q297 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q264
                                                          have q298 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q201) q297
                                                          have q299 := Cash.Proof.mulL _ _ _ _ _ _ q293 (Cash.Proof.mulL _ _ _ _ _ _ q295 q296 q265) q298
                                                          have q300 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q254 (Cash.Proof.heqMul _ _ _ q292 q299) (@Cash.Proof.left1 ℝ _ _ q237 _ _ _ (@Cash.Proof.aj ℝ _ q237 _)
                                                            (@Cash.Proof.aj ℝ _ _ _))
                                                          have q301 := @Cash.Proof.cLeaf ℝ q8 q201 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q302 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                          have q303 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q297
                                                          have q304 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q301 q302) q303
                                                          let q305 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q297
                                                          have q306 := Cash.Proof.right1 _ _ _ _ _ q304 (@Cash.Proof.aj ℝ q8 q237 q305)
                                                          have q307 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 29024, 3124⟩) (⟨2878224391756, 0, 3124⟩)
                                                            (⟨2878224362732, 0, 3124⟩) rfl
                                                          have q308 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 24937914006911083101, 39062499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2878224362732, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg
                                                            (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                          let q309 := Cash.Proof.node q237 q305
                                                          have q310 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 24937914006911083101, 39062499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2878224362732, 0, 3124⟩ (Cash.Proof.pre
                                                            (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q309
                                                          have q311 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q307 q308) q306 q310
                                                          have q312 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 24937914006911083101, 39062499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2878224362732, 0, 3124⟩
                                                            (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q309) q203
                                                          have q314 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨24937914006911083101, 0, 39062499999⟩) (⟨0, 24937914006911083101, 39062499999⟩) rfl
                                                          have q315 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2878224362732, 3124⟩) (⟨2878224362732, 0, 3124⟩) rfl
                                                          have q316 := Cash.Proof.both _ _ _ _ _ _ _ q314 q315 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                          have q317 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q297 (Cash.Proof.leaf
                                                            ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q297 q127 (@Cash.Proof.azl ℝ q8 q297)
                                                          have q318 := Cash.Proof.both _ _ _ _ _ _ _ q234 q317 (@Cash.Proof.azl ℝ q8 q297)
                                                          have q319 := Cash.Proof.both _ _ _ _ _ _ _ q316 q318 (@Cash.Proof.azl ℝ q8 q297)
                                                          let q320 := Cash.Proof.node q203 q160
                                                          have q321 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q160 q203) (@Cash.Proof.aj ℝ q8 q92 q320)
                                                          let q322 := Cash.Proof.node q92 q320
                                                          have q323 := Cash.Proof.both _ _ _ _ _ _ _ q319 q321 (@Cash.Proof.aj ℝ q8 q297 q322)
                                                          have q325 := @Cash.Proof.left1 ℝ _ q47 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                            (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q47 q70 (@Cash.Proof.azr ℝ q8 q47)
                                                          have q326 := Cash.Proof.right0 _ _ _ _ _ q325 (@Cash.Proof.aj ℝ q8 q47 q264)
                                                          let q327 := Cash.Proof.node q47 q264
                                                          have q328 := Cash.Proof.left1 _ _ _ _ _ q326 (@Cash.Proof.aj ℝ q8 q65 q327)
                                                          have q329 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q65 q327) q322
                                                          let q332 := Cash.Proof.node q65 (Cash.Proof.node q92 q203)
                                                          have q333 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 3) (@Cash.Proof.normAtom ℝ q8 q5) q68
                                                          let q334 := Cash.Proof.pre k.r⁻¹ 1 Cash.Proof.eps
                                                          have q335 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q334)
                                                          have q336 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q335 rfl
                                                          have q337 := Cash.Proof.normMul _ _ _ _ _ q333 (@Cash.Proof.normAtom ℝ q8 (k.r⁻¹)) q336
                                                          have q338 := Eq.trans (@Cash.Rules.div_rule ℝ q8 (3 * q5) k.r) q337
                                                          have q339 := Cash.L.linkGiven _ _ _ q338 (@Cash.Proof.normAtom ℝ q8 q6)
                                                          have q340 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 k.r) (@Cash.Proof.normAtom ℝ q8 k.r) (@Cash.Proof.normAtom ℝ q8 (k.r⁻¹)))
                                                            (@Cash.Proof.normAtom ℝ q8 (log k.r⁻¹))
                                                          have q341 := @Cash.Proof.cLeaf ℝ q8 q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          let q342 := Cash.Proof.leaf ⟨1, 0, 0⟩ q198
                                                          have q343 := Cash.Proof.left0 _ _ _ _ _ q89 (@Cash.Proof.azl ℝ q8 q342)
                                                          have q344 := Cash.Proof.both _ _ _ _ _ _ _ q341 q343 (@Cash.Proof.azl ℝ q8 q342)
                                                          have q345 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q63) q340 q339 q336 (@Cash.Proof.aj ℝ q8 q65 q92) q344
                                                          let q347 := Cash.Proof.pre q5 1 q334
                                                          let q348 := Cash.Proof.leaf ⟨1, 0, 0⟩ q347
                                                          have q349 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q335 rfl
                                                          have q351 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 k.r))
                                                          have q357 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q209)
                                                          have q358 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q222 q357
                                                          have q361 := fun (q356 : k.r ≤ 0) => have q359 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q358 q356 :); have q360 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q359)
                                                            (Cash.L.negD _ _ 1 q221 (Cash.L.packD _ _ q215)) :); (Cash.L.botD _ q360 :)
                                                          have q362 := fun (q350 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q334) 6) => have q355 := (fun (q352 : 0 < k.r⁻¹) => have q353 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                                            (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (k.r⁻¹)) q275 (@Cash.Proof.azr ℝ _ _)) q352 :); have q354 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q353) q350 :);
                                                            (Cash.L.botD _ q354 :) :); (Or.elim (And.left q351) q355 q361 :)
                                                          have q364 := fun (q346 : Cash.L.D q348 6) => Cash.L.Product.conflict _ _ _ q349 _ _ _ (Cash.L.refute _ _ q49) (Cash.L.refute _ _ q362) q346 (@Eq.refl Bool true)
                                                          have q365 := @Cash.L.weaken ℝ _ q348 1 3 rfl (Cash.L.refute _ _ q364)
                                                          have q366 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q347) (@Eq.refl Bool true)
                                                          have q367 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 0⟩) rfl) q366 q365
                                                          have q368 := @Cash.Proof.cLeaf ℝ q8 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q369 := @Cash.Proof.cLeaf ℝ q8 q198 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q370 := Cash.Proof.both _ _ _ _ _ _ _ q83 q369 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                          have q371 := @Cash.Proof.both ℝ _ q65 (Cash.Proof.node q92 q203) (Cash.Proof.leaf ⟨0, 1, 0⟩ q64) (Cash.Proof.node q85 q342) Cash.Proof.z Cash.Proof.z Cash.Proof.z q368 q370
                                                            (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                          have q373 := fun (q331 : Cash.L.D q332 3) => Cash.L.orClash _ _ _ _ q345 q367 (Cash.L.negD _ _ _ q371 q331)
                                                          have q374 := @Cash.L.unpackD ℝ q8 q332 Cash.Proof.Kind.eq (Cash.L.refute _ _ q373)
                                                          have q375 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q64) (@Eq.refl Bool true)
                                                          have q376 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q82) rfl
                                                          have q377 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q198) rfl
                                                          have q378 := Cash.Proof.mulL _ _ _ _ _ _ q376 q377 (@Cash.Proof.aj ℝ q8 q85 q342)
                                                          have q379 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q64) (Cash.Proof.node q85 q342)
                                                          have q380 := Cash.Proof.heqMul _ _ _ q374 (Cash.Proof.mulL _ _ _ _ _ _ q375 q378 q379)
                                                          have q381 := @Cash.Proof.cLeaf ℝ q8 q256 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q382 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q3⁻¹)) q381
                                                          have q383 := @Cash.Proof.cLeaf ℝ q8 q113 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q384 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q3)) q383
                                                          have q385 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q113) q257
                                                          have q386 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q384 q382 q385) (And.right (And.right (Cash.L.Rules.inv q3)))
                                                          have q387 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ q257 _ q264 q160 _ _ _ q266 q131 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (Cash.L.packD _ _ q386)
                                                          have q388 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q264 q160) Cash.Proof.Kind.eq q387
                                                          have q389 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q256) rfl
                                                          have q390 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q113) rfl
                                                          have q391 := Cash.Proof.mulL _ _ _ _ _ _ q389 q390 (@Cash.Proof.aj ℝ _ q257 _)
                                                          have q392 := Cash.Proof.hadd _ _ _ _ _ q380 (Cash.Proof.heqMul _ _ _ q388 q391) (@Cash.Proof.both ℝ _ _ _ q257 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q257)
                                                            (@Cash.Proof.left1 ℝ _ q85 q342 _ _ _ (@Cash.Proof.aj ℝ _ q342 _) (@Cash.Proof.aj ℝ _ q85 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                          have q394 := @Cash.Proof.cLeaf ℝ q8 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q396 := fun (q1 : ¬q4 ≤ q6) => have q205 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q204 (Cash.Proof.negLE _ _ _ q1) :);
                                                            have q206 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q197 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q205)) (@Cash.Proof.right0 ℝ _ q202 q203 _ _ _
                                                            (@Cash.Proof.left1 ℝ _ _ _ q202 _ _ (@Cash.Proof.aj ℝ _ _ q202) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q203)) :);
                                                            have q313 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q206 q300 (Cash.Proof.left0 _ _ _ _ _ q311 q312) :);
                                                            have q324 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q176 q313 q323 :); have q330 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q78 q324
                                                            (Cash.Proof.right0 _ _ _ _ _ q328 q329) :); have q393 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q330 q392 (@Cash.Proof.both ℝ _ _ q322 _ _ q47 _ q47
                                                            (@Cash.Proof.both ℝ _ q65 q327 _ q257 _ q47 q47 q368 (@Cash.Proof.left1 ℝ _ q47 q264 q257 _ q47 q381 (@Cash.Proof.azr ℝ q8 q47)) (@Cash.Proof.azl ℝ _ q47))
                                                            (@Cash.Proof.both ℝ _ q92 q320 q85 _ _ _ _ q83 (@Cash.Proof.both ℝ _ q203 q160 q342 _ _ _ _ q369 q383 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
                                                            (@Cash.Proof.azr ℝ q8 q47)) :); have q395 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q61 q393 q394 :); (Cash.Proof.hfalse q395 :)
                                                          exact Classical.byContradiction q396)
  have j : 0 ≤ log (3*k.base.L/k.r) := by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                           let q3 : ℝ := Nat.cast k.base.L
                                           let q4 := log (3 * q3 / k.r)
                                           let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                           have q6 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                           have q7 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
                                           have q8 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q9 := Cash.Proof.mLeaf _ _ _ (⟨198120, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198120, 0, 0⟩) q8 rfl
                                           have q10 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q11 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q10 rfl
                                           have q12 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 198120, 0⟩) (⟨198120, 0, 0⟩) rfl
                                           have q13 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨125000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q14 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q6 q7 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q9 q11 (Cash.Proof.left1 _ _ _ _ _ q12 q13) (@Eq.refl Bool true)
                                           have q15 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q16 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 124999⟩) (⟨1, 0, 0⟩) q15 rfl
                                           have q17 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 198120, 0⟩) (⟨1, 0, 124999⟩) (⟨0, 4953, 3124⟩) q17 rfl
                                           have q19 := Cash.Proof.mulL _ _ _ _ _ _ q16 q18 (@Cash.Proof.aj ℝ _ _ _)
                                           have q20 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 124999⟩) rfl) q19 (Cash.L.packD _ _ q14)
                                           have q21 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                             ⟨0, 4953, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q20
                                           let q23 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                           let q24 := Cash.Proof.leaf ⟨3, 0, 0⟩ q23
                                           let q25 := Cash.Proof.pre (Cash.L.Lg q24) 1 Cash.Proof.eps
                                           let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                                           let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
                                           let q28 := Cash.Proof.pre (Cash.L.Lg q27) 1 Cash.Proof.eps
                                           let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
                                           let q30 := Cash.Proof.node q26 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q29)
                                           have q31 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q23) rfl
                                           let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                                           have q33 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q32
                                           have q34 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q35 := @Cash.Proof.cLeaf ℝ q5 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q36 := Cash.Proof.both _ _ _ _ _ _ _ q34 q35 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q37 := Cash.Proof.left1 _ _ _ _ _ q36 (@Cash.Proof.azr ℝ q5 q26)
                                           have q38 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q7 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q27) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q24) q31 q33 q37
                                           have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q23) rfl
                                           let q42 := Cash.Proof.pre k.r⁻¹ 1 Cash.Proof.eps
                                           have q43 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 k.r))
                                           let q49 := Cash.Proof.pre k.r 1 Cash.Proof.eps
                                           have q50 := @Cash.Proof.cLeaf ℝ q5 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 k.r) q50
                                           have q52 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q49)
                                           have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q51 q52
                                           have q55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q56 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q49)
                                           have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 k.r) q55 q56
                                           have q58 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q57 (And.left (spread k))
                                           have q60 := fun (q48 : k.r ≤ 0) => have q54 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q53 q48 :); have q59 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q54) (Cash.L.negD _ _ 1 q50
                                             (Cash.L.packD _ _ q58)) :); (Cash.L.botD _ q59 :)
                                           have q61 := fun (q41 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q42) 6) => have q47 := (fun (q44 : 0 < k.r⁻¹) => have q45 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                             (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q44 :);
                                             have q46 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q45) q41 :); (Cash.L.botD _ q46 :) :); (Or.elim (And.left q43) q47 q60 :)
                                           let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 q42)
                                           have q64 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 3) (@Cash.Proof.normAtom ℝ q5 q3) q31
                                           have q65 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q42)
                                           have q66 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q65 rfl
                                           have q67 := Cash.Proof.normMul _ _ _ _ _ q64 (@Cash.Proof.normAtom ℝ q5 (k.r⁻¹)) q66
                                           have q68 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (3 * q3) k.r) q67
                                           have q69 := Cash.L.linkGiven _ _ _ q68 (@Cash.Proof.normAtom ℝ q5 q4)
                                           let q70 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                           have q71 := @Cash.Proof.cLeaf ℝ q5 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q71
                                           let q73 := Cash.Proof.leaf ⟨0, 1, 0⟩ q70
                                           have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q72 (@Cash.Proof.azl ℝ q5 q73)
                                           have q76 := @Cash.Proof.cLeaf ℝ q5 q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q81 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q82 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q81 (@Cash.Proof.azr ℝ q5 q27)
                                           have q83 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q82 (@Cash.Rules.natNonneg ℝ q5 k.base.L)
                                           have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
                                           have q86 := fun (q80 : Cash.L.D q63 2) => Cash.L.Product.conflict _ _ _ q84 5 _ _ (Cash.L.packD _ _ q83) (Cash.L.refute _ _ q61) q80 (@Eq.refl Bool true)
                                           have q94 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                           have q95 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                           have q96 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q97 := Cash.L.log2Lower _ _ q6 (Cash.Proof.left0 _ _ _ _ _ q95 q96)
                                           have q98 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q99 := Cash.Proof.both _ _ _ _ _ _ _ q95 q98 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q100 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q17 rfl
                                           have q102 := Cash.Proof.mulL _ _ _ _ _ _ q100 q101 (@Cash.Proof.aj ℝ _ _ _)
                                           have q103 := Cash.L.posScaleD _ _ _ 2 q94 q102 (Cash.L.negD _ _ 1 q99 (Cash.L.packD _ _ q97))
                                           have q104 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q105 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                           have q106 := Cash.Proof.both _ _ _ _ _ _ _ q104 q105 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q107 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q106 q103)
                                           have q108 := @Cash.Proof.hpos ℝ q5 (⟨111650075069762682717, 0, 156249999999⟩) rfl
                                           have q109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨111650075069762682717, 0, 156249999999⟩) (⟨0, 111650075069762682717, 156249999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q110 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨111650075069762682717, 0, 156249999999⟩) (⟨3221540194963, 0, 3124⟩) q17 rfl
                                           have q111 := Cash.Proof.mulL _ _ _ _ _ _ q109 q110 (@Cash.Proof.aj ℝ _ _ _)
                                           have q112 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                           have q113 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q114 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                           have q115 := Cash.L.log2Upper _ _ q6 (Cash.Proof.left1 _ _ _ _ _ q113 q114)
                                           have q116 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q17 rfl
                                           have q118 := Cash.Proof.mulL _ _ _ _ _ _ q116 q117 (@Cash.Proof.aj ℝ _ _ _)
                                           have q119 := Cash.L.posScaleD _ _ _ 1 q112 q118 (Cash.L.packD _ _ q115)
                                           have q120 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q119
                                           have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨111650075069762682717, 0, 156249999999⟩) (⟨111650075069762682717, 0, 156249999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨111650075069762682717, 0, 156249999999⟩) (⟨0, 3221540148486, 3124⟩) q17 rfl
                                           have q123 := Cash.Proof.mulL _ _ _ _ _ _ q121 q122 (@Cash.Proof.aj ℝ _ _ _)
                                           have q124 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 111650075069762682717, 156249999999⟩) (⟨111650075069762682717, 0, 156249999999⟩) rfl
                                           have q125 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3221540194963, 0, 3124⟩) (⟨0, 3221540148486, 3124⟩)
                                             (⟨46477, 0, 3124⟩) rfl
                                           have q126 := Cash.Proof.both _ _ _ _ _ _ _ q124 q125 (@Cash.Proof.azl ℝ _ _)
                                           have q127 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q107 q108 q111) (Cash.Proof.hmul _ _ _ _ _ q120 q108 q123) q126
                                           let q128 := Cash.Proof.pre (log k.r) 1 Cash.Proof.eps
                                           have q129 := @Cash.Proof.cLeaf ℝ q5 q128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q130 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log k.r)) q129
                                           let q131 := Cash.Proof.pre (log k.r⁻¹) 1 Cash.Proof.eps
                                           have q132 := @Cash.Proof.cLeaf ℝ q5 q131 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q133 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log k.r⁻¹)) q132
                                           let q134 := Cash.Proof.leaf ⟨0, 1, 0⟩ q128
                                           let q135 := Cash.Proof.leaf ⟨0, 1, 0⟩ q131
                                           have q136 := Cash.Proof.normSub _ _ _ _ _ q130 q133 (@Cash.Proof.aj ℝ q5 q134 q135)
                                           have q137 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q136 (And.right (And.right (Cash.L.Rules.inv k.r)))
                                           have q138 := @Cash.Proof.cLeaf ℝ q5 q128 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q139 := @Cash.Proof.cLeaf ℝ q5 q131 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q140 := Cash.Proof.both _ _ _ _ _ _ _ q138 q139 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           let q141 := Cash.Proof.leaf ⟨1, 0, 0⟩ q128
                                           let q142 := Cash.Proof.leaf ⟨1, 0, 0⟩ q131
                                           have q143 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q141 q142) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q140 (Cash.L.packD _ _ q137))
                                           have q144 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)
                                           have q145 := Cash.Proof.mLeaf _ _ _ (⟨232192, 0, 0⟩) (⟨1, 0, 0⟩) (⟨232192, 0, 0⟩) q8 rfl
                                           have q146 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q147 := Cash.Proof.mLeaf _ _ _ (⟨25000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨25000, 0, 0⟩) q146 rfl
                                           have q148 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 232192, 0⟩) (⟨232192, 0, 0⟩) rfl
                                           have q149 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨25000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q150 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q6 q144 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨625, 0, 0⟩) rfl) q145 q147 (Cash.Proof.left1 _ _ _ _ _ q148 q149)
                                             (@Eq.refl Bool true)
                                           have q151 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q152 := Cash.Proof.mLeaf _ _ _ (⟨25000, 0, 0⟩) (⟨1, 0, 24999⟩) (⟨1, 0, 0⟩) q151 rfl
                                           have q153 := Cash.Proof.mLeaf _ _ _ (⟨0, 232192, 0⟩) (⟨1, 0, 24999⟩) (⟨0, 29024, 3124⟩) q17 rfl
                                           have q154 := Cash.Proof.mulL _ _ _ _ _ _ q152 q153 (@Cash.Proof.aj ℝ _ _ _)
                                           have q155 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 24999⟩) rfl) q154 (Cash.L.packD _ _ q150)
                                           have q156 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                             ⟨0, 29024, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q155
                                           have q157 := Cash.Proof.hadd _ _ _ _ _ q143 q156 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ q141 q142 _ _ _ (@Cash.Proof.ajs ℝ _ q141 _) (@Cash.Proof.aj ℝ _ _ q142))
                                             (@Cash.Proof.aj ℝ _ _ _))
                                           have q158 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨46477, 0, 3124⟩) (⟨0, 29024, 3124⟩) (⟨17453, 0, 3124⟩) rfl
                                           have q159 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨17453, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q141
                                           let q160 := Cash.Proof.node (Cash.Proof.leaf ⟨17453, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q141
                                           have q161 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q158 q159) (@Cash.Proof.aj ℝ q5 q160 q142)
                                           let q162 := Cash.Proof.node q160 q142
                                           have q163 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q162
                                           have q164 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q127 q157 (Cash.Proof.right1 _ _ _ _ _ q161 q163)
                                           have q165 := @Cash.Proof.aj ℝ q5 q29 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           let q166 := Cash.Proof.node q29 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q167 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q166
                                           let q168 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q166
                                           have q169 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q165 q167) (@Cash.Proof.aj ℝ q5 q26 q168)
                                           have q170 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q26 q168) q162
                                           let q173 := Cash.Proof.pre (Wing.p k.base) 1 Cash.Proof.eps
                                           let q174 := Cash.Proof.leaf ⟨1, 0, 0⟩ q173
                                           let q175 := Cash.Proof.pre (Cash.L.Lg q174) 1 Cash.Proof.eps
                                           let q176 := Cash.Proof.leaf ⟨1, 0, 0⟩ q175
                                           have q177 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q178 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q174 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q174 q177 (@Cash.Proof.azl ℝ q5 q174)
                                           have q179 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Wing.p k.base)) q55 (@Cash.Proof.azr ℝ q5 q174)
                                           have q180 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q179 (And.left (Protocols.price k.base))
                                           have q181 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                           have q182 := @Cash.Proof.cLeaf ℝ q5 q173 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q183 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Wing.p k.base)) q182
                                           have q184 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q173)
                                           have q185 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q183 q184
                                           have q186 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q185 (And.right (And.right (spread k)))
                                           have q187 := @Cash.Proof.cLeaf ℝ q5 q173 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q188 := Cash.Proof.both _ _ _ _ _ _ _ q104 q187 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q190 := fun (q172 : Cash.L.D q176 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q174) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q178
                                             (@Cash.Proof.azr ℝ q5 q176) 1 _ 6 _ (Cash.L.packD _ _ q180) q181 (Cash.L.negD _ _ 5 q188 (Cash.L.packD _ _ q186)) q172 (@Eq.refl Bool true)
                                           have q191 := @Cash.Proof.cLeaf ℝ q5 q175 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           let q192 := Cash.Proof.leaf ⟨0, 1, 0⟩ q175
                                           have q193 := @Cash.L.unpackD ℝ q5 q192 Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q191 (Cash.L.refute _ _ q190))
                                           have q195 := Cash.Proof.left0 _ _ _ _ _ q177 (@Cash.Proof.azl ℝ q5 q27)
                                           have q196 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                                           let q198 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
                                           have q200 := @Cash.Proof.cLeaf ℝ q5 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q201 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q200
                                           have q202 := @Cash.Proof.normSub ℝ _ 0 q3 Cash.Proof.z q198 q198 (@Cash.Proof.normZero ℝ q5) q201 (@Cash.Proof.azl ℝ q5 q198)
                                           have q208 := @Cash.Proof.cLeaf ℝ q5 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q209 := Cash.Proof.both _ _ _ _ _ _ _ q104 q208 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           let q219 := Cash.Proof.leaf ⟨1, 0, 9999⟩ q173
                                           let q220 := Cash.Proof.pre (Cash.L.Lg q219) 1 Cash.Proof.eps
                                           let q221 := Cash.Proof.leaf ⟨0, 1, 0⟩ q220
                                           have q222 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 k.r) (@Cash.Proof.normAtom ℝ q5 (log k.r))
                                           have q223 := @Cash.Proof.cLeaf ℝ q5 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q224 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q49) q219 (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) Cash.Proof.z q219 q223 (@Cash.Proof.azl ℝ q5 q219)
                                           have q225 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 9999⟩) (@Cash.Proof.epsR ℝ q5 q173) rfl
                                           have q226 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 9999⟩) rfl) q225 (@Cash.L.topD ℝ q5 q174)
                                           have q227 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                           have q228 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q229 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 10000) q228
                                           have q230 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Wing.p k.base)) q229 q225
                                           have q231 := @Eq.trans ℝ (Wing.p k.base / 10000) (Wing.p k.base * 10000⁻¹) q219 (@Cash.Rules.div_rule ℝ q5 (Wing.p k.base) 10000) q230
                                           have q232 := @Cash.Proof.ajs ℝ q5 q219 (Cash.Proof.leaf ⟨0, 1, 0⟩ q49)
                                           have q233 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q231 q51 q232) (And.left (And.right (spread k)))
                                           have q234 := @Cash.Proof.cLeaf ℝ q5 q173 (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) rfl
                                           have q235 := Cash.Proof.both _ _ _ _ _ _ _ q223 q234 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q236 := @Cash.Proof.cLeaf ℝ q5 q173 (⟨0, 1, 9999⟩) (⟨1, 0, 9999⟩) rfl
                                           have q237 := Cash.Proof.both _ _ _ _ _ _ _ q50 q236 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q238 := Cash.L.negD _ _ 6 q237 (Cash.L.negD _ _ 5 q235 (Cash.L.packD _ _ q233))
                                           let q239 := Cash.Proof.leaf ⟨1, 0, 0⟩ q220
                                           have q240 := Cash.Proof.left0 _ _ _ _ _ q138 (@Cash.Proof.azl ℝ q5 q239)
                                           have q241 := @Cash.Proof.cLeaf ℝ q5 q220 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q242 := Cash.Proof.both _ _ _ _ _ _ _ q129 q241 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q245 := fun (q218 : Cash.L.D (Cash.Proof.node q141 q221) 1) => have q243 := (@Cash.L.negD ℝ _ (Cash.Proof.node q141 q221) (Cash.Proof.node q134 q239) 1 q242 q218 :);
                                             (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q219) q222 q224 q240 _ 1 5 2 q226 (Cash.L.packD _ _ q58) q238 q243 (@Eq.refl Bool true) :)
                                           have q246 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q134 q239) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q242 (Cash.L.refute _ _ q245))
                                           let q248 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩
                                             (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q192 q239))
                                           have q249 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨625, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q250 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q251 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                           have q252 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q253 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q254 := Cash.L.assemble _ _ _ _ _ _ q6 q6 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q252 q253
                                           have q255 := Cash.L.assemble _ _ _ _ _ _ q254 q254 (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q250 q251
                                           have q256 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                             (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q257 := Cash.L.assemble _ _ _ _ _ _ q255 q144 (@Cash.Proof.hpos ℝ q5 (⟨16, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨625, 0, 0⟩) rfl) q249 q256
                                           have q258 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9999⟩) (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q259 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q260 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                           have q261 := Cash.Proof.both _ _ _ _ _ _ _ q259 q260 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q262 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q257 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 9999⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨10000, 0, 0⟩) rfl) q258 q261
                                           have q263 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q264 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                           have q265 := @Cash.Proof.cLeaf ℝ q5 q175 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q266 := Cash.Proof.left0 _ _ _ _ _ q265 (@Cash.Proof.azl ℝ q5 q239)
                                           have q267 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q192 q239) (Cash.Proof.leaf
                                             ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q176 Cash.Proof.z q239 q239 q264 q266 (@Cash.Proof.azl ℝ q5 q239)
                                           have q268 := Cash.Proof.both _ _ _ _ _ _ _ q263 q267 (@Cash.Proof.azl ℝ q5 q239)
                                           have q269 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q174) q262 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q219) q225 (@Cash.Proof.right1 ℝ _ _ _ q176 _ _
                                             (@Cash.Proof.ajs ℝ _ q176 _) (@Cash.Proof.aj ℝ _ _ _)) q268
                                           have q270 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 9999⟩) rfl) q225 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q180))
                                           have q271 := fun (q247 : Cash.L.D q248 3) => Cash.L.orClash _ _ _ _ q269 q270 q247
                                           have q272 := @Cash.L.unpackD ℝ q5 q248 Cash.Proof.Kind.eq (Cash.L.refute _ _ q271)
                                           have q273 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q151 rfl
                                           have q274 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) q17 rfl
                                           have q275 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q175) rfl
                                           have q276 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q220) rfl
                                           have q277 := Cash.Proof.mulL _ _ _ _ _ _ q275 q276 (@Cash.Proof.aj ℝ q5 q176 q221)
                                           have q278 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q176 q221)
                                           have q279 := Cash.Proof.mulL _ _ _ _ _ _ q273 (Cash.Proof.mulL _ _ _ _ _ _ q274 q277 q278) (@Cash.Proof.aj ℝ _ _ _)
                                           have q280 := @Cash.Proof.cLeaf ℝ q5 q220 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q281 := Cash.Proof.right1 _ _ _ _ _ q280 (@Cash.Proof.azr ℝ q5 q176)
                                           have q282 := @Cash.Proof.ajs ℝ q5 q134 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           let q283 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q134
                                           have q284 := Cash.Proof.both _ _ _ _ _ _ _ q282 q281 (@Cash.Proof.aj ℝ q5 q283 q176)
                                           have q285 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q283 q176)
                                           have q286 := Cash.Proof.hadd _ _ _ _ _ q246 (Cash.Proof.heqMul _ _ _ q272 q279) (Cash.Proof.right1 _ _ _ _ _ q284 q285)
                                           let q288 := Cash.Proof.node q26 (Cash.Proof.node q142 q73)
                                           have q289 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 k.r) (@Cash.Proof.normAtom ℝ q5 k.r) (@Cash.Proof.normAtom ℝ q5 (k.r⁻¹))) (@Cash.Proof.normAtom ℝ q5
                                             (log k.r⁻¹))
                                           have q290 := @Cash.Proof.cLeaf ℝ q5 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           let q291 := Cash.Proof.leaf ⟨1, 0, 0⟩ q70
                                           have q292 := Cash.Proof.left0 _ _ _ _ _ q139 (@Cash.Proof.azl ℝ q5 q291)
                                           have q293 := Cash.Proof.both _ _ _ _ _ _ _ q290 q292 (@Cash.Proof.azl ℝ q5 q291)
                                           have q294 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q24) q289 q69 q66 (@Cash.Proof.aj ℝ q5 q26 q142) q293
                                           have q298 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q25) (@Eq.refl Bool true)
                                           have q299 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q131) rfl
                                           have q300 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q70) rfl
                                           have q301 := Cash.Proof.mulL _ _ _ _ _ _ q299 q300 (@Cash.Proof.aj ℝ q5 q135 q291)
                                           let q302 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
                                           have q303 := @Cash.Proof.aj ℝ q5 q302 (Cash.Proof.node q135 q291)
                                           have q305 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q302
                                           let q306 := Cash.Proof.node q176 q135
                                           have q307 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q176 q135) (@Cash.Proof.aj ℝ q5 q306 q291)
                                           let q308 := Cash.Proof.node q306 q291
                                           have q309 := Cash.Proof.left1 _ _ _ _ _ q307 (@Cash.Proof.aj ℝ q5 q283 q308)
                                           let q310 := Cash.Proof.node q302 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q311 := @Cash.Proof.aj ℝ q5 q310 (Cash.Proof.node q283 q308)
                                           have q314 := @Cash.Proof.left1 ℝ _ q306 q291 q73 Cash.Proof.z q306 q71 (@Cash.Proof.azr ℝ q5 q306)
                                           have q315 := @Cash.Proof.left1 ℝ _ q283 q308 q73 q306 (Cash.Proof.node q283 q306) q314 (@Cash.Proof.aj ℝ q5 q283 q306)
                                           have q316 := @Cash.Proof.aj ℝ q5 q310 (Cash.Proof.node q283 q306)
                                           have q318 := @Cash.Proof.aj ℝ q5 q32 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           let q319 := Cash.Proof.node q32 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q320 := Cash.Proof.right1 _ _ _ _ _ q318 (@Cash.Proof.aj ℝ q5 q302 q319)
                                           have q321 := @Cash.Proof.right0 ℝ _ q176 q135 q192 Cash.Proof.z q135 q265 (@Cash.Proof.azl ℝ q5 q135)
                                           have q322 := @Cash.Proof.right1 ℝ _ q283 q306 q192 q135 (Cash.Proof.node q283 q135) q321 (@Cash.Proof.aj ℝ q5 q283 q135)
                                           have q323 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q302 q319) (Cash.Proof.node q283 q135)
                                           have q325 := @Cash.Proof.cLeaf ℝ q5 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q326 := Cash.Proof.both _ _ _ _ _ _ _ q35 q263 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q327 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q328 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q329 := Cash.Proof.both _ _ _ _ _ _ _ q325 (Cash.Proof.left1 _ _ _ _ _ q326 q327) q328
                                           have q330 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨17453, 0, 3124⟩) (⟨0, 4, 0⟩) (⟨4953, 0, 3124⟩) rfl
                                           have q331 := Cash.Proof.both _ _ _ _ _ _ _ q330 q129 (@Cash.Proof.azr ℝ _ _)
                                           have q332 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨4953, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q333 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4953, 0, 3124⟩
                                             (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q334 := Cash.Proof.both _ _ _ _ _ _ _ q329 (Cash.Proof.both _ _ _ _ _ _ _ q331 q132 q332) q333
                                           have q337 := fun (q1 : ¬0 ≤ q4) => have q75 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q74 (Cash.Proof.negLE _ _ _ q1) :); have q77 := (Cash.L.weaken _ 2 3 rfl (Cash.L.negD _ _ 1 q76
                                             (Cash.L.packD _ _ q75)) :); have q79 := (fun (q62 : Cash.L.D q63 4) => Cash.L.atZero _ _ q69 (@Cash.L.posScaleD ℝ _ q63 _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl)
                                             (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsR ℝ _ _) (@Eq.refl Bool true)) q62) q77 :); have q87 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q79) (Cash.L.refute _ _ q86) :);
                                             have q89 := (fun (q40 : Cash.L.D q27 6) => Cash.L.Product.conflict _ _ _ q84 _ _ _ q40 (Cash.L.refute _ _ q61) q87 (@Eq.refl Bool true) :); have q90 := (@Cash.L.weaken ℝ _ q27 1 3 rfl
                                             (Cash.L.refute _ _ q89) :); have q91 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q39 q90 :); have q92 := (fun (q22 : Cash.L.D q30 3) =>
                                             Cash.L.orClash _ _ _ _ q38 q91 q22 :); have q93 := (@Cash.L.unpackD ℝ q5 q30 Cash.Proof.Kind.eq (Cash.L.refute _ _ q92) :); have q171 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q93 q164
                                             (Cash.Proof.right0 _ _ _ _ _ q169 q170) :); have q205 := (fun (q199 : q3 = 0) => have q203 := (@Cash.Proof.certify ℝ _ Cash.Proof.Kind.eq q3 0 q198 q202 q199 :);
                                             have q204 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q203) (Cash.L.negD _ _ _ q200 q90) :); (Cash.L.botD _ q204 :) :); have q213 := (fun (q197 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf
                                             ⟨1, 0, 0⟩ Cash.Proof.eps) q198) 1) => have q210 := (@Cash.L.negD ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q198) (Cash.Proof.node (Cash.Proof.leaf
                                             ⟨0, 1, 0⟩ Cash.Proof.eps) q27) 1 q209 q197 :); have q212 := (fun (q206 : 1 ≤ q3) => have q207 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ q27 _ _
                                             (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q104) (@Cash.Proof.ajs ℝ _ q27 _)) q206 :); have q211 := (Cash.L.intersect _ 5 2
                                             (Cash.L.packD _ _ q207) q210 :); (Cash.L.botD _ q211 :) :); (Or.elim (Cash.L.Rules.natGap k.base.L) q205 q212 :) :); have q215 := (fun (q194 : Cash.L.D q32 2) =>
                                             Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q27) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q195 (@Cash.Proof.azr ℝ q5 q32) _ 1 5 _
                                             (@Cash.L.topD ℝ q5 q27) q196 (Cash.L.negD _ _ _ q209 (Cash.L.refute _ _ q213)) q194 rfl :); have q216 := (@Cash.L.unpackD ℝ q5 q32 Cash.Proof.Kind.ge (Cash.L.refute _ _ q215) :);
                                             have q217 := (Cash.Proof.hadd _ _ _ _ _ q193 q216 (@Cash.Proof.ajs ℝ q5 q192 q32) :); have q296 := (fun (q287 : Cash.L.D q288 3) => Cash.L.orClash _ _ _ _ q294 (@Cash.L.posScaleD ℝ _ q63 _ _ 3
                                             (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsR ℝ _ _) (@Eq.refl Bool true)) (@Cash.L.weaken ℝ _ q63 1 3 (@Eq.refl Bool true) q87))
                                             (@Cash.L.negD ℝ _ q288 _ 3 (@Cash.Proof.both ℝ _ q26 _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q25 _ _ (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ q142 q73 q135 q291 _ _ _ q132 q76
                                             (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q287) :); have q297 := (@Cash.L.unpackD ℝ q5 q288 Cash.Proof.Kind.eq (Cash.L.refute _ _ q296) :);
                                             have q304 := (Cash.Proof.heqMul _ _ _ q297 (Cash.Proof.mulL _ _ _ _ _ _ q298 q301 q303) :); have q312 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q286 q304
                                             (Cash.Proof.both _ _ _ _ _ _ _ q305 q309 q311) :); have q313 := (Cash.L.negD _ _ 2 q71 (Cash.L.negD _ _ 1 q76 (Cash.L.packD _ _ q75)) :);
                                             have q317 := (@Cash.Proof.hadd ℝ _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt (Cash.Proof.node q310 (Cash.Proof.node q283 q308)) q73 (Cash.Proof.node q310 (Cash.Proof.node q283 q306)) q312
                                             (@Cash.L.unpackD ℝ q5 q73 Cash.Proof.Kind.gt q313) (Cash.Proof.left1 _ _ _ _ _ q315 q316) :); have q324 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q217 q317
                                             (Cash.Proof.both _ _ _ _ _ _ _ q320 q322 q323) :); have q335 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q171 q324 q334 :);
                                             have q336 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q335 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _
                                             (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q336 :)
                                           exact Classical.byContradiction q337)
  unfold lag; (set_option backward.isDefEq.respectTransparency false in
               rename_i qi1 qi2
               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
               have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
               have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
               have q8 := fun (q1 : ¬12 * log (3 / Wing.p k.base) ≤ (3 * D + rdLog K + 20) * log (3 * Nat.cast k.base.L / k.r)) => have q5 : (0 : ℝ) ≤ (rdLog K) := ((@rdLog_nonneg _ _ qi2) :);
                 have q6 : (((3 * D + rdLog K + 20) * log (3 * Nat.cast k.base.L / k.r)) : ℝ) < (12 * log (3 / Wing.p k.base)) := ((not_le.mp q1) :);
                 (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < (11 / 8)) (by norm_num : (0 : ℝ) < 1)) (mul_nonneg
                                    (by norm_num : (0 : ℝ) ≤ (1 / 8)) (sub_nonneg.mpr q5))) (mul_nonneg (by norm_num : (0 : ℝ) ≤ (3 / 8)) (sub_nonneg.mpr d)))) (sub_nonneg.mpr j)) + (1 / 8) * q6 + (3 / 2) * i : (0 : ℝ) < 0) :)
               exact Classical.byContradiction q8)

theorem widening (lo : 0 ≤ u) (mid : u < v) (hi : v ≤ 2) :
    Gap (k.wing u) (k.wing v) (k.r*(v-u)) := by
  obtain ⟨l,r⟩ := k.gap lo mid.le hi
  exact ⟨rfl,rfl,rfl,by (set_option backward.isDefEq.respectTransparency false in
                         let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                         have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre u 1 Cash.Proof.eps)
                         have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL k.r _ _ _ 1 q3) rfl
                         have q5 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre v 1 Cash.Proof.eps)
                         have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL k.r _ _ _ 1 q5) rfl
                         have q7 := Cash.Proof.mulR _ _ _ _ _ _ q4 q6 (@Cash.Proof.ajs ℝ _ _ _)
                         have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q9 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k.r 1 Cash.Proof.eps))
                         have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 k.r) q8 q9
                         have q11 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q10 (And.left (spread k))
                         have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre v 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 u) q15
                         have q17 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps))
                         have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 v) q16 q17
                         have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 mid
                         have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL k.r _ _ _ 1 q3) rfl
                         have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL k.r _ _ _ 1 q5) rfl
                         have q22 := Cash.Proof.mulR _ _ _ _ _ _ q20 q21 (@Cash.Proof.ajs ℝ _ _ _)
                         have q23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 k.r) q18 q22
                         have q24 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre k.r 1 (Cash.Proof.pre v 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q25 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre k.r 1 (Cash.Proof.pre u 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q26 := Cash.Proof.both _ _ _ _ _ _ _ q24 q25 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q23 q26) (@Cash.Proof.azl ℝ _ _)
                         have q29 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre k.r 1 (Cash.Proof.pre v 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q30 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre k.r 1 (Cash.Proof.pre u 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q31 := Cash.Proof.both _ _ _ _ _ _ _ q29 q30 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q34 := fun (q1 : ¬0 < k.r * (v - u)) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (Cash.Proof.negLT _ _ _ q1) :); have q32 := (Cash.L.negD _ _ 6 q26 (Cash.L.negD _ _ 5 q31
                           (Cash.L.packD _ _ q28)) :); (Cash.L.Product.conflict _ _ _ q7 1 2 5 (Cash.L.packD _ _ q11) (Cash.L.negD _ _ 1 q14 (Cash.L.packD _ _ q19)) q32 rfl :)
                         exact Classical.byContradiction q34),by (set_option backward.isDefEq.respectTransparency false in
                                                                  have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                                                  have q10 := fun (q1 : ¬k.r * (v - u) ≤ 1) => have q2 : (0 : ℝ) < k.r := ((And.left (spread k)) :); have q3 : ((Wing.p k.base) : ℝ) ≤ 1 := ((And.right (And.right
                                                                    (spread k))) :); have q4 : (1 : ℝ) < (k.r * (v - u)) := ((not_le.mp q1) :); have q5 : (0 : ℝ) < k.r := ((And.left (spread k)) :); have q6 : (0 : ℝ) < k.r := ((And.left
                                                                    (spread k)) :); have q8 : (k.r : ℝ) ≤ (Wing.p k.base / 10000) := ((And.left (And.right (spread k))) :);
                                                                    (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (sub_pos.mpr q2)) (sub_nonneg.mpr lo)) + q3 + q4 + (mul_nonneg (le_of_lt (sub_pos.mpr q5))
                                                                                       (sub_nonneg.mpr hi)) + 9998 * q6 + 10000 * q8 : (0 : ℝ) < 0) :)
                                                                  exact Classical.byContradiction q10),l.le,r.le,
    by (set_option backward.isDefEq.respectTransparency false in
        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
        have q6 := fun (q1 : ¬Wing.p (wing k v) - Wing.p (wing k u) ≤ 8 * (k.r * (v - u))) => have q3 : ((Wing.p (wing k v) - Wing.p (wing k u)) : ℝ) ≤ (8 * k.r * (v - u)) := ((And.right (increase k lo (LT.lt.le mid) hi)) :);
          have q4 : ((8 * (k.r * (v - u))) : ℝ) < (Wing.p (wing k v) - Wing.p (wing k u)) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + q4 : (0 : ℝ) < 0) :)
        exact Classical.byContradiction q6)⟩


theorem budget (d : 1 ≤ D) (lo : 0 ≤ u) (mid : u < v) (hi : v ≤ 2) :
    delay (k.wing u) D (k.r*(v-u)) + rdLog K + 20 ≤ k.lag K D * log (8/(v-u)) := by
  rw [delay,k.L,lag]
  have a : 1 ≤ log (8/(v-u)) := by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                    let q3 := v - u
                                    let q4 := log (8 / q3)
                                    let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                    let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps)
                                    let q8 := Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps
                                    let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                    have q10 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                    have q11 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q12 := Cash.Proof.left0 _ _ _ _ _ q11 (@Cash.Proof.azl ℝ q6 q7)
                                    let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps)
                                    have q15 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 u) q15
                                    have q17 := @Cash.Proof.aj ℝ q6 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps))
                                    have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 v) q16 q17
                                    have q19 := Cash.L.linkGiven _ _ _ q18 (@Cash.Proof.normAtom ℝ q6 (log q3))
                                    have q20 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre v 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q21 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                    have q23 := Cash.Proof.right0 _ _ _ _ _ q20 (@Cash.Proof.azl ℝ q6 q14)
                                    have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                    have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 u) q24 (@Cash.Proof.azr ℝ q6 q14)
                                    have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 lo
                                    have q27 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q28 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q14) 1 Cash.Proof.eps))
                                    have q29 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 mid
                                    have q30 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q31 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg q14) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                    let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)
                                    have q34 := @Cash.L.topD ℝ q6 (Cash.Proof.node q33 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q14) 1 Cash.Proof.eps)))
                                    have q36 := fun (q13 : Cash.L.D q7 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q14) (Cash.L.linkNeg _ _ _ q19 q22) q23
                                      (Cash.Proof.left0 _ _ _ _ _ q27 q28) 5 2 _ 7 (Cash.L.packD _ _ q26) (Cash.L.negD _ _ 1 q22 (Cash.L.packD _ _ q29)) q13 (Cash.L.negD _ _ _ q32 q34) (@Eq.refl Bool true)
                                    have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                    have q38 := @Cash.L.topD ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                    have q39 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q37 q38
                                    have q40 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q41 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre v 1 Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                    have q42 := Cash.Proof.both _ _ _ _ _ _ _ q40 q41 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                    have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ v _ _ _ (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.normNeg ℝ _ v q7 _ (@Cash.Proof.normAtom ℝ q6 v) q20)
                                      (@Cash.Proof.aj ℝ _ _ _)) hi
                                    have q44 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                    have q45 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre v 1 Cash.Proof.eps)
                                    have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q45 rfl
                                    have q47 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre v 1 Cash.Proof.eps))
                                    have q48 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q44 q46 q47) (Cash.L.packD _ _ q43)
                                    have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                    have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                                    have q51 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q7
                                    have q52 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q49 q50 q51) (Cash.L.negD _ _ _ q42 q48)
                                    have q54 := fun (q5 : Cash.L.D (Cash.Proof.node q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) 1) =>
                                      Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q7) q10 q12 (@Cash.Proof.left1 ℝ _ q9 _ _ _ q9 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q9)) _ _ _ _
                                      (Cash.L.refute _ _ q36) q39 q52 q5 rfl
                                    have q55 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q56 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q57 := Cash.Proof.both _ _ _ _ _ _ _ q55 q56 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                    have q58 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q57 (Cash.L.refute _ _ q54))
                                    have q59 := @Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
                                    have q60 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                    have q61 := Cash.L.log2Upper _ _ q10 (Cash.Proof.left1 _ _ _ _ _ q56 q60)
                                    have q62 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                    have q63 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                    have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q63 rfl
                                    have q65 := Cash.Proof.mulL _ _ _ _ _ _ q62 q64 (@Cash.Proof.aj ℝ _ _ _)
                                    have q66 := Cash.L.posScaleD _ _ _ 1 q59 q65 (Cash.L.packD _ _ q61)
                                    have q67 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q66
                                    have q68 := @Cash.Proof.hpos ℝ q6 (⟨669397125367121, 0, 24999999⟩) rfl
                                    have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨669397125367121, 0, 24999999⟩) (⟨669397125367121, 0, 24999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                    have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨669397125367121, 0, 24999999⟩) (⟨0, 38629436, 0⟩) q63 rfl
                                    have q71 := Cash.Proof.mulL _ _ _ _ _ _ q69 q70 (@Cash.Proof.aj ℝ _ _ _)
                                    let q73 := Cash.Proof.node q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps))
                                    have q74 := Cash.Proof.right1 _ _ _ _ _ q15 (@Cash.Proof.azr ℝ q6 q7)
                                    have q76 := fun (q72 : Cash.L.D q73 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q7) q19 q74 (@Cash.Proof.left1 ℝ _ q9 _ q33 _ q9 q27
                                      (@Cash.Proof.azr ℝ _ q9)) _ 1 5 _ (@Cash.L.topD ℝ q6 q7) (Cash.L.packD _ _ q29) (Cash.L.packD _ _ q26) q72 rfl
                                    have q77 := @Cash.L.unpackD ℝ q6 q73 Cash.Proof.Kind.ge (Cash.L.refute _ _ q76)
                                    let q78 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                    have q79 := @Cash.Proof.cLeaf ℝ q6 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q80 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q79
                                    have q81 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q78)
                                    have q82 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q80 q81
                                    have q85 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨669397125367121, 0, 24999999⟩) (⟨1, 0, 0⟩) (⟨669397150367121, 0, 24999999⟩) rfl
                                    have q86 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨669397150367121, 0, 24999999⟩ Cash.Proof.eps) q73
                                    have q87 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 38629436, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q78)
                                    have q88 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨669397150367121, 0, 24999999⟩ Cash.Proof.eps) q73) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 38629436, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                      (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q78))
                                    have q89 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q85 q86) q87 q88
                                    have q91 := @Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
                                    have q92 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                    have q93 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                    have q94 := Cash.L.log2Lower _ _ q10 (Cash.Proof.left0 _ _ _ _ _ q92 q93)
                                    have q95 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q96 := Cash.Proof.both _ _ _ _ _ _ _ q92 q95 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                    have q97 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                    have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q63 rfl
                                    have q99 := Cash.Proof.mulL _ _ _ _ _ _ q97 q98 (@Cash.Proof.aj ℝ _ _ _)
                                    have q100 := Cash.L.posScaleD _ _ _ 2 q91 q99 (Cash.L.negD _ _ 1 q96 (Cash.L.packD _ _ q94))
                                    have q101 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                    have q102 := Cash.Proof.both _ _ _ _ _ _ _ q40 q101 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                    have q103 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q102 q100)
                                    have q104 := @Cash.Proof.hpos ℝ q6 (⟨669397150367121, 0, 24999999⟩) rfl
                                    have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨669397150367121, 0, 24999999⟩) (⟨0, 669397150367121, 24999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                    have q106 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨669397150367121, 0, 24999999⟩) (⟨38629438, 0, 0⟩) q63 rfl
                                    have q107 := Cash.Proof.mulL _ _ _ _ _ _ q105 q106 (@Cash.Proof.aj ℝ _ _ _)
                                    have q108 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q3)) q30
                                    have q109 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q110 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q3⁻¹)) q109
                                    have q111 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps))
                                    have q112 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q108 q110 q111) (And.right (And.right (Cash.L.Rules.inv q3)))
                                    have q113 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q114 := Cash.Proof.both _ _ _ _ _ _ _ q27 q113 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                    let q115 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps)
                                    have q116 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q33 q115) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q114 (Cash.L.packD _ _ q112))
                                    let q118 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 2⟩ q78)
                                      (Cash.Proof.leaf ⟨1, 0, 2⟩ (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps)))
                                    let q119 := Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps
                                    have q120 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q119) rfl
                                    have q121 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 8) (@Cash.Proof.normAtom ℝ q6 (q3⁻¹)) q120
                                    have q122 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 8 q3) q121) (@Cash.Proof.normAtom ℝ q6 q4)
                                    have q123 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                    have q124 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                    have q125 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                    have q126 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q127 := Cash.L.assemble _ _ _ _ _ _ q10 q10 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q125 q126
                                    have q128 := Cash.L.assemble _ _ _ _ _ _ q127 q10 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q123 q124
                                    have q129 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q3 q3 _ _ q18 q18 (@Cash.Proof.normAtom ℝ q6 (q3⁻¹))) (@Cash.Proof.normAtom ℝ q6 (log q3⁻¹))
                                    have q130 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q115
                                    have q131 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                    have q132 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q78)
                                    have q133 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q78)
                                    have q134 := Cash.Proof.both _ _ _ _ _ _ _ q131 (Cash.Proof.left1 _ _ _ _ _ q113 q132) q133
                                    have q135 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q128 q129 q122 q120 q130 q134
                                    have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q119) rfl
                                    let q138 := Cash.Proof.leaf ⟨1, 0, 0⟩ q119
                                    have q139 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q3))
                                    have q141 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                    have q142 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (q3⁻¹)) q141 (@Cash.Proof.azr ℝ q6 q138)
                                    have q149 := fun (q146 : q3 ≤ 0) => have q147 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.normNeg ℝ _ q3 _ _ q18 q22)
                                      (@Cash.Proof.azl ℝ _ _)) q146 :); have q148 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q147) (Cash.L.negD _ _ 1 q22 (Cash.L.packD _ _ q29)) :); (Cash.L.botD _ q148 :)
                                    have q150 := fun (q137 : Cash.L.D q138 6) => have q145 := (fun (q140 : 0 < q3⁻¹) => have q143 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q142 q140 :); have q144 := (Cash.L.intersect _ 1 _
                                      (Cash.L.packD _ _ q143) q137 :); (Cash.L.botD _ q144 :) :); (Or.elim (And.left q139) q145 q149 :)
                                    have q151 := @Cash.L.weaken ℝ _ q138 1 3 rfl (Cash.L.refute _ _ q150)
                                    have q152 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl) q136 q151
                                    have q153 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) q63 rfl
                                    have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q78) rfl
                                    have q155 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps)
                                    have q156 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) q155 rfl
                                    have q157 := Cash.Proof.mulL _ _ _ _ _ _ q154 q156 (@Cash.Proof.aj ℝ _ _ _)
                                    have q158 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q78)
                                      (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps)))
                                    have q159 := @Cash.Proof.cLeaf ℝ q6 q78 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                    have q160 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
                                    have q161 := Cash.Proof.both _ _ _ _ _ _ _ q159 q160 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                    have q162 := Cash.Proof.both _ _ _ _ _ _ _ q95 q161 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                    have q164 := fun (q117 : Cash.L.D q118 3) => have q163 := (Cash.L.posScaleD _ _ _ 3 (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q153 q157 q158) (Cash.L.negD _ _ _ q162 q117) :);
                                      (Cash.L.orClash _ _ _ _ q135 q152 q163 :)
                                    have q165 := @Cash.L.unpackD ℝ q6 q118 Cash.Proof.Kind.eq (Cash.L.refute _ _ q164)
                                    have q166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 3, 0⟩) q63 rfl
                                    have q167 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨0, 3, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q78) rfl
                                    have q168 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) q155 rfl
                                    have q169 := Cash.Proof.mulL _ _ _ _ _ _ q167 q168 (@Cash.Proof.aj ℝ _ _ _)
                                    have q170 := Cash.Proof.heqMul _ _ _ q165 (Cash.Proof.mulL _ _ _ _ _ _ q166 q169 q158)
                                    have q171 := Cash.Proof.hadd _ _ _ _ _ q116 q170 (@Cash.Proof.left1 ℝ _ q33 q115 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q115 _ _ (@Cash.Proof.right1 ℝ _ _ _ q115 _ _ q109 q132) (@Cash.Proof.aj ℝ _ _ _))
                                      (@Cash.Proof.aj ℝ _ q33 _))
                                    have q172 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 669397150367121, 24999999⟩ Cash.Proof.eps) q33
                                    have q173 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨38629438, 0, 0⟩) (⟨0, 3, 0⟩) (⟨38629435, 0, 0⟩) rfl
                                    have q174 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨38629435, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q78)
                                    have q175 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 669397150367121, 24999999⟩ Cash.Proof.eps) q33) (Cash.Proof.node (Cash.Proof.leaf ⟨38629435, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                      (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q78))
                                    have q176 := Cash.Proof.both _ _ _ _ _ _ _ q172 (Cash.Proof.right0 _ _ _ _ _ q173 q174) q175
                                    have q177 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ q103 q104 q107) q171 q176
                                    have q178 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨669397150367121, 0, 24999999⟩) (⟨0, 669397150367121, 24999999⟩) rfl
                                    have q179 := Cash.Proof.both _ _ _ _ _ _ _ q178 (@Cash.Proof.left1 ℝ _ q9 _ q33 _ q9 q27 (@Cash.Proof.azr ℝ _ q9)) (@Cash.Proof.azl ℝ q6 q9)
                                    have q180 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 38629436, 0⟩) (⟨38629435, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q181 := @Cash.Proof.cLeaf ℝ q6 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q182 := Cash.Proof.both _ _ _ _ _ _ _ q180 q181 (@Cash.Proof.azr ℝ _ _)
                                    have q183 := @Cash.Proof.aj ℝ q6 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                    have q186 := fun (q1 : ¬1 ≤ q4) => have q83 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q82 (Cash.Proof.negLE _ _ _ q1) :); have q84 := (Cash.Proof.hadd _ _ _ _ _ q77 (Cash.L.unpackD _ _
                                      (Cash.L.packD _ _ q83)) (@Cash.Proof.right0 ℝ _ _ _ q73 _ _ (@Cash.Proof.ajs ℝ _ q73 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q90 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _
                                      (Cash.Proof.hmul _ _ _ _ _ q67 q68 q71) q84 q89 :); have q184 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q90 q177 (Cash.Proof.both _ _ _ _ _ _ _ q179 q182 q183) :);
                                      have q185 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q58 q184 (@Cash.Proof.both ℝ _ _ _ q9 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q8 _ _ (@Eq.refl Bool true)) q95 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :);
                                      (Cash.Proof.hfalse q185 :)
                                    exact Classical.byContradiction q186)
  have b : 1 ≤ log (3*k.base.L/k.r) := by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                           let q3 : ℝ := Nat.cast k.base.L
                                           let q4 := log (3 * q3 / k.r)
                                           let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                           let q6 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                           have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q7
                                           let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                           have q10 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q9
                                           have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q8 q10
                                           let q14 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                           let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                           let q16 := Cash.Proof.pre (Cash.L.Lg q15) 1 Cash.Proof.eps
                                           let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
                                           have q18 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q19 := Cash.Proof.left0 _ _ _ _ _ q18 (@Cash.Proof.azl ℝ q5 q15)
                                           have q20 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                                           let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                                           have q24 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q24
                                           have q26 := @Cash.Proof.normSub ℝ _ 0 q3 Cash.Proof.z q22 q22 (@Cash.Proof.normZero ℝ q5) q25 (@Cash.Proof.azl ℝ q5 q22)
                                           let q30 : ℝ := Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps
                                           let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
                                           have q32 := Cash.Proof.left0 _ _ _ _ _ q18 (@Cash.Proof.azl ℝ q5 q31)
                                           have q33 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q33
                                           have q35 := @Cash.Proof.ajs ℝ q5 q31 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                           have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast k.base.m)) q34 q35
                                           have q37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q36 (And.left (mL k.base))
                                           have q38 := @Cash.Proof.cLeaf ℝ q5 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q39 := Cash.Proof.both _ _ _ _ _ _ _ q18 q38 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q40 := @Cash.Proof.cLeaf ℝ q5 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q41 := Cash.Proof.both _ _ _ _ _ _ _ q33 q40 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q42 := Cash.L.negD _ _ 6 q41 (Cash.L.negD _ _ 5 q39 (Cash.L.packD _ _ q37))
                                           have q44 := fun (q29 : Cash.L.D q31 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q31) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q32
                                             (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q29 q20 q42 (@Cash.L.topD ℝ _ _) rfl
                                           have q45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ q15 _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normNeg ℝ _ _ q31 _ (@Cash.Proof.normAtom ℝ q5
                                             (Nat.cast k.base.m)) q38) (@Cash.Proof.aj ℝ _ q15 _)) (Lm k.base)
                                           have q46 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ q15 _ q22 q31 _ _ _ q24 q40 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (Cash.L.packD _ _ q45)
                                           have q47 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q48 := @Cash.Proof.left0 ℝ _ q22 q31 q15 Cash.Proof.z q31 q47 (@Cash.Proof.azl ℝ q5 q31)
                                           have q49 := @Cash.Proof.cLeaf ℝ q5 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q31) 1 Cash.Proof.eps)
                                           have q51 := Cash.Proof.left1 _ _ _ _ _ q49 (@Cash.Proof.azr ℝ q5 q50)
                                           let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
                                           have q54 := fun (q28 : Cash.L.D q15 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q31) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q15) q48 q51 _ _ 6 _
                                             (Cash.L.refute _ _ q44) q28 q46 (@Cash.L.topD ℝ q5 (Cash.Proof.node q50 q52)) (@Eq.refl Bool true)
                                           have q55 := @Cash.L.weaken ℝ _ q15 1 3 rfl (Cash.L.refute _ _ q54)
                                           have q57 := fun (q23 : q3 = 0) => have q27 := (@Cash.Proof.certify ℝ _ Cash.Proof.Kind.eq q3 0 q22 q26 q23 :); have q56 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q27)
                                             (Cash.L.negD _ _ _ q24 q55) :); (Cash.L.botD _ q56 :)
                                           have q62 := fun (q21 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q22) 1) => have q61 := (fun (q58 : 1 ≤ q3) => have q59 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _
                                             (@Cash.Proof.normSub ℝ _ q3 _ q15 _ _ (@Cash.Proof.normAtom ℝ q5 q3) q34 (@Cash.Proof.ajs ℝ _ q15 _)) q58 :); have q60 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q59) (@Cash.L.negD ℝ _ _ _ 1
                                             (@Cash.Proof.both ℝ _ _ q22 _ q15 _ _ _ q33 q47 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q21) :); (Cash.L.botD _ q60 :) :); (Or.elim (Cash.L.Rules.natGap k.base.L) q57 q61 :)
                                           have q63 := Cash.Proof.both _ _ _ _ _ _ _ q33 q47 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q65 := fun (q13 : Cash.L.D q17 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q15) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q19
                                             (@Cash.Proof.azr ℝ q5 q17) _ 1 5 _ (@Cash.L.topD ℝ q5 q15) q20 (Cash.L.negD _ _ _ q63 (Cash.L.refute _ _ q62)) q13 rfl
                                           have q66 := @Cash.L.unpackD ℝ q5 q17 Cash.Proof.Kind.ge (Cash.L.refute _ _ q65)
                                           have q67 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                           have q68 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                           have q69 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q70 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                           have q71 := Cash.L.log2Upper _ _ q68 (Cash.Proof.left1 _ _ _ _ _ q69 q70)
                                           have q72 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q73 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q73 rfl
                                           have q75 := Cash.Proof.mulL _ _ _ _ _ _ q72 q74 (@Cash.Proof.aj ℝ _ _ _)
                                           have q76 := Cash.L.posScaleD _ _ _ 1 q67 q75 (Cash.L.packD _ _ q71)
                                           have q77 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q76
                                           have q78 := @Cash.Proof.hpos ℝ q5 (⟨100819650226012682717, 0, 156249999999⟩) rfl
                                           have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100819650226012682717, 0, 156249999999⟩) (⟨100819650226012682717, 0, 156249999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨100819650226012682717, 0, 156249999999⟩) (⟨0, 2909040148486, 3124⟩) q73 rfl
                                           have q81 := Cash.Proof.mulL _ _ _ _ _ _ q79 q80 (@Cash.Proof.aj ℝ _ _ _)
                                           have q82 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q66 (Cash.Proof.hmul _ _ _ _ _ q77 q78 q81) (@Cash.Proof.right0 ℝ _ _ _ q17 _ _ (@Cash.Proof.ajs ℝ _ q17 _) (@Cash.Proof.aj ℝ _ _ _))
                                           have q83 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
                                           have q84 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q85 := Cash.Proof.mLeaf _ _ _ (⟨198120, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198120, 0, 0⟩) q84 rfl
                                           have q86 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q87 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q86 rfl
                                           have q88 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 198120, 0⟩) (⟨198120, 0, 0⟩) rfl
                                           have q89 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨125000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q90 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q68 q83 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q85 q87 (Cash.Proof.left1 _ _ _ _ _ q88 q89) (@Eq.refl Bool true)
                                           have q91 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q92 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 124999⟩) (⟨1, 0, 0⟩) q91 rfl
                                           have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 198120, 0⟩) (⟨1, 0, 124999⟩) (⟨0, 4953, 3124⟩) q73 rfl
                                           have q94 := Cash.Proof.mulL _ _ _ _ _ _ q92 q93 (@Cash.Proof.aj ℝ _ _ _)
                                           have q95 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 124999⟩) rfl) q94 (Cash.L.packD _ _ q90)
                                           have q96 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                             ⟨0, 4953, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q95
                                           let q98 := Cash.Proof.leaf ⟨3, 0, 0⟩ q14
                                           let q99 := Cash.Proof.pre (Cash.L.Lg q98) 1 Cash.Proof.eps
                                           let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ q99
                                           let q101 := Cash.Proof.node q100 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q52)
                                           have q102 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q14) rfl
                                           have q103 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q17
                                           have q104 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q105 := Cash.Proof.both _ _ _ _ _ _ _ q104 q49 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q106 := Cash.Proof.left1 _ _ _ _ _ q105 (@Cash.Proof.azr ℝ q5 q100)
                                           have q107 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q83 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q15) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q98) q102 q103 q106
                                           have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q14) rfl
                                           have q109 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q108 q55
                                           have q110 := fun (q97 : Cash.L.D q101 3) => Cash.L.orClash _ _ _ _ q107 q109 q97
                                           have q111 := @Cash.L.unpackD ℝ q5 q101 Cash.Proof.Kind.eq (Cash.L.refute _ _ q110)
                                           have q112 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)
                                           have q113 := Cash.Proof.mLeaf _ _ _ (⟨232192, 0, 0⟩) (⟨1, 0, 0⟩) (⟨232192, 0, 0⟩) q84 rfl
                                           have q114 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q115 := Cash.Proof.mLeaf _ _ _ (⟨25000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨25000, 0, 0⟩) q114 rfl
                                           have q116 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 232192, 0⟩) (⟨232192, 0, 0⟩) rfl
                                           have q117 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨25000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q118 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q68 q112 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨625, 0, 0⟩) rfl) q113 q115 (Cash.Proof.left1 _ _ _ _ _ q116 q117)
                                             (@Eq.refl Bool true)
                                           have q119 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q120 := Cash.Proof.mLeaf _ _ _ (⟨25000, 0, 0⟩) (⟨1, 0, 24999⟩) (⟨1, 0, 0⟩) q119 rfl
                                           have q121 := Cash.Proof.mLeaf _ _ _ (⟨0, 232192, 0⟩) (⟨1, 0, 24999⟩) (⟨0, 29024, 3124⟩) q73 rfl
                                           have q122 := Cash.Proof.mulL _ _ _ _ _ _ q120 q121 (@Cash.Proof.aj ℝ _ _ _)
                                           have q123 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 24999⟩) rfl) q122 (Cash.L.packD _ _ q118)
                                           have q124 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                             ⟨0, 29024, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q123
                                           have q125 := @Cash.Proof.aj ℝ q5 q52 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           let q126 := Cash.Proof.node q52 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q127 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q126
                                           let q128 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q126
                                           have q129 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q125 q127) (@Cash.Proof.aj ℝ q5 q100 q128)
                                           have q130 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q100 q128) (Cash.Proof.leaf ⟨0, 29024, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q131 := Cash.Proof.hadd _ _ _ _ _ q111 q124 (Cash.Proof.right0 _ _ _ _ _ q129 q130)
                                           have q132 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4953, 3124⟩) (⟨0, 29024, 3124⟩) (⟨0, 33977, 3124⟩) rfl
                                           have q133 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q134 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q126 (Cash.Proof.leaf ⟨1, 0, 0⟩
                                             (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q126 q133 (@Cash.Proof.azl ℝ q5 q126)
                                           have q135 := Cash.Proof.right1 _ _ _ _ _ q134 (@Cash.Proof.aj ℝ q5 q100 q126)
                                           have q136 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q100 q126) (Cash.Proof.leaf ⟨0, 33977, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q137 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q96 q131 (Cash.Proof.both _ _ _ _ _ _ _ q135 q132 q136)
                                           have q138 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2909040148486, 3124⟩) (⟨0, 33977, 3124⟩)
                                             (⟨0, 2909040182463, 3124⟩) rfl
                                           have q139 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨100819650226012682717, 0, 156249999999⟩ Cash.Proof.eps) q100
                                           have q140 := @Cash.Proof.cLeaf ℝ q5 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q141 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           let q142 := Cash.Proof.node (Cash.Proof.leaf ⟨100819650226012682717, 0, 156249999999⟩ Cash.Proof.eps) q100
                                           have q143 := @Cash.Proof.aj ℝ q5 q142 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q144 := Cash.Proof.both _ _ _ _ _ _ _ q139 (Cash.Proof.right0 _ _ _ _ _ q140 q141) q143
                                           have q145 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q142 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf
                                             ⟨0, 2909040182463, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q146 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q82 q137 (Cash.Proof.both _ _ _ _ _ _ _ q144 q138 q145)
                                           have q147 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                           have q148 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                           have q149 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q150 := Cash.L.log2Lower _ _ q68 (Cash.Proof.left0 _ _ _ _ _ q148 q149)
                                           have q151 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q152 := Cash.Proof.both _ _ _ _ _ _ _ q148 q151 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q153 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q154 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q73 rfl
                                           have q155 := Cash.Proof.mulL _ _ _ _ _ _ q153 q154 (@Cash.Proof.aj ℝ _ _ _)
                                           have q156 := Cash.L.posScaleD _ _ _ 2 q147 q155 (Cash.L.negD _ _ 1 q152 (Cash.L.packD _ _ q150))
                                           have q157 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                           have q158 := Cash.Proof.both _ _ _ _ _ _ _ q33 q157 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q159 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q158 q156)
                                           have q160 := @Cash.Proof.hpos ℝ q5 (⟨100819650382262682717, 0, 156249999999⟩) rfl
                                           have q161 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100819650382262682717, 0, 156249999999⟩) (⟨0, 100819650382262682717, 156249999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q162 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨100819650382262682717, 0, 156249999999⟩) (⟨2909040194963, 0, 3124⟩) q73 rfl
                                           have q163 := Cash.Proof.mulL _ _ _ _ _ _ q161 q162 (@Cash.Proof.aj ℝ _ _ _)
                                           let q164 := Cash.Proof.pre (log k.r) 1 Cash.Proof.eps
                                           have q165 := @Cash.Proof.cLeaf ℝ q5 q164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q166 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log k.r)) q165
                                           let q167 := Cash.Proof.pre (log k.r⁻¹) 1 Cash.Proof.eps
                                           have q168 := @Cash.Proof.cLeaf ℝ q5 q167 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q169 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log k.r⁻¹)) q168
                                           let q170 := Cash.Proof.leaf ⟨0, 1, 0⟩ q164
                                           let q171 := Cash.Proof.leaf ⟨0, 1, 0⟩ q167
                                           have q172 := Cash.Proof.normSub _ _ _ _ _ q166 q169 (@Cash.Proof.aj ℝ q5 q170 q171)
                                           have q173 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q172 (And.right (And.right (Cash.L.Rules.inv k.r)))
                                           have q174 := @Cash.Proof.cLeaf ℝ q5 q164 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q175 := @Cash.Proof.cLeaf ℝ q5 q167 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q176 := Cash.Proof.both _ _ _ _ _ _ _ q174 q175 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           let q177 := Cash.Proof.leaf ⟨1, 0, 0⟩ q167
                                           have q178 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q164) q177) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q176 (Cash.L.packD _ _ q173))
                                           have q179 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q159 q160 q163) q178 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ q177 _ _ _
                                             (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q177)) (@Cash.Proof.aj ℝ _ _ _))
                                           let q181 := Cash.Proof.pre (Wing.p k.base) 1 Cash.Proof.eps
                                           let q182 := Cash.Proof.leaf ⟨1, 0, 9999⟩ q181
                                           let q183 := Cash.Proof.pre (Cash.L.Lg q182) 1 Cash.Proof.eps
                                           let q184 := Cash.Proof.leaf ⟨0, 1, 0⟩ q183
                                           let q185 := Cash.Proof.pre k.r 1 Cash.Proof.eps
                                           have q186 := @Cash.Proof.cLeaf ℝ q5 q185 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q187 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q185) q182 (Cash.Proof.leaf ⟨1, 0, 0⟩ q185) Cash.Proof.z q182 q186 (@Cash.Proof.azl ℝ q5 q182)
                                           have q188 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q189 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q185)
                                           have q190 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 k.r) q188 q189
                                           have q191 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q190 (And.left (spread k))
                                           have q192 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                           have q193 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q194 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 10000) q193
                                           have q195 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 9999⟩) (@Cash.Proof.epsR ℝ q5 q181) rfl
                                           have q196 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Wing.p k.base)) q194 q195
                                           have q197 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (Wing.p k.base) 10000) q196
                                           have q198 := @Cash.Proof.cLeaf ℝ q5 q185 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q199 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 k.r) q198
                                           have q200 := @Cash.Proof.ajs ℝ q5 q182 (Cash.Proof.leaf ⟨0, 1, 0⟩ q185)
                                           have q201 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q197 q199 q200) (And.left (And.right (spread k)))
                                           have q202 := @Cash.Proof.cLeaf ℝ q5 q181 (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) rfl
                                           have q203 := Cash.Proof.both _ _ _ _ _ _ _ q186 q202 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q204 := @Cash.Proof.cLeaf ℝ q5 q181 (⟨0, 1, 9999⟩) (⟨1, 0, 9999⟩) rfl
                                           have q205 := Cash.Proof.both _ _ _ _ _ _ _ q198 q204 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q206 := Cash.L.negD _ _ 6 q205 (Cash.L.negD _ _ 5 q203 (Cash.L.packD _ _ q201))
                                           have q207 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 k.r) (@Cash.Proof.normAtom ℝ q5 (log k.r))
                                           let q208 := Cash.Proof.leaf ⟨1, 0, 0⟩ q183
                                           have q209 := Cash.Proof.left0 _ _ _ _ _ q174 (@Cash.Proof.azl ℝ q5 q208)
                                           have q210 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 9999⟩) rfl) q195 (@Cash.L.topD ℝ _ _)
                                           have q211 := @Cash.Proof.cLeaf ℝ q5 q183 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q212 := Cash.Proof.both _ _ _ _ _ _ _ q165 q211 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q214 := fun (q180 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q164) q184) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                             (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q182) q207 q187 q209 _ 1 5 2 q210 (Cash.L.packD _ _ q191) q206 (Cash.L.negD _ _ _ q212 q180) (@Eq.refl Bool true)
                                           have q215 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q170 q208) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q212 (Cash.L.refute _ _ q214))
                                           let q217 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q181)) 1 Cash.Proof.eps
                                           let q218 := Cash.Proof.leaf ⟨0, 1, 0⟩ q217
                                           let q219 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩
                                             (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q218 q208))
                                           have q220 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨625, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q221 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q222 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                           have q223 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q224 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q225 := Cash.L.assemble _ _ _ _ _ _ q68 q68 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q223 q224
                                           have q226 := Cash.L.assemble _ _ _ _ _ _ q225 q225 (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q221 q222
                                           have q227 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                             (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q228 := Cash.L.assemble _ _ _ _ _ _ q226 q112 (@Cash.Proof.hpos ℝ q5 (⟨16, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨625, 0, 0⟩) rfl) q220 q227
                                           have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9999⟩) (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q230 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q231 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                           have q232 := Cash.Proof.both _ _ _ _ _ _ _ q230 q231 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q233 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q228 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 9999⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨10000, 0, 0⟩) rfl) q229 q232
                                           have q234 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q235 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                           have q236 := @Cash.Proof.cLeaf ℝ q5 q217 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q237 := Cash.Proof.left0 _ _ _ _ _ q236 (@Cash.Proof.azl ℝ q5 q208)
                                           have q238 := Cash.Proof.both _ _ _ _ _ _ _ q235 q237 (@Cash.Proof.azl ℝ q5 q208)
                                           have q239 := Cash.Proof.both _ _ _ _ _ _ _ q234 q238 (@Cash.Proof.azl ℝ q5 q208)
                                           have q240 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) q233 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q182) q195 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                             (@Cash.Proof.aj ℝ _ _ _)) q239
                                           have q241 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Wing.p k.base)) q188 (@Cash.Proof.azr ℝ _ _)) (And.left
                                             (Protocols.price k.base))
                                           have q242 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 9999⟩) rfl) q195 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q241))
                                           have q243 := fun (q216 : Cash.L.D q219 3) => Cash.L.orClash _ _ _ _ q240 q242 q216
                                           have q244 := @Cash.L.unpackD ℝ q5 q219 Cash.Proof.Kind.eq (Cash.L.refute _ _ q243)
                                           have q245 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q119 rfl
                                           have q246 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) q73 rfl
                                           have q247 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q217) rfl
                                           have q248 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q183) rfl
                                           have q249 := Cash.Proof.mulL _ _ _ _ _ _ q247 q248 (@Cash.Proof.aj ℝ _ _ q184)
                                           let q250 := Cash.Proof.leaf ⟨1, 0, 0⟩ q217
                                           have q251 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q250 q184)
                                           have q252 := Cash.Proof.mulL _ _ _ _ _ _ q245 (Cash.Proof.mulL _ _ _ _ _ _ q246 q249 q251) (@Cash.Proof.aj ℝ _ _ _)
                                           have q253 := @Cash.Proof.cLeaf ℝ q5 q183 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q254 := @Cash.Proof.right1 ℝ _ q250 q184 q208 Cash.Proof.z q250 q253 (@Cash.Proof.azr ℝ q5 q250)
                                           have q255 := @Cash.Proof.ajs ℝ q5 q170 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           let q256 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q170
                                           have q257 := Cash.Proof.both _ _ _ _ _ _ _ q255 q254 (@Cash.Proof.aj ℝ q5 q256 q250)
                                           have q258 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q256 q250)
                                           have q259 := Cash.Proof.hadd _ _ _ _ _ q215 (Cash.Proof.heqMul _ _ _ q244 q252) (Cash.Proof.right1 _ _ _ _ _ q257 q258)
                                           let q261 := Cash.Proof.node q100 (Cash.Proof.node q177 q9)
                                           have q262 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 3) (@Cash.Proof.normAtom ℝ q5 q3) q102
                                           let q263 := Cash.Proof.pre k.r⁻¹ 1 Cash.Proof.eps
                                           have q264 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q263)
                                           have q265 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q264 rfl
                                           have q266 := Cash.Proof.normMul _ _ _ _ _ q262 (@Cash.Proof.normAtom ℝ q5 (k.r⁻¹)) q265
                                           have q267 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (3 * q3) k.r) q266
                                           have q268 := Cash.L.linkGiven _ _ _ q267 (@Cash.Proof.normAtom ℝ q5 q4)
                                           have q269 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 k.r) (@Cash.Proof.normAtom ℝ q5 k.r) (@Cash.Proof.normAtom ℝ q5 (k.r⁻¹))) (@Cash.Proof.normAtom ℝ q5
                                             (log k.r⁻¹))
                                           have q270 := @Cash.Proof.cLeaf ℝ q5 q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           let q271 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                           have q272 := Cash.Proof.left0 _ _ _ _ _ q175 (@Cash.Proof.azl ℝ q5 q271)
                                           have q273 := Cash.Proof.both _ _ _ _ _ _ _ q270 q272 (@Cash.Proof.azl ℝ q5 q271)
                                           have q274 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q98) q269 q268 q265 (@Cash.Proof.aj ℝ q5 q100 q177) q273
                                           let q276 := Cash.Proof.pre q3 1 q263
                                           let q277 := Cash.Proof.leaf ⟨1, 0, 0⟩ q276
                                           have q278 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q264 rfl
                                           have q280 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 k.r))
                                           have q286 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q185)
                                           have q287 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q199 q286
                                           have q290 := fun (q285 : k.r ≤ 0) => have q288 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q287 q285 :); have q289 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q288) (Cash.L.negD _ _ 1 q198
                                             (Cash.L.packD _ _ q191)) :); (Cash.L.botD _ q289 :)
                                           have q291 := fun (q279 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q263) 6) => have q284 := (fun (q281 : 0 < k.r⁻¹) => have q282 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                             (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (k.r⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
                                             (@Cash.Proof.azr ℝ _ _)) q281 :); have q283 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q282) q279 :); (Cash.L.botD _ q283 :) :); (Or.elim (And.left q280) q284 q290 :)
                                           have q293 := fun (q275 : Cash.L.D q277 6) => Cash.L.Product.conflict _ _ _ q278 _ _ _ (Cash.L.refute _ _ q54) (Cash.L.refute _ _ q291) q275 (@Eq.refl Bool true)
                                           have q294 := @Cash.L.weaken ℝ _ q277 1 3 rfl (Cash.L.refute _ _ q293)
                                           have q295 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q276) (@Eq.refl Bool true)
                                           have q296 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q295 q294
                                           have q297 := @Cash.Proof.cLeaf ℝ q5 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q298 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q299 := Cash.Proof.both _ _ _ _ _ _ _ q168 q298 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           let q300 := Cash.Proof.leaf ⟨0, 1, 0⟩ q99
                                           let q301 := Cash.Proof.node q171 q271
                                           have q302 := @Cash.Proof.both ℝ _ q100 (Cash.Proof.node q177 q9) q300 q301 Cash.Proof.z Cash.Proof.z Cash.Proof.z q297 q299 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q304 := fun (q260 : Cash.L.D q261 3) => Cash.L.orClash _ _ _ _ q274 q296 (Cash.L.negD _ _ _ q302 q260)
                                           have q305 := @Cash.L.unpackD ℝ q5 q261 Cash.Proof.Kind.eq (Cash.L.refute _ _ q304)
                                           have q306 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q99) (@Eq.refl Bool true)
                                           have q307 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q167) rfl
                                           have q308 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                           have q309 := Cash.Proof.mulL _ _ _ _ _ _ q307 q308 (@Cash.Proof.aj ℝ q5 q171 q271)
                                           have q310 := @Cash.Proof.mulL ℝ _ q100 (Cash.Proof.node q177 q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q300 q301 (Cash.Proof.node q300 q301) q306 q309 (@Cash.Proof.aj ℝ q5 q300 q301)
                                           have q311 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q300
                                           let q312 := Cash.Proof.node q250 q171
                                           have q313 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q250 q171) (@Cash.Proof.aj ℝ q5 q312 q271)
                                           let q314 := Cash.Proof.node q312 q271
                                           have q315 := Cash.Proof.left1 _ _ _ _ _ q313 (@Cash.Proof.aj ℝ q5 q256 q314)
                                           let q316 := Cash.Proof.node q300 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q317 := @Cash.Proof.aj ℝ q5 q316 (Cash.Proof.node q256 q314)
                                           have q318 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q259 (Cash.Proof.heqMul _ _ _ q305 q310) (Cash.Proof.both _ _ _ _ _ _ _ q311 q315 q317)
                                           have q319 := @Cash.Proof.cLeaf ℝ q5 q217 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q321 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                           have q322 := @Cash.Proof.cLeaf ℝ q5 q181 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q323 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Wing.p k.base)) q322
                                           have q324 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q181)
                                           have q325 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q323 q324
                                           have q326 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q325 (And.right (And.right (spread k)))
                                           have q327 := @Cash.Proof.cLeaf ℝ q5 q181 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q328 := Cash.Proof.both _ _ _ _ _ _ _ q33 q327 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q330 := fun (q320 : Cash.L.D q250 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q18
                                             (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ q5 q250) 1 _ 6 _ (Cash.L.packD _ _ q241) q321 (Cash.L.negD _ _ 5 q328 (Cash.L.packD _ _ q326)) q320 rfl
                                           have q331 := @Cash.L.unpackD ℝ q5 q218 Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q319 (Cash.L.refute _ _ q330))
                                           have q332 := @Cash.Proof.left0 ℝ _ q250 q171 q218 Cash.Proof.z q171 q319 (@Cash.Proof.azl ℝ q5 q171)
                                           have q333 := @Cash.Proof.left0 ℝ _ q312 q271 q218 q171 q301 q332 (@Cash.Proof.aj ℝ q5 q171 q271)
                                           have q334 := @Cash.Proof.left1 ℝ _ q256 q314 q218 q301 (Cash.Proof.node q256 q301) q333 (@Cash.Proof.aj ℝ q5 q256 q301)
                                           have q335 := @Cash.Proof.aj ℝ q5 q316 (Cash.Proof.node q256 q301)
                                           have q336 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q318 q331 (Cash.Proof.left1 _ _ _ _ _ q334 q335)
                                           have q337 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 100819650382262682717, 156249999999⟩ Cash.Proof.eps) q300
                                           let q338 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 100819650382262682717, 156249999999⟩ Cash.Proof.eps) q300
                                           have q339 := @Cash.Proof.aj ℝ q5 q338 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q340 := Cash.Proof.right0 _ _ _ _ _ q168 (@Cash.Proof.azl ℝ q5 q271)
                                           have q341 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2909040194963, 0, 3124⟩) (⟨0, 4, 0⟩) (⟨2909040182463, 0, 3124⟩) rfl
                                           have q342 := Cash.Proof.both _ _ _ _ _ _ _ q341 q165 (@Cash.Proof.azr ℝ _ _)
                                           have q343 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2909040182463, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q271
                                           have q344 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q338 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node
                                             (Cash.Proof.leaf ⟨2909040182463, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q271)
                                           have q345 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q337 q339) (Cash.Proof.both _ _ _ _ _ _ _ q342 q340 q343) q344
                                           have q346 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q179 q336 q345
                                           have q347 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q271
                                           have q348 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                           have q349 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨100819650226012682717, 0, 156249999999⟩) (⟨0, 100819650382262682717, 156249999999⟩) (⟨0, 1, 0⟩) rfl
                                           have q350 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q349 q297 q348) q234 q348
                                           have q351 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2909040182463, 3124⟩) (⟨2909040182463, 0, 3124⟩) rfl
                                           have q352 := Cash.Proof.right0 _ _ _ _ _ q351 (@Cash.Proof.azl ℝ q5 q271)
                                           have q353 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q146 q346 (Cash.Proof.both _ _ _ _ _ _ _ q350 q352 q347)
                                           have q354 := Cash.Proof.both _ _ _ _ _ _ _ q33 q298 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q356 := fun (q1 : ¬1 ≤ q4) => have q12 := (@Cash.Proof.certify _ q5 Cash.Proof.Kind.gt _ _ _ q11 (Cash.Proof.negLE _ _ _ q1) :); have q355 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                             (Cash.L.unpackD _ _ (Cash.L.packD _ _ q12)) q353 q354 :); (Cash.Proof.hfalse q355 :)
                                           exact Classical.byContradiction q356)
  have i : log (2*k.base.L/(k.r*(v-u))) ≤ log (3*k.base.L/k.r) + log (8/(v-u)) := by
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 : ℝ := Nat.cast k.base.L
     let q4 := v - u
     let q5 := k.r * q4
     let q6 := log (2 * q3 / q5)
     have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
     let q8 := log (3 * q3 / k.r)
     have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
     let q10 := log (8 / q4)
     let q11 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q12 := @Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     have q13 := @Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
     have q14 := @Cash.Proof.epsL ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q15 := Cash.Proof.mLeaf _ _ _ (⟨198120, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198120, 0, 0⟩) q14 rfl
     have q16 := @Cash.Proof.epsL ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q16 rfl
     have q18 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 198120, 0⟩) (⟨198120, 0, 0⟩) rfl
     have q19 := @Cash.Proof.azl ℝ q11 (Cash.Proof.leaf ⟨125000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q20 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.hpos ℝ q11 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q11 (⟨3, 0, 0⟩) rfl) q15 q17 (Cash.Proof.left0 _ _ _ _ _ q18 q19) (@Eq.refl Bool true)
     have q21 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨125000, 0, 0⟩) (⟨0, 125000, 0⟩) rfl
     have q22 := Cash.Proof.both _ _ _ _ _ _ _ q18 q21 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q23 := @Cash.Proof.epsR ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q24 := Cash.Proof.mLeaf _ _ _ (⟨198120, 0, 0⟩) (⟨1, 0, 198119⟩) (⟨1, 0, 0⟩) q23 rfl
     have q25 := @Cash.Proof.epsR ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 125000, 0⟩) (⟨1, 0, 198119⟩) (⟨0, 3125, 4952⟩) q25 rfl
     have q27 := Cash.Proof.mulL _ _ _ _ _ _ q24 q26 (@Cash.Proof.aj ℝ _ _ _)
     have q28 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q11 (⟨1, 0, 198119⟩) rfl) q27 (Cash.L.negD _ _ 1 q22 (Cash.L.packD _ _ q20))
     have q29 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q30 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) rfl
     have q31 := Cash.Proof.both _ _ _ _ _ _ _ q29 q30 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q32 := @Cash.L.unpackD ℝ q11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3125, 0, 4952⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q31 q28)
     let q34 := Cash.Proof.pre (log q4⁻¹) 1 Cash.Proof.eps
     let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
     let q36 := Cash.Proof.pre q10 1 Cash.Proof.eps
     let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
     let q38 := Cash.Proof.node (Cash.Proof.node q35 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q37
     have q39 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps) rfl
     have q40 := @Cash.Proof.aLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
     have q41 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps) rfl
     have q42 := @Cash.Proof.aLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q43 := Cash.L.assemble _ _ _ _ _ _ q12 q12 (@Cash.Proof.hpos ℝ q11 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q11 (⟨2, 0, 0⟩) rfl) q41 q42
     have q44 := Cash.L.assemble _ _ _ _ _ _ q43 q12 (@Cash.Proof.hpos ℝ q11 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q11 (⟨2, 0, 0⟩) rfl) q39 q40
     have q45 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 u) q45
     have q47 := @Cash.Proof.ajs ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps))
     have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 v) q46 q47
     have q49 := Cash.Proof.invOther _ _ _ _ q48 q48 (@Cash.Proof.normAtom ℝ q11 (q4⁻¹))
     have q50 := Cash.L.linkGiven _ _ _ q49 (@Cash.Proof.normAtom ℝ q11 (log q4⁻¹))
     let q51 := Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps
     have q52 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 q51) rfl
     have q53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q11 8) (@Cash.Proof.normAtom ℝ q11 (q4⁻¹)) q52
     have q54 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q11 8 q4) q53) (@Cash.Proof.normAtom ℝ q11 q10)
     have q55 := @Cash.Proof.ajs ℝ q11 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q35
     have q56 := @Cash.Proof.cLeaf ℝ q11 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q57 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
     have q58 := Cash.Proof.both _ _ _ _ _ _ _ q56 q57 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q59 := @Cash.Proof.azl ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q36)
     have q60 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q44 q50 q54 q52 q55 (Cash.Proof.left0 _ _ _ _ _ q58 q59)
     have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q51) rfl
     let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
     have q64 := And.right (And.right (@Cash.Rules.inv_rule ℝ q11 q4))
     have q66 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q11) (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 (q4⁻¹)) q66 (@Cash.Proof.azr ℝ q11 q63)
     have q72 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q73 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre v 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q74 := Cash.Proof.both _ _ _ _ _ _ _ q72 q73 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q75 := @Cash.Proof.azl ℝ q11 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps)))
     have q76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q11) (Cash.Proof.normNeg _ _ _ q48 q74) q75
     have q78 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q48 mid
     have q80 := fun (q71 : q4 ≤ 0) => have q77 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q76 q71 :); have q79 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q77) (Cash.L.negD _ _ 1 q74 (Cash.L.packD _ _ q78)) :); (Cash.L.botD _ q79 :)
     have q81 := fun (q62 : Cash.L.D q63 6) => have q70 := (fun (q65 : 0 < q4⁻¹) => have q68 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q67 q65 :); have q69 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q68) q62 :);
       (Cash.L.botD _ q69 :) :); (Or.elim (And.left q64) q70 q80 :)
     have q82 := @Cash.L.weaken ℝ _ q63 1 3 rfl (Cash.L.refute _ _ q81)
     have q83 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q11 (⟨8, 0, 0⟩) rfl) q61 q82
     have q84 := @Cash.Proof.cLeaf ℝ q11 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q85 := @Cash.Proof.cLeaf ℝ q11 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q86 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
     have q87 := Cash.Proof.both _ _ _ _ _ _ _ q85 q86 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q88 := Cash.Proof.both _ _ _ _ _ _ _ q87 q84 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q90 := fun (q33 : Cash.L.D q38 3) => Cash.L.orClash _ _ _ _ q60 q83 (Cash.L.negD _ _ _ q88 q33)
     have q91 := @Cash.L.unpackD ℝ q11 q38 Cash.Proof.Kind.eq (Cash.L.refute _ _ q90)
     have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) (@Cash.Proof.epsR ℝ q11 q36) rfl
     have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3125, 4952⟩) (⟨0, 3125, 4952⟩) (@Cash.Proof.epsR ℝ q11 q34) rfl
     have q94 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨0, 3125, 4952⟩) (⟨0, 3125, 1650⟩) q23 rfl
     have q95 := Cash.Proof.mulL _ _ _ _ _ _ q93 q94 (@Cash.Proof.aj ℝ _ _ _)
     let q96 := Cash.Proof.leaf ⟨0, 3125, 4952⟩ q34
     let q97 := Cash.Proof.leaf ⟨3125, 0, 4952⟩ q36
     have q98 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q96 (Cash.Proof.leaf ⟨0, 3125, 1650⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q97
     have q99 := Cash.Proof.heqMul _ _ _ q91 (Cash.Proof.mulL _ _ _ _ _ _ q95 q92 q98)
     let q101 := Cash.Proof.pre q3 1 Cash.Proof.eps
     let q102 := Cash.Proof.leaf ⟨3, 0, 0⟩ q101
     let q103 := Cash.Proof.pre (Cash.L.Lg q102) 1 Cash.Proof.eps
     let q104 := Cash.Proof.leaf ⟨1, 0, 0⟩ q103
     let q105 := Cash.Proof.pre q8 1 Cash.Proof.eps
     let q106 := Cash.Proof.leaf ⟨0, 1, 0⟩ q105
     let q107 := Cash.Proof.pre (log k.r⁻¹) 1 Cash.Proof.eps
     let q108 := Cash.Proof.leaf ⟨1, 0, 0⟩ q107
     let q109 := Cash.Proof.node q104 (Cash.Proof.node q106 q108)
     have q110 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 q101) rfl
     have q111 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q11 3) (@Cash.Proof.normAtom ℝ q11 q3) q110
     let q112 := Cash.Proof.pre k.r⁻¹ 1 Cash.Proof.eps
     have q113 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q112)
     have q114 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q113 rfl
     have q115 := Cash.Proof.normMul _ _ _ _ _ q111 (@Cash.Proof.normAtom ℝ q11 (k.r⁻¹)) q114
     have q116 := Eq.trans (@Cash.Rules.div_rule ℝ q11 (3 * q3) k.r) q115
     have q117 := Cash.L.linkGiven _ _ _ q116 (@Cash.Proof.normAtom ℝ q11 q8)
     have q118 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q11 (k.r⁻¹))) (@Cash.Proof.normAtom ℝ q11 (log k.r⁻¹))
     have q119 := @Cash.Proof.cLeaf ℝ q11 q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q120 := @Cash.Proof.cLeaf ℝ q11 q107 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q121 := Cash.Proof.leaf ⟨1, 0, 0⟩ q105
     have q122 := Cash.Proof.left1 _ _ _ _ _ q120 (@Cash.Proof.azr ℝ q11 q121)
     have q123 := Cash.Proof.both _ _ _ _ _ _ _ q119 q122 (@Cash.Proof.azl ℝ q11 q121)
     have q124 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q102) q118 q117 q114 (@Cash.Proof.aj ℝ q11 q104 q108) q123
     let q126 := Cash.Proof.pre q3 1 q112
     let q127 := Cash.Proof.leaf ⟨1, 0, 0⟩ q126
     have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
     let q130 := Cash.Proof.leaf ⟨1, 0, 0⟩ q101
     let q132 : ℝ := Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps
     let q133 := Cash.Proof.leaf ⟨1, 0, 0⟩ q132
     have q134 := @Cash.Proof.cLeaf ℝ q11 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q135 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q133 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q133 q134 (@Cash.Proof.azl ℝ q11 q133)
     have q136 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q11 (⟨1, 0, 0⟩) rfl)
     have q137 := @Cash.Proof.cLeaf ℝ q11 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q138 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q11) q137
     have q139 := @Cash.Proof.ajs ℝ q11 q133 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q140 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 (Nat.cast k.base.m)) q138 q139
     have q141 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q140 (And.left (mL k.base))
     have q142 := @Cash.Proof.cLeaf ℝ q11 q132 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q143 := Cash.Proof.both _ _ _ _ _ _ _ q134 q142 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q144 := @Cash.Proof.cLeaf ℝ q11 q132 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q145 := Cash.Proof.both _ _ _ _ _ _ _ q137 q144 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q146 := Cash.L.negD _ _ 6 q145 (Cash.L.negD _ _ 5 q143 (Cash.L.packD _ _ q141))
     let q147 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q133) 1 Cash.Proof.eps)
     have q149 := fun (q131 : Cash.L.D q133 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q133) (@Cash.L.linkOne ℝ q11 Cash.L.Rules.realLaw) q135
       (@Cash.Proof.azr ℝ q11 q147) _ 1 5 _ q131 q136 q146 (@Cash.L.topD ℝ q11 q147) (@Eq.refl Bool true)
     have q150 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ q130 _ _ (@Cash.Proof.normAtom ℝ q11 q3) (@Cash.Proof.normNeg ℝ _ _ q133 _ (@Cash.Proof.normAtom ℝ q11 (Nat.cast k.base.m)) q142)
       (@Cash.Proof.aj ℝ _ q130 _)) (Lm k.base)
     have q151 := @Cash.Proof.cLeaf ℝ q11 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q152 := Cash.Proof.both _ _ _ _ _ _ _ q151 q144 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q153 := @Cash.Proof.cLeaf ℝ q11 q101 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q154 := Cash.Proof.left0 _ _ _ _ _ q153 (@Cash.Proof.azl ℝ q11 q133)
     let q155 := Cash.Proof.pre (Cash.L.Lg q130) 1 Cash.Proof.eps
     have q156 := @Cash.Proof.cLeaf ℝ q11 q155 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q157 := Cash.Proof.left1 _ _ _ _ _ q156 (@Cash.Proof.azr ℝ q11 q147)
     have q158 := @Cash.L.topD ℝ q11 (Cash.Proof.node q147 (Cash.Proof.leaf ⟨0, 1, 0⟩ q155))
     have q160 := fun (q129 : Cash.L.D q130 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q133) (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q130) q154 q157 _ _ 6 _ (Cash.L.refute _ _ q149) q129
       (Cash.L.negD _ _ 5 q152 (Cash.L.packD _ _ q150)) q158 (@Eq.refl Bool true)
     have q162 := And.right (And.right (@Cash.Rules.inv_rule ℝ q11 k.r))
     let q168 := Cash.Proof.pre k.r 1 Cash.Proof.eps
     have q169 := @Cash.Proof.cLeaf ℝ q11 q168 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q170 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 k.r) q169
     have q171 := @Cash.Proof.azl ℝ q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q168)
     have q172 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q11) q170 q171
     have q174 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q11) (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q175 := @Cash.Proof.azr ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q168)
     have q176 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 k.r) q174 q175
     have q177 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q176 (And.left (spread k))
     have q179 := fun (q167 : k.r ≤ 0) => have q173 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q172 q167 :); have q178 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q173) (Cash.L.negD _ _ 1 q169 (Cash.L.packD _ _ q177)) :);
       (Cash.L.botD _ q178 :)
     have q180 := fun (q161 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q112) 6) => have q166 := (fun (q163 : 0 < k.r⁻¹) => have q164 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11
       (k.r⁻¹)) q66 (@Cash.Proof.azr ℝ _ _)) q163 :); have q165 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q164) q161 :); (Cash.L.botD _ q165 :) :); (Or.elim (And.left q162) q166 q179 :)
     have q182 := fun (q125 : Cash.L.D q127 6) => Cash.L.Product.conflict _ _ _ q128 _ _ _ (Cash.L.refute _ _ q160) (Cash.L.refute _ _ q180) q125 (@Eq.refl Bool true)
     have q183 := @Cash.L.weaken ℝ _ q127 1 3 rfl (Cash.L.refute _ _ q182)
     have q184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q126) (@Eq.refl Bool true)
     have q185 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q11 (⟨3, 0, 0⟩) rfl) q184 q183
     have q186 := @Cash.Proof.cLeaf ℝ q11 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q187 := @Cash.Proof.cLeaf ℝ q11 q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q188 := @Cash.Proof.cLeaf ℝ q11 q107 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q189 := Cash.Proof.both _ _ _ _ _ _ _ q187 q188 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q190 := Cash.Proof.both _ _ _ _ _ _ _ q186 q189 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q192 := fun (q100 : Cash.L.D q109 3) => Cash.L.orClash _ _ _ _ q124 q185 (Cash.L.negD _ _ _ q190 q100)
     have q193 := @Cash.L.unpackD ℝ q11 q109 Cash.Proof.Kind.eq (Cash.L.refute _ _ q192)
     have q194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3125, 4952⟩) (⟨0, 3125, 4952⟩) (@Cash.Proof.epsR ℝ q11 q103) rfl
     have q195 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) (@Cash.Proof.epsR ℝ q11 q105) rfl
     have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3125, 4952⟩) (⟨0, 3125, 4952⟩) (@Cash.Proof.epsR ℝ q11 q107) rfl
     have q197 := Cash.Proof.mulL _ _ _ _ _ _ q195 q196 (@Cash.Proof.aj ℝ _ _ _)
     let q198 := Cash.Proof.leaf ⟨0, 3125, 4952⟩ q103
     let q199 := Cash.Proof.leaf ⟨0, 3125, 4952⟩ q107
     let q200 := Cash.Proof.node (Cash.Proof.leaf ⟨3125, 0, 4952⟩ q105) q199
     have q201 := Cash.Proof.mulL _ _ _ _ _ _ q194 q197 (@Cash.Proof.aj ℝ q11 q198 q200)
     have q202 := @Cash.Proof.hpos ℝ q11 (⟨50000000, 0, 34657358⟩) rfl
     have q203 := @Cash.Proof.cLeaf ℝ q11 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
     have q204 := @Cash.Proof.azl ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q205 := Cash.L.log2Lower _ _ q12 (Cash.Proof.left0 _ _ _ _ _ q203 q204)
     have q206 := Cash.Proof.both _ _ _ _ _ _ _ q203 q29 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q207 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps) rfl
     have q208 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q23 rfl
     have q209 := Cash.Proof.mulL _ _ _ _ _ _ q207 q208 (@Cash.Proof.aj ℝ _ _ _)
     have q210 := Cash.L.posScaleD _ _ _ 2 q202 q209 (Cash.L.negD _ _ 1 q206 (Cash.L.packD _ _ q205))
     have q211 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
     have q212 := Cash.Proof.both _ _ _ _ _ _ _ q137 q211 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q213 := @Cash.L.unpackD ℝ q11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q212 q210)
     have q214 := @Cash.Proof.hpos ℝ q11 (⟨8970858639804285521, 0, 82549999999⟩) rfl
     have q215 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8970858639804285521, 0, 82549999999⟩) (⟨0, 8970858639804285521, 82549999999⟩) (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps) rfl
     have q216 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨8970858639804285521, 0, 82549999999⟩) (⟨776532796957, 0, 4952⟩) q23 rfl
     have q217 := Cash.Proof.mulL _ _ _ _ _ _ q215 q216 (@Cash.Proof.aj ℝ _ _ _)
     have q218 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q193 q201) (Cash.Proof.hmul _ _ _ _ _ q213 q214 q217) (@Cash.Proof.left0 ℝ _ q198 q200 _ _ _ (@Cash.Proof.ajs ℝ _ q198 _) (@Cash.Proof.aj ℝ _ _ q200))
     have q219 := @Cash.Proof.aLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3125, 1650⟩) (⟨776532796957, 0, 4952⟩) (⟨776532787582, 0, 4952⟩) rfl
     have q220 := @Cash.Proof.aj ℝ q11 q96 (Cash.Proof.leaf ⟨776532787582, 0, 4952⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q221 := Cash.Proof.node q96 (Cash.Proof.leaf ⟨776532787582, 0, 4952⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q222 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨0, 8970858639804285521, 82549999999⟩ Cash.Proof.eps) q221
     have q223 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q219 q220) q222
     let q224 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 8970858639804285521, 82549999999⟩ Cash.Proof.eps) q221
     let q225 := Cash.Proof.node q198 q97
     have q226 := Cash.Proof.both _ _ _ _ _ _ _ q223 (@Cash.Proof.ajs ℝ q11 q97 q198) (@Cash.Proof.aj ℝ q11 q224 q225)
     have q227 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q224 q225) q200
     have q228 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q99 q218 (Cash.Proof.right0 _ _ _ _ _ q226 q227)
     let q229 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
     have q230 := @Cash.Proof.cLeaf ℝ q11 q229 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q231 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 (log q4)) q230
     have q232 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 (log q4⁻¹)) q85
     have q233 := @Cash.Proof.ajs ℝ q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q229) (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
     have q234 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q231 q232 q233) (And.right (And.right (Cash.L.Rules.inv q4)))
     have q235 := @Cash.Proof.cLeaf ℝ q11 q229 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q236 := Cash.Proof.both _ _ _ _ _ _ _ q56 q235 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     let q237 := Cash.Proof.leaf ⟨1, 0, 0⟩ q229
     have q238 := @Cash.L.unpackD ℝ q11 (Cash.Proof.node q35 q237) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q236 (Cash.L.packD _ _ q234))
     have q239 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3125, 0, 4952⟩) (⟨3125, 0, 4952⟩) (@Cash.Proof.epsR ℝ q11 q34) rfl
     have q240 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3125, 0, 4952⟩) (⟨3125, 0, 4952⟩) (@Cash.Proof.epsR ℝ q11 q229) rfl
     have q241 := Cash.Proof.mulL _ _ _ _ _ _ q239 q240 (@Cash.Proof.aj ℝ _ _ _)
     have q242 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q8) (@Cash.Proof.normAtom ℝ q11 q10) (@Cash.Proof.ajs ℝ _ q121 _)
     have q243 := @Cash.Proof.cLeaf ℝ q11 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q244 := @Cash.Proof.cLeaf ℝ q11 q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q245 := Cash.Proof.both _ _ _ _ _ _ _ q243 q244 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     let q246 := Cash.Proof.pre q6 1 Cash.Proof.eps
     let q247 := Cash.Proof.leaf ⟨1, 0, 0⟩ q246
     have q248 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q247 q37) q106
     have q249 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q11 q247 q37) q248
     have q250 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q6) (Cash.Proof.normNeg _ _ _ q242 q245) q249
     have q252 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3125, 0, 4952⟩) (⟨0, 3125, 4952⟩) (@Cash.Proof.epsR ℝ q11 q105) rfl
     have q253 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3125, 0, 4952⟩) (⟨3125, 0, 4952⟩) (@Cash.Proof.epsR ℝ q11 q246) (@Eq.refl Bool true)
     have q254 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3125, 0, 4952⟩) (⟨0, 3125, 4952⟩) (@Cash.Proof.epsR ℝ q11 q36) rfl
     let q255 := Cash.Proof.leaf ⟨3125, 0, 4952⟩ q246
     let q256 := Cash.Proof.leaf ⟨0, 3125, 4952⟩ q36
     have q257 := Cash.Proof.mulL _ _ _ _ _ _ q253 q254 (@Cash.Proof.aj ℝ q11 q255 q256)
     let q258 := Cash.Proof.leaf ⟨0, 3125, 4952⟩ q105
     have q259 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q255 q256) q258
     let q263 := Cash.Proof.leaf ⟨2, 0, 0⟩ q101
     let q264 := Cash.Proof.pre (Cash.L.Lg q263) 1 Cash.Proof.eps
     let q265 := Cash.Proof.leaf ⟨0, 1, 0⟩ q264
     let q266 := Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps
     let q267 := Cash.Proof.leaf ⟨0, 1, 0⟩ q266
     let q268 := Cash.Proof.node q247 (Cash.Proof.node q265 q267)
     have q269 := Cash.Proof.preR u _ _ _ 1 (@Cash.Proof.epsR ℝ q11 q168)
     have q270 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q269 rfl
     have q271 := Cash.Proof.preR v _ _ _ 1 (@Cash.Proof.epsR ℝ q11 q168)
     have q272 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q271 rfl
     have q273 := Cash.Proof.mulR _ _ _ _ _ _ q270 q272 (@Cash.Proof.aj ℝ _ _ _)
     have q274 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 k.r) q48 q273
     let q275 := q5⁻¹
     have q276 := Cash.Proof.invOther _ _ _ _ q274 q274 (@Cash.Proof.normAtom ℝ q11 q275)
     have q277 := Cash.L.linkGiven _ _ _ q276 (@Cash.Proof.normAtom ℝ q11 (log q5⁻¹))
     have q278 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 q101) rfl
     have q279 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q11 2) (@Cash.Proof.normAtom ℝ q11 q3) q278
     let q280 := Cash.Proof.pre q275 1 Cash.Proof.eps
     have q281 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q280)
     have q282 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q281 (@Eq.refl Bool true)
     have q283 := Cash.Proof.normMul _ _ _ _ _ q279 (@Cash.Proof.normAtom ℝ q11 q275) q282
     have q284 := Eq.trans (@Cash.Rules.div_rule ℝ q11 (2 * q3) q5) q283
     have q285 := Cash.L.linkGiven _ _ _ q284 (@Cash.Proof.normAtom ℝ q11 q6)
     let q286 := Cash.Proof.leaf ⟨1, 0, 0⟩ q266
     have q287 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q264) q286
     have q288 := @Cash.Proof.cLeaf ℝ q11 q264 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q289 := @Cash.Proof.cLeaf ℝ q11 q266 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q290 := @Cash.Proof.both ℝ _ q265 q267 (Cash.Proof.leaf ⟨1, 0, 0⟩ q264) q286 Cash.Proof.z Cash.Proof.z Cash.Proof.z q288 q289 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q291 := Cash.Proof.left1 _ _ _ _ _ q290 (@Cash.Proof.azr ℝ q11 q247)
     have q292 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q263) q277 q285 q282 q287 q291
     let q294 := Cash.Proof.pre q3 1 q280
     let q295 := Cash.Proof.leaf ⟨1, 0, 0⟩ q294
     have q296 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q281 rfl
     have q298 := And.right (And.right (@Cash.Rules.inv_rule ℝ q11 q5))
     let q304 := Cash.Proof.pre u 1 q168
     have q305 := @Cash.Proof.cLeaf ℝ q11 q304 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q306 := Cash.Proof.pre v 1 q168
     have q307 := @Cash.Proof.cLeaf ℝ q11 q306 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q308 := Cash.Proof.both _ _ _ _ _ _ _ q305 q307 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     let q309 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q304) (Cash.Proof.leaf ⟨0, 1, 0⟩ q306)
     have q310 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q11) (Cash.Proof.normNeg _ _ _ q274 q308) (@Cash.Proof.azl ℝ q11 q309)
     have q313 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q269 rfl
     have q314 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q271 rfl
     have q315 := Cash.Proof.mulR _ _ _ _ _ _ q313 q314 (@Cash.Proof.aj ℝ _ _ _)
     have q317 := fun (q312 : Cash.L.D q309 5) => Cash.L.Product.conflict _ _ _ q315 1 2 _ (Cash.L.packD _ _ q177) (Cash.L.negD _ _ 1 q74 (Cash.L.packD _ _ q78)) q312 (@Eq.refl Bool true)
     have q319 := fun (q303 : q5 ≤ 0) => have q311 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q310 q303 :); have q318 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q311) (Cash.L.refute _ _ q317) :); (Cash.L.botD _ q318 :)
     have q320 := fun (q297 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q280) 6) => have q302 := (fun (q299 : 0 < q275) => have q300 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q275 _ _ _ _
       (@Cash.Proof.normAtom ℝ q11 q275) q66 (@Cash.Proof.azr ℝ _ _)) q299 :); have q301 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q300) q297 :); (Cash.L.botD _ q301 :) :); (Or.elim (And.left q298) q302 q319 :)
     have q322 := fun (q293 : Cash.L.D q295 6) => Cash.L.Product.conflict _ _ _ q296 _ _ _ (Cash.L.refute _ _ q160) (Cash.L.refute _ _ q320) q293 (@Eq.refl Bool true)
     have q323 := @Cash.L.weaken ℝ _ q295 1 3 rfl (Cash.L.refute _ _ q322)
     have q324 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q294) (@Eq.refl Bool true)
     have q325 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q11 (⟨2, 0, 0⟩) rfl) q324 q323
     have q326 := fun (q262 : Cash.L.D q268 3) => Cash.L.orClash _ _ _ _ q292 q325 q262
     have q327 := @Cash.L.unpackD ℝ q11 q268 Cash.Proof.Kind.eq (Cash.L.refute _ _ q326)
     have q328 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3125, 4952⟩) (⟨0, 3125, 4952⟩) (@Cash.Proof.epsR ℝ q11 q246) rfl
     have q329 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) (@Cash.Proof.epsR ℝ q11 q264) (@Eq.refl Bool true)
     have q330 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) (@Cash.Proof.epsR ℝ q11 q266) rfl
     let q331 := Cash.Proof.leaf ⟨3125, 0, 4952⟩ q264
     let q332 := Cash.Proof.leaf ⟨3125, 0, 4952⟩ q266
     have q333 := Cash.Proof.mulL _ _ _ _ _ _ q329 q330 (@Cash.Proof.aj ℝ q11 q331 q332)
     have q334 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨0, 3125, 4952⟩ q246) (Cash.Proof.node q331 q332)
     have q335 := Cash.Proof.heqMul _ _ _ q327 (Cash.Proof.mulL _ _ _ _ _ _ q328 q333 q334)
     have q336 := @Cash.Proof.hpos ℝ q11 (⟨100000000, 0, 69314718⟩) rfl
     have q337 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q338 := @Cash.Proof.azr ℝ q11 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
     have q339 := Cash.L.log2Upper _ _ q12 (Cash.Proof.left1 _ _ _ _ _ q337 q338)
     have q340 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps) rfl
     have q341 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q23 rfl
     have q342 := Cash.Proof.mulL _ _ _ _ _ _ q340 q341 (@Cash.Proof.aj ℝ _ _ _)
     have q343 := Cash.L.posScaleD _ _ _ 1 q336 q342 (Cash.L.packD _ _ q339)
     have q344 := @Cash.L.unpackD ℝ q11 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q343
     have q345 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8970858639804285521, 0, 82549999999⟩) (⟨8970858639804285521, 0, 82549999999⟩) (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps) rfl
     have q346 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨8970858639804285521, 0, 82549999999⟩) (⟨0, 258844261918, 1650⟩) q23 rfl
     have q347 := Cash.Proof.mulL _ _ _ _ _ _ q345 q346 (@Cash.Proof.aj ℝ _ _ _)
     have q348 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q335 (Cash.Proof.hmul _ _ _ _ _ q344 q214 q347) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ _))
     have q349 := @Cash.Proof.cLeaf ℝ q11 q246 (⟨3125, 0, 4952⟩) (⟨0, 3125, 4952⟩) rfl
     have q350 := @Cash.Proof.azl ℝ q11 (Cash.Proof.leaf ⟨0, 258844261918, 1650⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q351 := Cash.Proof.leaf ⟨3125, 0, 4952⟩ q34
     have q352 := @Cash.Proof.aj ℝ q11 q351 (Cash.Proof.leaf ⟨0, 258844261918, 1650⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q353 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q349 q350) q352
     let q354 := Cash.Proof.node q351 (Cash.Proof.leaf ⟨0, 258844261918, 1650⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q355 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨8970858639804285521, 0, 82549999999⟩ Cash.Proof.eps) q354
     let q356 := Cash.Proof.node (Cash.Proof.leaf ⟨8970858639804285521, 0, 82549999999⟩ Cash.Proof.eps) q354
     let q357 := Cash.Proof.leaf ⟨3125, 0, 4952⟩ q229
     let q358 := Cash.Proof.node q357 q256
     have q359 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q353 q355) (@Cash.Proof.aj ℝ q11 q356 q358)
     let q360 := Cash.Proof.node q332 q258
     have q361 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q11 q258 q332) (@Cash.Proof.aj ℝ q11 q331 q360)
     have q362 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q356 q358) (Cash.Proof.node q331 q360)
     have q364 := @Cash.Proof.cLeaf ℝ q11 Cash.Proof.eps (⟨0, 8970858639804285521, 82549999999⟩) (⟨8970858639804285521, 0, 82549999999⟩) rfl
     have q365 := @Cash.Proof.cLeaf ℝ q11 q34 (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) rfl
     have q366 := @Cash.Proof.aLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨776532787582, 0, 4952⟩) (⟨0, 258844261918, 1650⟩) (⟨1828, 0, 4952⟩) rfl
     have q367 := Cash.Proof.both _ _ _ _ _ _ _ q365 q366 (@Cash.Proof.azl ℝ _ _)
     have q368 := @Cash.Proof.azl ℝ q11 (Cash.Proof.leaf ⟨1828, 0, 4952⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q369 := @Cash.Proof.cLeaf ℝ q11 q36 (⟨3125, 0, 4952⟩) (⟨0, 3125, 4952⟩) rfl
     have q370 := @Cash.Proof.right1 ℝ _ q357 q256 q97 Cash.Proof.z q357 q369 (@Cash.Proof.azr ℝ q11 q357)
     have q371 := @Cash.Proof.left1 ℝ _ q198 q97 q358 q357 (Cash.Proof.node q198 q357) q370 (@Cash.Proof.aj ℝ q11 q198 q357)
     have q372 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨1828, 0, 4952⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q198 q357)
     have q373 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q364 q367 q368) q371 q372
     have q374 := @Cash.Proof.cLeaf ℝ q11 q105 (⟨3125, 0, 4952⟩) (⟨0, 3125, 4952⟩) rfl
     have q375 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨3125, 0, 4952⟩ q105) q199 q258 Cash.Proof.z q199 q374 (@Cash.Proof.azl ℝ q11 q199)
     have q376 := Cash.Proof.right1 _ _ _ _ _ q375 (@Cash.Proof.aj ℝ q11 q332 q199)
     have q377 := @Cash.Proof.aj ℝ q11 q331 (Cash.Proof.node q332 q199)
     have q378 := Cash.Proof.both _ _ _ _ _ _ _ q373 (Cash.Proof.right1 _ _ _ _ _ q376 q377) (@Cash.Proof.aj ℝ _ _ _)
     let q381 := Cash.Proof.leaf ⟨1, 0, 0⟩ q155
     let q382 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q265 q381)
     have q383 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q12 (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q130) (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q263) q278 (@Cash.Proof.aj ℝ _ _ q381) (@Cash.Proof.both ℝ _ _ _ _ q381 _ _ _ q337
       (@Cash.Proof.left1 ℝ _ _ _ q381 _ _ q156 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.azl ℝ _ _))
     have q384 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q101) rfl
     have q385 := @Cash.L.weaken ℝ _ q130 1 3 rfl (Cash.L.refute _ _ q160)
     have q386 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q11 (⟨2, 0, 0⟩) rfl) q384 q385
     have q387 := @Cash.Proof.cLeaf ℝ q11 q155 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q388 := @Cash.Proof.both ℝ _ q265 q381 (Cash.Proof.leaf ⟨1, 0, 0⟩ q264) (Cash.Proof.leaf ⟨0, 1, 0⟩ q155) Cash.Proof.z Cash.Proof.z Cash.Proof.z q288 q387 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q389 := Cash.Proof.both _ _ _ _ _ _ _ q29 q388 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q391 := fun (q380 : Cash.L.D q382 3) => Cash.L.orClash _ _ _ _ q383 q386 (Cash.L.negD _ _ _ q389 q380)
     have q392 := @Cash.L.unpackD ℝ q11 q382 Cash.Proof.Kind.eq (Cash.L.refute _ _ q391)
     have q393 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3125, 0, 4952⟩) (⟨3125, 0, 4952⟩) q23 rfl
     have q394 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3125, 0, 4952⟩) (⟨0, 3125, 4952⟩) (@Cash.Proof.epsR ℝ q11 q264) rfl
     have q395 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3125, 0, 4952⟩) (⟨3125, 0, 4952⟩) (@Cash.Proof.epsR ℝ q11 q155) (@Eq.refl Bool true)
     let q396 := Cash.Proof.leaf ⟨0, 3125, 4952⟩ q264
     let q397 := Cash.Proof.leaf ⟨3125, 0, 4952⟩ q155
     have q398 := Cash.Proof.mulL _ _ _ _ _ _ q394 q395 (@Cash.Proof.aj ℝ q11 q396 q397)
     have q399 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨3125, 0, 4952⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q396 q397)
     have q400 := Cash.Proof.heqMul _ _ _ q392 (Cash.Proof.mulL _ _ _ _ _ _ q393 q398 q399)
     have q401 := @Cash.Proof.cLeaf ℝ q11 q266 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q402 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 (log q5⁻¹)) q401
     let q403 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
     have q404 := @Cash.Proof.cLeaf ℝ q11 q403 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q405 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 (log q5)) q404
     let q406 := Cash.Proof.leaf ⟨0, 1, 0⟩ q403
     have q407 := Cash.Proof.normSub _ _ _ _ _ q405 q402 (@Cash.Proof.ajs ℝ q11 q406 q267)
     have q408 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q407 (And.right (And.right (Cash.L.Rules.inv q5)))
     have q409 := @Cash.Proof.cLeaf ℝ q11 q403 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q410 := Cash.Proof.both _ _ _ _ _ _ _ q289 q409 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     let q411 := Cash.Proof.leaf ⟨1, 0, 0⟩ q403
     have q412 := @Cash.L.unpackD ℝ q11 (Cash.Proof.node q286 q411) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q410 (Cash.L.packD _ _ q408))
     have q413 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3125, 4952⟩) (⟨0, 3125, 4952⟩) (@Cash.Proof.epsR ℝ q11 q266) rfl
     have q414 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3125, 4952⟩) (⟨0, 3125, 4952⟩) (@Cash.Proof.epsR ℝ q11 q403) rfl
     have q415 := Cash.Proof.mulL _ _ _ _ _ _ q413 q414 (@Cash.Proof.aj ℝ _ _ _)
     let q417 := Cash.Proof.pre (log k.r) 1 Cash.Proof.eps
     let q418 := Cash.Proof.leaf ⟨1, 0, 0⟩ q417
     let q419 := Cash.Proof.node (Cash.Proof.node q237 q418) q406
     have q420 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q11 k.r) (@Cash.Proof.normAtom ℝ q11 (log k.r))
     have q421 := Cash.L.linkGiven _ _ _ q48 (@Cash.Proof.normAtom ℝ q11 (log q4))
     have q422 := Cash.L.linkGiven _ _ _ q274 (@Cash.Proof.normAtom ℝ q11 (log q5))
     have q423 := @Cash.Proof.cLeaf ℝ q11 q417 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q424 := Cash.Proof.both _ _ _ _ _ _ _ q235 q423 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q425 := Cash.Proof.left0 _ _ _ _ _ q424 (@Cash.Proof.azl ℝ q11 q411)
     have q426 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q420 q421 q422 q273 (@Cash.Proof.ajs ℝ q11 q418 q237) q425
     have q427 := @Cash.Proof.cLeaf ℝ q11 q417 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q428 := Cash.Proof.both _ _ _ _ _ _ _ q230 q427 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q429 := Cash.Proof.both _ _ _ _ _ _ _ q428 q409 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q430 := @Cash.L.weaken ℝ _ q309 2 3 rfl (Cash.L.refute _ _ q317)
     have q431 := @Cash.Proof.cLeaf ℝ q11 q304 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q432 := @Cash.Proof.cLeaf ℝ q11 q306 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q433 := Cash.Proof.both _ _ _ _ _ _ _ q431 q432 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q435 := fun (q416 : Cash.L.D q419 3) => Cash.L.orClash _ _ _ _ q426 (Cash.L.negD _ _ _ q433 q430) (Cash.L.negD _ _ _ q429 q416)
     have q436 := @Cash.L.unpackD ℝ q11 q419 Cash.Proof.Kind.eq (Cash.L.refute _ _ q435)
     have q437 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) (@Cash.Proof.epsR ℝ q11 q403) rfl
     have q438 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3125, 4952⟩) (⟨0, 3125, 4952⟩) (@Cash.Proof.epsR ℝ q11 q229) rfl
     have q439 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3125, 4952⟩) (⟨0, 3125, 4952⟩) (@Cash.Proof.epsR ℝ q11 q417) rfl
     have q440 := Cash.Proof.mulL _ _ _ _ _ _ q438 q439 (@Cash.Proof.aj ℝ _ _ _)
     let q441 := Cash.Proof.leaf ⟨0, 3125, 4952⟩ q229
     have q442 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q441 (Cash.Proof.leaf ⟨0, 3125, 4952⟩ q417)) (Cash.Proof.leaf ⟨3125, 0, 4952⟩ q403)
     have q443 := Cash.Proof.heqMul _ _ _ q436 (Cash.Proof.mulL _ _ _ _ _ _ q440 q437 q442)
     have q444 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q412 q415) q443 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q403 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
       (@Cash.Proof.aj ℝ _ _ _))
     let q446 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q103)) q381
     have q447 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q381
     have q448 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q449 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q104 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q104 q448 (@Cash.Proof.azl ℝ q11 q104)
     have q450 := Cash.Proof.both _ _ _ _ _ _ _ q449 q156 (@Cash.Proof.azr ℝ q11 q104)
     have q451 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q13 (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q130) (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q102) q110 q447 q450
     have q452 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q101) rfl
     have q453 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q11 (⟨3, 0, 0⟩) rfl) q452 q385
     have q454 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q455 := Cash.Proof.both _ _ _ _ _ _ _ q454 q119 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q456 := Cash.Proof.both _ _ _ _ _ _ _ q455 q387 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q458 := fun (q445 : Cash.L.D q446 3) => Cash.L.orClash _ _ _ _ q451 q453 (Cash.L.negD _ _ _ q456 q445)
     have q459 := @Cash.L.unpackD ℝ q11 q446 Cash.Proof.Kind.eq (Cash.L.refute _ _ q458)
     have q460 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3125, 4952⟩) (⟨0, 3125, 4952⟩) (@Cash.Proof.epsR ℝ q11 q155) rfl
     have q461 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3125, 4952⟩) (⟨0, 3125, 4952⟩) q25 rfl
     have q462 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) (@Cash.Proof.epsR ℝ q11 q103) rfl
     have q463 := Cash.Proof.mulL _ _ _ _ _ _ q461 q462 (@Cash.Proof.aj ℝ _ _ _)
     let q464 := Cash.Proof.leaf ⟨3125, 0, 4952⟩ q103
     let q465 := Cash.Proof.leaf ⟨0, 3125, 4952⟩ q155
     have q466 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3125, 4952⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q464) q465
     have q467 := Cash.Proof.heqMul _ _ _ q459 (Cash.Proof.mulL _ _ _ _ _ _ q463 q460 q466)
     have q468 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ q418 _ (@Cash.Proof.normAtom ℝ q11 (log k.r)) q427) (@Cash.Proof.normNeg ℝ _ _ q108 _ (@Cash.Proof.normAtom ℝ q11
       (log k.r⁻¹)) q188) (@Cash.Proof.aj ℝ _ _ _)) (And.right (And.right (Cash.L.Rules.inv k.r)))
     have q469 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ q418 q108 _ _ _ q423 q120 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) (Cash.L.packD _ _ q468)
     have q470 := @Cash.L.unpackD ℝ q11 (Cash.Proof.node q418 q108) Cash.Proof.Kind.eq q469
     have q471 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3125, 0, 4952⟩) (⟨3125, 0, 4952⟩) (@Cash.Proof.epsR ℝ q11 q417) rfl
     have q472 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3125, 0, 4952⟩) (⟨3125, 0, 4952⟩) (@Cash.Proof.epsR ℝ q11 q107) rfl
     have q473 := Cash.Proof.mulL _ _ _ _ _ _ q471 q472 (@Cash.Proof.aj ℝ _ _ _)
     have q474 := Cash.Proof.hadd _ _ _ _ _ q467 (Cash.Proof.heqMul _ _ _ q470 q473) (@Cash.Proof.both ℝ _ _ q465 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ q464 _ _ _ (@Cash.Proof.aj ℝ _ q464 _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ q465 _) (@Cash.Proof.aj ℝ _ _ _))
     have q475 := @Cash.Proof.cLeaf ℝ q11 q417 (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) rfl
     have q476 := @Cash.Proof.left1 ℝ _ q441 (Cash.Proof.leaf ⟨0, 3125, 4952⟩ q417) (Cash.Proof.leaf ⟨3125, 0, 4952⟩ q417) Cash.Proof.z q441 q475 (@Cash.Proof.azr ℝ q11 q441)
     have q477 := Cash.Proof.right1 _ _ _ _ _ q476 (@Cash.Proof.aj ℝ q11 q464 q441)
     let q478 := Cash.Proof.node q464 q441
     have q479 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨0, 3125, 4952⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q478
     let q480 := Cash.Proof.leaf ⟨0, 3125, 4952⟩ q266
     let q481 := Cash.Proof.leaf ⟨3125, 0, 4952⟩ q107
     let q482 := Cash.Proof.node q465 q481
     have q483 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3125, 4952⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q478) (Cash.Proof.node q480 q482)
     have q484 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q477 q479) (@Cash.Proof.aj ℝ q11 q480 q482) q483
     have q485 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q444 q474 q484
     have q486 := @Cash.Proof.cLeaf ℝ q11 q155 (⟨3125, 0, 4952⟩) (⟨0, 3125, 4952⟩) rfl
     have q487 := @Cash.Proof.right0 ℝ _ q465 q481 q397 Cash.Proof.z q481 q486 (@Cash.Proof.azl ℝ q11 q481)
     let q488 := Cash.Proof.node q480 q481
     have q489 := @Cash.Proof.right1 ℝ _ q480 q482 q397 q481 q488 q487 (@Cash.Proof.aj ℝ q11 q480 q481)
     have q490 := Cash.Proof.left1 _ _ _ _ _ q489 (@Cash.Proof.aj ℝ q11 q396 q488)
     have q491 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨3125, 0, 4952⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3125, 4952⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q492 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node (Cash.Proof.leaf ⟨3125, 0, 4952⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3125, 4952⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q478
     have q493 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨3125, 0, 4952⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3125, 4952⟩
       (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q478) (Cash.Proof.node q396 q488)
     have q494 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q491 q492) q490 q493
     have q495 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q400 q485 q494
     have q496 := @Cash.Proof.cLeaf ℝ q11 q103 (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) rfl
     have q497 := @Cash.Proof.cLeaf ℝ q11 q229 (⟨3125, 0, 4952⟩) (⟨0, 3125, 4952⟩) rfl
     have q498 := Cash.Proof.both _ _ _ _ _ _ _ q496 q497 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q499 := @Cash.Proof.aLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1828, 0, 4952⟩) (⟨3125, 0, 4952⟩) (⟨1, 0, 0⟩) rfl
     have q500 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3125, 4952⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q501 := @Cash.Proof.azr ℝ q11 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3125, 4952⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     have q502 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q499 q500) q498 q501
     have q503 := @Cash.Proof.cLeaf ℝ q11 q264 (⟨3125, 0, 4952⟩) (⟨0, 3125, 4952⟩) rfl
     have q504 := @Cash.Proof.cLeaf ℝ q11 q266 (⟨3125, 0, 4952⟩) (⟨0, 3125, 4952⟩) rfl
     have q505 := @Cash.Proof.cLeaf ℝ q11 q107 (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) rfl
     have q506 := Cash.Proof.both _ _ _ _ _ _ _ q504 q505 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q507 := @Cash.Proof.both ℝ _ q331 (Cash.Proof.node q332 q199) q396 q488 Cash.Proof.z Cash.Proof.z Cash.Proof.z q503 q506 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q510 := fun (q1 : ¬q6 ≤ q8 + q10) => have q251 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q250 (@Cash.Proof.negLE ℝ _ q6 _ q1) :); have q260 := (Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q251))
       (@Cash.Proof.hpos ℝ q11 (⟨3125, 0, 4952⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q257 q252 q259) :); have q261 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q238 q241) q260 (@Cash.Proof.right0 ℝ _ _ q258 _ _ _
       (@Cash.Proof.both ℝ _ _ _ q255 q256 _ _ _ (@Cash.Proof.aj ℝ _ _ q255) (@Cash.Proof.aj ℝ _ _ q256) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q258)) :);
       have q363 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q261 q348 (Cash.Proof.both _ _ _ _ _ _ _ q359 q361 q362) :); have q379 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q228 q363 q378 :);
       have q508 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q379 q495 (Cash.Proof.both _ _ _ _ _ _ _ q502 q507 q501) :); have q509 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q32 q508
       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q337 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) :); (Cash.Proof.hfalse q509 :)
     exact Classical.byContradiction q510)
  generalize log (3*k.base.L/k.r) = x, log (8/(v-u)) = y at *
  have j : x + y ≤ 2*x*y := by (set_option backward.isDefEq.respectTransparency false in
                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                have q5 := fun (q1 : ¬x + y ≤ 2 * x * y) => have q3 : ((2 * x * y) : ℝ) < (x + y) := ((not_le.mp q1) :);
                                  (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr b))) (sub_nonneg.mpr a)) + q3 + (mul_nonneg (sub_nonneg.mpr b) (le_of_lt
                                                     (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr a)))) : (0 : ℝ) < 0) :)
                                exact Classical.byContradiction q5)
  have n : 1 ≤ x*y := by (set_option backward.isDefEq.respectTransparency false in
                          have q4 := fun (q1 : ¬1 ≤ x * y) => have q2 : ((x * y) : ℝ) < 1 := ((not_le.mp q1) :);
                            (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr b))) (sub_nonneg.mpr a)) + q2 + b : (0 : ℝ) < 0) :)
                          exact Classical.byContradiction q4)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q10 := fun (q1 : ¬D * log (2 * Nat.cast k.base.L / (k.r * (v - u))) + rdLog K + 20 ≤ (3 * D + rdLog K + 20) * x * y) => have q4 : (0 : ℝ) ≤ (rdLog K) := ((@rdLog_nonneg _ _ qi2) :);
     have q6 : ((log (2 * Nat.cast k.base.L / (k.r * (v - u)))) : ℝ) ≤ (2 * x * y) := ((LE.le.trans i j) :);
     have q7 : (((3 * D + rdLog K + 20) * x * y) : ℝ) < (D * log (2 * Nat.cast k.base.L / (k.r * (v - u))) + rdLog K + 20) := ((not_le.mp q1) :); have q8 : (0 : ℝ) ≤ (rdLog K) := ((@rdLog_nonneg _ _ qi2) :);
     (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr q4) (sub_nonneg.mpr n)) + (3 / 2) * (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr d)))
                        (sub_nonneg.mpr q6)) + (3 / 2) * q7 + 10 * (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < (23 / 20)) (by norm_num : (0 : ℝ) < 1)) (mul_nonneg
                        (by norm_num : (0 : ℝ) ≤ (1 / 20)) (sub_nonneg.mpr q8))) (mul_nonneg (by norm_num : (0 : ℝ) ≤ (3 / 20)) (sub_nonneg.mpr d)))) (sub_nonneg.mpr n)) + 20 * n + (3 / 2) * d : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q10)

theorem seed [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] [Gaussian P] [Harvest P]
    [Destruction P] {ι : K →+* F} (gate : Encoder.SeedGate P ι D) (d : 1 ≤ D) :
    LP.Seed (k.region P ι) (k.starting K) (k.lag K D) := by
  have h : Tendsto (fun w : ℝ => w/k.base.L) atTop atTop :=
    tendsto_id.atTop_div_const (by (set_option backward.isDefEq.respectTransparency false in
                                    let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                    have q4 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                    have q5 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q5
                                    have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast k.base.m)) q6 (@Cash.Proof.ajs ℝ _ _ _)
                                    have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (And.left (mL k.base))
                                    have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q12 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q13 := Cash.Proof.both _ _ _ _ _ _ _ q5 q12 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q14 := Cash.L.negD _ _ 6 q13 (Cash.L.negD _ _ 5 q11 (Cash.L.packD _ _ q8))
                                    have q16 := fun (q2 : Cash.L.D (K := ℝ) (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (Nat.cast k.base.m) (nat_lit 1) Cash.Proof.eps)) (nat_lit 6)) =>
                                      Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                      (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q2 q4 q14 (@Cash.L.topD ℝ _ _) rfl
                                    have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                      (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q3 k.base.L)
                                    have q18 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast k.base.L) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast k.base.L) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast k.base.L)) q19
                                    have q21 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast k.base.L) 1 Cash.Proof.eps))
                                    have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q20 q21
                                    have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast k.base.L)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q3
                                      (Nat.cast k.base.m)) q10) (@Cash.Proof.ajs ℝ _ _ _)) (Lm k.base)
                                    have q26 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q12 q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q25)
                                    have q27 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps))
                                    have q28 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.L) 1 Cash.Proof.eps))
                                    have q29 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps))
                                    have q30 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q31 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                    have q32 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q33 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q35 := @Cash.L.topD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                      (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                                    have q37 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast k.base.L))) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (Cash.Proof.negLT _ _ _ q1) :); have q24 := (Cash.L.intersect _ 5 6
                                      (Cash.L.packD _ _ q17) (Cash.L.negD _ _ 5 q18 (Cash.L.packD _ _ q23)) :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ q27 q28 (Cash.Proof.left1 _ _ _ _ _ q18 q29) (Cash.Proof.left0 _ _ _ _ _ q30 q31) _ _ 6 7
                                                                                                                   (Cash.L.refute _ _ q16) q24 q26 (Cash.L.negD _ _ _ q34 q35) (@Eq.refl Bool true) :)
                                    exact Classical.byContradiction q37))
  filter_upwards [Wing.bounds P ι k.base.m,h.eventually (Wing.bounds P ι 1),
    h.eventually (k.low P ι),h.eventually (broad K)] with w high low start big
  refine ⟨fun v => (k.wing v).low.lot P ι (w/k.base.L), ?_,?_,?_⟩
  · exact ⟨w/k.base.L, fun u _ => ⟨high (k.wing u) rfl, (k.wing u).zero P ι w⟩⟩
  · intro v hv
    obtain ⟨l,mem,x,e⟩ := start v hv
    exact ⟨low _ rfl,l,mem,x,e.trans (k.affordable d)⟩
  · intro u hu v hv
    exact (k.widening hu.1 hv.1 hv.2).exchange gate d
      (k.budget d hu.1 hv.1 hv.2) (by (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
                                       have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                       have q16 := fun (q1 : ¬12 * (k.r * (v - u)) ≤ v - u) => have q3 : ((Wing.p k.base) : ℝ) ≤ 1 := ((And.right (And.right (spread k))) :); have q4 : (u : ℝ) < v := ((And.left hv) :);
                                         have q5 : ((Wing.p k.base) : ℝ) ≤ 1 := ((And.right (And.right (spread k))) :); have q6 : ((v - u) : ℝ) < (12 * (k.r * (v - u))) := ((not_le.mp q1) :); have q7 : (u : ℝ) < v := ((And.left hv) :);
                                         have q9 : (k.r : ℝ) ≤ (Wing.p k.base / 10000) := ((And.left (And.right (spread k))) :); have q10 : ((v - u) : ℝ) < (12 * (k.r * (v - u))) := ((not_le.mp q1) :);
                                         have q11 : (k.r : ℝ) ≤ (Wing.p k.base / 10000) := ((And.left (And.right (spread k))) :); have q12 : (u : ℝ) < v := ((And.left hv) :);
                                         have q13 : ((v - u) : ℝ) < (12 * (k.r * (v - u))) := ((not_le.mp q1) :); have q14 : (0 : ℝ) < k.r := ((And.left (spread k)) :);
                                         (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr q3) (le_of_lt (sub_pos.mpr q4))) + (2500 / 3) * (mul_nonneg (sub_nonneg.mpr q5) (le_of_lt (sub_pos.mpr q6))) + 10000 * (mul_nonneg
                                                            (le_of_lt (sub_pos.mpr q7)) (sub_nonneg.mpr q9)) + (25000000 / 3) * (mul_nonneg (le_of_lt (sub_pos.mpr q10)) (sub_nonneg.mpr q11)) + (2497 / 3) * q12 + (25000000 / 3) * (mul_pos
                                                            (sub_pos.mpr q13) (sub_pos.mpr q14)) : (0 : ℝ) < 0) :)
                                       exact Classical.byContradiction q16)) big w (by rw [k.L]; (set_option backward.isDefEq.respectTransparency false in
                                                                                                  let q2 : ℝ := Nat.cast k.base.L
                                                                                                  let q3 := q2 * (w / q2)
                                                                                                  let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                  let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)
                                                                                                  let q8 := q2⁻¹
                                                                                                  let q9 := Cash.Proof.pre q8 1 Cash.Proof.eps
                                                                                                  have q10 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q2))
                                                                                                  have q16 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                  have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q16
                                                                                                  have q18 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                                                                                  have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q17 q18
                                                                                                  have q23 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                                                                                  have q24 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                  have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q24
                                                                                                  have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k.base.m)) q25 (@Cash.Proof.ajs ℝ _ _ _)
                                                                                                  have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 (And.left (mL k.base))
                                                                                                  have q28 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                  have q29 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                  have q30 := Cash.Proof.both _ _ _ _ _ _ _ q28 q29 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                                  have q31 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                  have q32 := Cash.Proof.both _ _ _ _ _ _ _ q24 q31 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                                  have q33 := Cash.L.negD _ _ 6 q32 (Cash.L.negD _ _ 5 q30 (Cash.L.packD _ _ q27))
                                                                                                  have q35 := fun (q22 : Cash.L.D (K := ℝ) (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre
                                                                                                    (Nat.cast k.base.m) (nat_lit 1) Cash.Proof.eps)) (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _)
                                                                                                    (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                                                                                    (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q22 q23 q33 (@Cash.L.topD ℝ _ _) rfl
                                                                                                  have q36 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2)
                                                                                                    (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k.base.m)) q29) (@Cash.Proof.aj ℝ _ _ _)) (Lm k.base)
                                                                                                  have q37 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q16 q31 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (Cash.L.packD _ _ q36)
                                                                                                  have q38 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps))
                                                                                                  have q39 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 (log q2))
                                                                                                  have q40 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                  have q41 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps))
                                                                                                  have q42 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                  have q43 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                                                                    (Nat.cast k.base.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                                                                                  have q44 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                  have q45 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                                                                    (Nat.cast k.base.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                  have q46 := Cash.Proof.both _ _ _ _ _ _ _ q44 q45 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                                  have q47 := @Cash.L.topD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                                                    ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                                                                                                  have q49 := fun (q21 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) 6) =>
                                                                                                    Cash.L.OrderBox.conflict _ _ _ _ _ _ q38 q39 (Cash.Proof.left0 _ _ _ _ _ q40 q41) (Cash.Proof.left0 _ _ _ _ _ q42 q43) _ _ 6 7
                                                                                                    (Cash.L.refute _ _ q35) q21 q37 (Cash.L.negD _ _ _ q46 q47) (@Eq.refl Bool true)
                                                                                                  have q51 := fun (q15 : q2 ≤ 0) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 q15 :); have q50 := (Cash.L.intersect _ 5 2
                                                                                                    (Cash.L.packD _ _ q20) (Cash.L.negD _ _ _ q16 (Cash.L.refute _ _ q49)) :); (Cash.L.botD _ q50 :)
                                                                                                  have q52 := fun (q7 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) 6) => have q14 := (fun (q11 : 0 < q8) =>
                                                                                                    have q12 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q8)
                                                                                                    (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q11 :); (Cash.L.botD _
                                                                                                    (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q12) q7) :) :); (Or.elim (And.left q10) q14 q51 :)
                                                                                                  let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 q9)
                                                                                                  have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ w _ q9 _ 1 (@Cash.Proof.preL ℝ _ q2 _ q9 q9 1
                                                                                                    (@Cash.Proof.epsL ℝ _ q9))) rfl
                                                                                                  let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 (Cash.Proof.pre q2 1 q9))
                                                                                                  have q58 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre w 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                  have q59 := Cash.Proof.left1 _ _ _ _ _ q58 (@Cash.Proof.azr ℝ q4 q57)
                                                                                                  let q61 := Cash.Proof.node q57 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))
                                                                                                  have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log q2)) q44
                                                                                                  have q66 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                  have q67 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log q2⁻¹)) q66
                                                                                                  have q68 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                                    (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))
                                                                                                  have q69 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q65 q67 q68) (And.right (And.right
                                                                                                    (Cash.L.Rules.inv q2)))
                                                                                                  have q70 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                  have q71 := Cash.Proof.both _ _ _ _ _ _ _ q42 q70 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                                  let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)
                                                                                                  have q73 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                                                                    (log q2) 1 Cash.Proof.eps)) q72) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q71 (Cash.L.packD _ _ q69))
                                                                                                  let q75 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q54) 1 Cash.Proof.eps)
                                                                                                  let q76 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps)) q75) q72
                                                                                                  have q77 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q2 q2 _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 q2)
                                                                                                    (@Cash.Proof.normAtom ℝ _ q8)) (@Cash.Proof.normAtom ℝ q4 (log q2⁻¹))
                                                                                                  have q78 := Cash.Proof.preL w _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q9)
                                                                                                  have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 rfl
                                                                                                  have q80 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps)) q72
                                                                                                  have q81 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                  have q82 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q54) 1 Cash.Proof.eps))
                                                                                                  have q83 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q54) 1 Cash.Proof.eps))
                                                                                                  have q84 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q81 q82) q70 q83
                                                                                                  have q85 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q5) q77
                                                                                                    (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q54) q79 q80 q84
                                                                                                  have q95 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                  have q96 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q54) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                  have q97 := Cash.Proof.both _ _ _ _ _ _ _ q95 q96 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                                  have q98 := Cash.Proof.both _ _ _ _ _ _ _ q97 q66 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                                  have q102 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps)
                                                                                                  have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q102 (@Eq.refl Bool true)
                                                                                                  have q104 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg q54) 1 Cash.Proof.eps)
                                                                                                  have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q104 (@Eq.refl Bool true)
                                                                                                  have q106 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                    (Cash.Proof.pre (Cash.L.Lg q54) 1 Cash.Proof.eps))
                                                                                                  have q107 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)
                                                                                                  have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q107 (@Eq.refl Bool true)
                                                                                                  have q109 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps))
                                                                                                    (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q54) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                                                                    (log q2⁻¹) 1 Cash.Proof.eps))
                                                                                                  have q110 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q103 q105 q106) q108 q109
                                                                                                  let q112 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q57) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                                                    ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps))) q75
                                                                                                  have q113 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q39 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q54)
                                                                                                    (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q57) q55 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.both ℝ _ _ q75 _ _ _ _ _
                                                                                                    (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q42 (@Cash.Proof.azr ℝ _ _)) q96 (@Cash.Proof.azr ℝ _ _))
                                                                                                  have q120 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q54) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                  have q121 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps))
                                                                                                  have q122 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                                    (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))
                                                                                                  have q123 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q120 q121) q122
                                                                                                  have q124 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q57) 1 Cash.Proof.eps))
                                                                                                    (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                                                                    (Cash.L.Lg q5) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)))
                                                                                                  have q127 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q57) 1 Cash.Proof.eps))
                                                                                                  have q136 := fun (q60 : Cash.L.D q61 1) => have q94 := (fun (q86 : Cash.L.D q54 4) => have q89 := (fun (q87 : Cash.L.D q57 3) =>
                                                                                                    Cash.L.Product.conflict _ _ _ q55 _ _ _ (@Cash.L.topD ℝ _ _) q86 q87 rfl :); have q92 := (fun (q90 : Cash.L.D q5 3) =>
                                                                                                    Cash.L.Product.conflict _ _ _ q79 _ _ _ q90 (Cash.L.refute _ _ q52) q86 rfl :); (Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                                                    (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q57) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q5) q59 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q81
                                                                                                    (@Cash.Proof.azr ℝ _ _)) _ _ _ _ (Cash.L.refute _ _ q89) (Cash.L.refute _ _ q92) q60 (@Cash.L.topD ℝ _ _) rfl :) :); have q100 := (fun
                                                                                                    (q74 : Cash.L.D q76 3) => Cash.L.orClash _ _ _ _ q85 (Cash.L.refute _ _ q94) (Cash.L.negD _ _ _ q98 q74) :);
                                                                                                    have q101 := (@Cash.L.unpackD ℝ q4 q76 Cash.Proof.Kind.eq (Cash.L.refute _ _ q100) :); have q116 := (fun (q114 : Cash.L.D q57 4) =>
                                                                                                    Cash.L.Product.conflict _ _ _ q55 _ _ _ (Cash.L.refute _ _ q49) (Cash.L.refute _ _ q94) q114 rfl :); have q118 := (fun
                                                                                                    (q111 : Cash.L.D q112 3) => Cash.L.orClash _ _ _ _ q113 (Cash.L.refute _ _ q116) q111 :);
                                                                                                    have q119 := (@Cash.L.unpackD ℝ q4 q112 Cash.Proof.Kind.eq (Cash.L.refute _ _ q118) :); have q125 := (Cash.Proof.hadd _ _ _ _ _
                                                                                                    (Cash.Proof.heqMul _ _ _ q101 q110) q119 (Cash.Proof.right1 _ _ _ _ _ q123 q124) :);
                                                                                                    have q126 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q73 q125 (@Cash.Proof.both ℝ _ _ q72 _ _ _ _ _
                                                                                                    (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q44 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.right1 ℝ _ _ _ q72 _ _ q66 q121) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                                                    have q129 := (fun (q64 : Cash.L.D q57 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q57)
                                                                                                    (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q5) q59 (Cash.Proof.left1 _ _ _ _ _ q81 q127) _ _ _ 4 q64 (@Cash.L.topD ℝ q4 q5) q60
                                                                                                    (Cash.L.packD _ Cash.Proof.Kind.eq q126) (@Eq.refl Bool true) :); have q130 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q129)
                                                                                                    (Cash.L.refute _ _ q116) :); have q132 := (fun (q63 : Cash.L.D q54 6) => Cash.L.Product.conflict _ _ _ q55 _ _ _
                                                                                                    (Cash.L.refute _ _ q49) q63 q130 rfl :); have q134 := (fun (q62 : Cash.L.D q5 6) => Cash.L.Product.conflict _ _ _ q79 _ _ _ q62
                                                                                                    (Cash.L.refute _ _ q52) (Cash.L.refute _ _ q132) (@Eq.refl Bool true) :);
                                                                                                    (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q57) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q5) q59
                                                                                                       (Cash.Proof.left1 _ _ _ _ _ q81 q127) _ _ _ 4 (@Cash.L.topD ℝ q4 q57) (Cash.L.refute _ _ q134) q60
                                                                                                       (Cash.L.packD _ Cash.Proof.Kind.eq q126) (@Eq.refl Bool true) :)
                                                                                                  have q139 := Eq.trans (@Cash.Rules.div_rule ℝ q4 w q2) (@Cash.Proof.normMul ℝ _ w q8 q5 _ q54 (@Cash.Proof.normAtom ℝ _ w)
                                                                                                    (@Cash.Proof.normAtom ℝ _ q8) q79)
                                                                                                  have q140 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q139 q55
                                                                                                  have q141 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre w 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                  have q142 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 w) q141
                                                                                                  have q143 := @Cash.Proof.aj ℝ q4 q57 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))
                                                                                                  have q145 := fun (q138 : Cash.Proof.cmp Cash.Proof.Kind.gt w q3) => Cash.Proof.certify _ _ _ _
                                                                                                    (Cash.Proof.normSub _ _ _ _ _ q140 q142 q143) q138
                                                                                                  have q147 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre w 1 (Cash.Proof.pre q2 1 q9)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                  have q148 := @Cash.Proof.ajs ℝ q4 q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w 1 (Cash.Proof.pre q2 1 q9)))
                                                                                                  have q149 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 w) (Cash.Proof.normNeg _ _ _ q140 q147) q148
                                                                                                  have q150 := fun (q146 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 w) => Cash.Proof.certify _ _ _ _ q149 q146
                                                                                                  have q184 := fun (q1 : ¬w = q3) => have q152 := (fun (q137 : Cash.L.D q61 4) => Cash.L.orClash _ _ _ _ (Or.imp q145 q150
                                                                                                    (Cash.Proof.neCases _ _ _ q1)) (@Cash.L.weaken ℝ _ q61 4 6 rfl q137) (@Cash.L.negD ℝ _ q61 _ 5
                                                                                                    (@Cash.Proof.both ℝ _ q57 _ _ q5 _ _ _ q147 q58 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.L.weaken ℝ _ q61 4 5
                                                                                                    (@Eq.refl Bool true) q137)) :); have q153 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q136) (Cash.L.refute _ _ q152) :); have q163 := (fun
                                                                                                    (q155 : Cash.L.D q54 4) => have q158 := (fun (q156 : Cash.L.D q57 3) => Cash.L.Product.conflict _ _ _ q55 _ _ _
                                                                                                    (@Cash.L.topD ℝ _ _) q155 q156 rfl :); have q161 := (fun (q159 : Cash.L.D q5 3) => Cash.L.Product.conflict _ _ _ q79 _ _ _ q159
                                                                                                    (Cash.L.refute _ _ q52) q155 rfl :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q57)
                                                                                                    (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q5) q59 (Cash.Proof.left1 _ _ _ _ _ q81 q127) _ _ _ _ (Cash.L.refute _ _ q158)
                                                                                                    (Cash.L.refute _ _ q161) q153 (@Cash.L.topD ℝ _ _) rfl :) :); have q165 := (fun (q154 : Cash.L.D q76 3) => Cash.L.orClash _ _ _ _ q85
                                                                                                    (Cash.L.refute _ _ q163) (@Cash.L.negD ℝ _ q76 _ 3 q98 q154) :); have q166 := (@Cash.L.unpackD ℝ q4 q76 Cash.Proof.Kind.eq
                                                                                                    (Cash.L.refute _ _ q165) :); have q170 := (fun (q168 : Cash.L.D q57 4) => Cash.L.Product.conflict _ _ _ q55 _ _ _ (Cash.L.refute _ _ q49)
                                                                                                    (Cash.L.refute _ _ q163) q168 rfl :); have q172 := (fun (q167 : Cash.L.D q112 3) => Cash.L.orClash _ _ _ _ q113
                                                                                                    (Cash.L.refute _ _ q170) q167 :); have q173 := (@Cash.L.unpackD ℝ q4 q112 Cash.Proof.Kind.eq (Cash.L.refute _ _ q172) :);
                                                                                                    have q174 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q166 q110) q173 (Cash.Proof.right1 _ _ _ _ _ q123 q124) :);
                                                                                                    have q175 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q73 q174 (@Cash.Proof.both ℝ _ _ q72 _ _ _ _ _
                                                                                                    (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q44 q127) (@Cash.Proof.right1 ℝ _ _ _ q72 _ _ q66 q121) (@Cash.Proof.aj ℝ _ _ _)) :); have q177 := (fun
                                                                                                    (q56 : Cash.L.D q57 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q57)
                                                                                                    (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q5) q59 (Cash.Proof.left1 _ _ _ _ _ q81 q127) _ _ _ 4 q56 (@Cash.L.topD ℝ q4 q5) q153
                                                                                                    (Cash.L.packD _ Cash.Proof.Kind.eq q175) (@Eq.refl Bool true) :); have q178 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q177)
                                                                                                    (Cash.L.refute _ _ q170) :); have q180 := (fun (q53 : Cash.L.D q54 5) => Cash.L.Product.conflict _ _ _ q55 _ _ _
                                                                                                    (Cash.L.refute _ _ q49) q53 q178 rfl :); have q182 := (fun (q6 : Cash.L.D q5 5) => Cash.L.Product.conflict _ _ _
                                                                                                    (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ w _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ q6 (Cash.L.refute _ _ q52)
                                                                                                    (Cash.L.refute _ _ q180) rfl :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _)
                                                                                                                                        (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q5) (@Cash.Proof.left1 ℝ _ _ _ q5 _ _
                                                                                                                                        (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                                                                                                        (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ _ 4 (@Cash.L.topD ℝ _ _)
                                                                                                                                        (Cash.L.refute _ _ q182) q153 (Cash.L.packD _ Cash.Proof.Kind.eq q175) rfl :)
                                                                                                  exact Classical.byContradiction q184))

end Kite

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
