-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Gate.House
public import OAI.NumberTheory.EllipticRank.Gate.Cash.Company
public import OAI.NumberTheory.EllipticRank.Gate.Tag.Pass
public import OAI.NumberTheory.EllipticRank.Gate.Hinge.Winner
public import OAI.NumberTheory.EllipticRank.Gate.Hinge.Flat

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard}

open OAI.NumberTheory.RankCircuits.Spectrum

set_option maxHeartbeats 4000000 in
lemma nil_steady {a : Shape (t.g r)} (v : a.vol ≤ t.I.M) :
    (Pile.nil t r a).Steady t.I.dust := by
  intro h
  have e := (h.gear.turn_listen h.plus h.x).entropy
  change h.push.H ≤ _ at e
  have u : h.x.H = 0 := (h.left.steady _).trans (Pile.nil_e ..)
  have j : t.s^8*a.vol ≤ t.I.dust := by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := t.toDial
                                         let q3 := q2.s
                                         let q4 := q2.I
                                         let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                         let q7 : ℝ := Nat.cast q4.M
                                         let q8 := Cash.Proof.pre q7 100000 Cash.Proof.eps
                                         let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                         let q10 := Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps
                                         let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                         let q12 := Inv.Scale.H q4
                                         let q13 := Cash.Proof.pre (Real.log q12) 1 Cash.Proof.eps
                                         let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                                         let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 50000 Cash.Proof.eps)
                                         let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 25000 Cash.Proof.eps)
                                         let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 12500 Cash.Proof.eps)
                                         let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 6250 Cash.Proof.eps)
                                         let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 3125 Cash.Proof.eps)
                                         let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 3124 Cash.Proof.eps)
                                         let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 1562 Cash.Proof.eps)
                                         let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 781 Cash.Proof.eps)
                                         let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 780 Cash.Proof.eps)
                                         let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 390 Cash.Proof.eps)
                                         let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 195 Cash.Proof.eps)
                                         let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 194 Cash.Proof.eps)
                                         let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 97 Cash.Proof.eps)
                                         let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 96 Cash.Proof.eps)
                                         let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 48 Cash.Proof.eps)
                                         let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 24 Cash.Proof.eps)
                                         let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 12 Cash.Proof.eps)
                                         let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 6 Cash.Proof.eps)
                                         let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 3 Cash.Proof.eps)
                                         let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 2 Cash.Proof.eps)
                                         let q57 := Cash.Proof.pre q7 1 Cash.Proof.eps
                                         let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
                                         let q60 : ℝ := Nat.cast q4.G
                                         let q61 := Cash.Proof.pre q60 64 Cash.Proof.eps
                                         let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
                                         let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 8 Cash.Proof.eps)
                                         let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 4 Cash.Proof.eps)
                                         let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 2 Cash.Proof.eps)
                                         let q72 := Cash.Proof.pre q60 1 Cash.Proof.eps
                                         let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ q72
                                         let q75 := q4.L
                                         let q76 := Cash.Proof.pre q75 32 Cash.Proof.eps
                                         let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ q76
                                         let q79 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q75 16 Cash.Proof.eps)
                                         let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q75 8 Cash.Proof.eps)
                                         let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q75 4 Cash.Proof.eps)
                                         let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q75 2 Cash.Proof.eps)
                                         let q87 := Cash.Proof.pre q75 1 Cash.Proof.eps
                                         let q88 := Cash.Proof.leaf ⟨1, 0, 0⟩ q87
                                         have q89 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                         have q90 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                         have q91 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                         have q92 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl)
                                           (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q89 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q90 q91
                                         have q93 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                         have q94 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                         have q95 := Cash.L.assemble _ _ _ _ _ _ q92 q92 (@Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl) q93 q94
                                         have q96 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                         have q97 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                         have q98 := Cash.L.assemble _ _ _ _ _ _ q95 q96 (@Cash.Proof.hpos ℝ q6 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨15625, 0, 0⟩) rfl) q97 (@Cash.Proof.aj ℝ _ _ _)
                                         have q99 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                         have q100 := Cash.Proof.left0 _ _ _ _ _ q99 (@Cash.Proof.azl ℝ q6 q88)
                                         have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                         have q102 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
                                         have q103 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨1000000, 0, 0⟩) rfl) q101 q102
                                         have q104 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                         have q105 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 1000000) q104
                                         have q106 := @Cash.Proof.ajs ℝ q6 q88 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
                                         have q107 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q75) q105 q106
                                         have q108 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q107 (And.left (Dial.pay q2))
                                         have q109 := @Cash.Proof.cLeaf ℝ q6 q87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q110 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q88 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ q87) Cash.Proof.z Cash.Proof.z Cash.Proof.z q99 q109 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q111 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                         have q112 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ q6 q87) (@Eq.refl Bool true)
                                         have q113 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q87)
                                         have q114 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q111 q112 q113) (Cash.L.negD _ _ 5 q110 (Cash.L.packD _ _ q108))
                                         have q115 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q116 := @Cash.Proof.cLeaf ℝ q6 q87 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                         have q117 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q87) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                           ⟨1, 0, 999999⟩ q87) Cash.Proof.z Cash.Proof.z Cash.Proof.z q115 q116 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                         have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q87) rfl
                                         have q120 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q88
                                         have q121 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ q87) (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                           ⟨0, 1000000, 0⟩ Cash.Proof.eps) q88 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q88) q118 q119 q120
                                         have q122 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q6 (⟨1000000, 0, 0⟩) rfl) q121 (Cash.L.negD _ _ _ q117 q114)
                                         have q123 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                         have q124 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) q123 rfl
                                         have q125 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                         have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨6, 0, 0⟩) (⟨0, 1, 0⟩) q125 (@Eq.refl Bool true)
                                         have q127 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                           (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         let q128 := Cash.Proof.pre (Cash.L.Lg q88) 1 Cash.Proof.eps
                                         have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q128) (@Eq.refl Bool true)
                                         let q130 := Cash.Proof.leaf ⟨1, 0, 0⟩ q128
                                         have q131 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q130
                                         have q132 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q124 q126 q127) q129 q131
                                         have q133 := @Cash.Proof.cLeaf ℝ q6 q128 (⟨0, 1, 5⟩) (⟨1, 0, 5⟩) rfl
                                         have q134 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q135 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                                         have q136 := Cash.Proof.both _ _ _ _ _ _ _ q134 q135 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q137 := Cash.Proof.both _ _ _ _ _ _ _ q136 q133 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         let q138 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 5⟩
                                           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 5⟩ q128)
                                         have q139 := Cash.L.posScaleD _ _ _ 7 (@Cash.Proof.hpos ℝ q6 (⟨6, 0, 0⟩) rfl) q132 (Cash.L.negD _ _ _ q137 (@Cash.L.topD ℝ q6 q138))
                                         have q141 := fun (q86 : Cash.L.D q88 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q88) q98 q100 (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                           (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) _ _ _ _ q86 q103 q122 q139 rfl
                                         have q143 := fun (q84 : Cash.L.D q85 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q75 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q141) (Cash.L.refute _ _ q141) q84 rfl
                                         have q145 := fun (q82 : Cash.L.D q83 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q75 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q143) (Cash.L.refute _ _ q143) q82 rfl
                                         have q147 := fun (q80 : Cash.L.D q81 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q75 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q145) (Cash.L.refute _ _ q145) q80 rfl
                                         have q149 := fun (q78 : Cash.L.D q79 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q75 _ _ _ 8 8 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q147) (Cash.L.refute _ _ q147) q78 rfl
                                         have q151 := fun (q74 : Cash.L.D q77 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ q76 _ _ _ (@Cash.Proof.preB ℝ _ q75 _ _ _ 16 16 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q149) (Cash.L.refute _ _ q149) q74 rfl
                                         have q152 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q75)
                                         have q153 := Cash.Proof.preB q75 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q153 rfl
                                         have q155 := Cash.Proof.preB q75 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q155 rfl
                                         have q157 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q152 q154) q156
                                         have q158 := Cash.Proof.preB q75 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q159 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q158 rfl
                                         have q160 := Cash.Proof.preB q75 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q160 rfl
                                         have q162 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q157 q159) q161
                                         have q163 := Cash.Proof.preB q75 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q163 rfl
                                         have q165 := @Cash.Proof.cLeaf ℝ q6 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q166 := @Cash.Proof.normNeg ℝ _ (q75 ^ 32 :) q77 (Cash.Proof.leaf ⟨0, 1, 0⟩ q76) (Cash.Proof.powDouble _ _ _ _ q162 q164) q165
                                         have q167 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q60) q166 (@Cash.Proof.ajs ℝ _ q73 _)
                                         have q168 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q167 (And.left (And.right (Dial.pay q2)))
                                         have q169 := @Cash.Proof.cLeaf ℝ q6 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q170 := @Cash.Proof.cLeaf ℝ q6 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q171 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q76) q73 q77 (Cash.Proof.leaf ⟨0, 1, 0⟩ q72) Cash.Proof.z Cash.Proof.z Cash.Proof.z q169 q170 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q172 := @Cash.Proof.cLeaf ℝ q6 q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q173 := @Cash.Proof.both ℝ _ q77 (Cash.Proof.leaf ⟨0, 1, 0⟩ q72) (Cash.Proof.leaf ⟨0, 1, 0⟩ q76) q73 Cash.Proof.z Cash.Proof.z Cash.Proof.z q165 q172 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q174 := Cash.L.negD _ _ 6 q173 (Cash.L.negD _ _ 5 q171 (Cash.L.packD _ _ q168))
                                         have q175 := Cash.Proof.left0 _ _ _ _ _ q169 (@Cash.Proof.azl ℝ q6 q73)
                                         let q176 := Cash.Proof.pre (Cash.L.Lg q77) 1 Cash.Proof.eps
                                         have q177 := @Cash.Proof.cLeaf ℝ q6 q176 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         let q178 := Cash.Proof.pre (Cash.L.Lg q73) 1 Cash.Proof.eps
                                         let q179 := Cash.Proof.leaf ⟨1, 0, 0⟩ q178
                                         have q180 := Cash.Proof.left0 _ _ _ _ _ q177 (@Cash.Proof.azl ℝ q6 q179)
                                         have q181 := @Cash.Proof.cLeaf ℝ q6 q176 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q182 := @Cash.Proof.cLeaf ℝ q6 q178 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q183 := Cash.Proof.both _ _ _ _ _ _ _ q181 q182 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         let q184 := Cash.Proof.leaf ⟨1, 0, 0⟩ q176
                                         let q185 := Cash.Proof.node q184 (Cash.Proof.leaf ⟨0, 1, 0⟩ q178)
                                         have q187 := fun (q71 : Cash.L.D q73 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q73) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q77) q175 q180 _ _ 5 7 q71
                                           (Cash.L.refute _ _ q151) q174 (Cash.L.negD _ _ _ q183 (@Cash.L.topD ℝ q6 q185)) (@Eq.refl Bool true)
                                         have q189 := fun (q69 : Cash.L.D q70 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q60 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q187) (Cash.L.refute _ _ q187) q69 rfl
                                         have q191 := fun (q67 : Cash.L.D q68 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q60 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q189) (Cash.L.refute _ _ q189) q67 rfl
                                         have q193 := fun (q65 : Cash.L.D q66 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q60 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q191) (Cash.L.refute _ _ q191) q65 rfl
                                         have q195 := fun (q64 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 16 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                           (@Cash.Proof.preB ℝ _ q60 _ _ _ 8 8 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q193) (Cash.L.refute _ _ q193) q64 rfl
                                         have q197 := fun (q63 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 32 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                           (@Cash.Proof.preB ℝ _ q60 _ _ _ 16 16 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q195) (Cash.L.refute _ _ q195) q63 rfl
                                         have q199 := fun (q59 : Cash.L.D q62 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ q61 _ _ _ (@Cash.Proof.preB ℝ _ q60 _ _ _ 32 32 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q197) (Cash.L.refute _ _ q197) q59 rfl
                                         have q200 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q60)
                                         have q201 := Cash.Proof.preB q60 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q201 rfl
                                         have q203 := Cash.Proof.preB q60 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q203 rfl
                                         have q205 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q200 q202) q204
                                         have q206 := Cash.Proof.preB q60 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q207 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q206 rfl
                                         have q208 := Cash.Proof.preB q60 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q208 rfl
                                         have q210 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q205 q207) q209
                                         have q211 := Cash.Proof.preB q60 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q212 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q211 rfl
                                         have q213 := Cash.Proof.preB q60 _ _ _ 32 32 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q213 rfl
                                         have q215 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q210 q212) q214
                                         have q216 := @Cash.Proof.cLeaf ℝ q6 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q217 := @Cash.Proof.normNeg ℝ _ (q60 ^ 64 :) q62 (Cash.Proof.leaf ⟨0, 1, 0⟩ q61) q215 q216
                                         have q218 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q7) q217 (@Cash.Proof.ajs ℝ _ q58 _)
                                         have q219 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q218 (And.left (And.right (And.right (Dial.pay q2))))
                                         have q220 := @Cash.Proof.cLeaf ℝ q6 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q221 := @Cash.Proof.cLeaf ℝ q6 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q222 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q61) q58 q62 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) Cash.Proof.z Cash.Proof.z Cash.Proof.z q220 q221 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q223 := @Cash.Proof.cLeaf ℝ q6 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q224 := @Cash.Proof.left1 ℝ _ q62 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) q58 Cash.Proof.z q62 q223 (@Cash.Proof.azr ℝ q6 q62)
                                         let q225 := Cash.Proof.pre (Cash.L.Lg q58) 1 Cash.Proof.eps
                                         have q226 := @Cash.Proof.cLeaf ℝ q6 q225 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         let q227 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q62) 1 Cash.Proof.eps)
                                         have q228 := Cash.Proof.left1 _ _ _ _ _ q226 (@Cash.Proof.azr ℝ q6 q227)
                                         let q229 := Cash.Proof.leaf ⟨0, 1, 0⟩ q225
                                         have q231 := fun (q56 : Cash.L.D q58 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q62) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q58) q224 q228 _ _ 6 _
                                           (Cash.L.refute _ _ q199) q56 (Cash.L.negD _ _ 5 q222 (Cash.L.packD _ _ q219)) (@Cash.L.topD ℝ q6 (Cash.Proof.node q227 q229)) (@Eq.refl Bool true)
                                         have q233 := fun (q54 : Cash.L.D q55 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q231) (Cash.L.refute _ _ q231) q54 rfl
                                         have q235 := fun (q52 : Cash.L.D q53 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 2 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q233) (Cash.L.refute _ _ q231) q52 rfl
                                         have q237 := fun (q50 : Cash.L.D q51 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 3 3 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q235) (Cash.L.refute _ _ q235) q50 rfl
                                         have q239 := fun (q48 : Cash.L.D q49 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 6 6 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q237) (Cash.L.refute _ _ q237) q48 rfl
                                         have q241 := fun (q46 : Cash.L.D q47 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 12 12 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q239) (Cash.L.refute _ _ q239) q46 rfl
                                         have q243 := fun (q44 : Cash.L.D q45 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 24 24 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q241) (Cash.L.refute _ _ q241) q44 rfl
                                         have q245 := fun (q42 : Cash.L.D q43 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 48 48 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q243) (Cash.L.refute _ _ q243) q42 rfl
                                         have q247 := fun (q40 : Cash.L.D q41 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 96 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q245) (Cash.L.refute _ _ q231) q40 rfl
                                         have q249 := fun (q38 : Cash.L.D q39 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 97 97 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q247) (Cash.L.refute _ _ q247) q38 rfl
                                         have q251 := fun (q36 : Cash.L.D q37 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 194 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q249) (Cash.L.refute _ _ q231) q36 rfl
                                         have q253 := fun (q34 : Cash.L.D q35 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 195 195 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q251) (Cash.L.refute _ _ q251) q34 rfl
                                         have q255 := fun (q32 : Cash.L.D q33 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 390 390 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q253) (Cash.L.refute _ _ q253) q32 rfl
                                         have q257 := fun (q30 : Cash.L.D q31 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 780 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q255) (Cash.L.refute _ _ q231) q30 rfl
                                         have q259 := fun (q28 : Cash.L.D q29 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 781 781 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q257) (Cash.L.refute _ _ q257) q28 rfl
                                         have q261 := fun (q26 : Cash.L.D q27 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 1562 1562 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q259) (Cash.L.refute _ _ q259) q26 rfl
                                         have q263 := fun (q24 : Cash.L.D q25 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 3124 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q261) (Cash.L.refute _ _ q231) q24 rfl
                                         have q265 := fun (q22 : Cash.L.D q23 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 3125 3125 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q263) (Cash.L.refute _ _ q263) q22 rfl
                                         have q267 := fun (q20 : Cash.L.D q21 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 6250 6250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q265) (Cash.L.refute _ _ q265) q20 rfl
                                         have q269 := fun (q18 : Cash.L.D q19 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 12500 12500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q267) (Cash.L.refute _ _ q267) q18 rfl
                                         have q271 := fun (q16 : Cash.L.D q17 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 25000 25000 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q269) (Cash.L.refute _ _ q269) q16 rfl
                                         have q273 := fun (q15 : Cash.L.D q9 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ q8 _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 50000 50000 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                           (Cash.L.refute _ _ q271) (Cash.L.refute _ _ q271) q15 rfl
                                         have q274 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q7)
                                         have q275 := Cash.Proof.preB q7 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q276 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q275 rfl
                                         have q277 := Cash.Proof.preB q7 _ _ _ 2 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q278 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q277 rfl
                                         have q279 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q274 q276) (@Cash.Proof.normAtom ℝ q6 q7) q278
                                         have q280 := Cash.Proof.preB q7 _ _ _ 3 3 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q281 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q280 rfl
                                         have q282 := Cash.Proof.preB q7 _ _ _ 6 6 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q283 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q282 rfl
                                         have q284 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q279 q281) q283
                                         have q285 := Cash.Proof.preB q7 _ _ _ 12 12 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q286 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q285 rfl
                                         have q287 := Cash.Proof.preB q7 _ _ _ 24 24 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q288 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q287 rfl
                                         have q289 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q284 q286) q288
                                         have q290 := Cash.Proof.preB q7 _ _ _ 48 48 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q291 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q290 rfl
                                         have q292 := Cash.Proof.preB q7 _ _ _ 96 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q292 rfl
                                         have q294 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q289 q291) (@Cash.Proof.normAtom ℝ q6 q7) q293
                                         have q295 := Cash.Proof.preB q7 _ _ _ 97 97 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q296 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q295 rfl
                                         have q297 := Cash.Proof.preB q7 _ _ _ 194 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q298 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q297 rfl
                                         have q299 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q294 q296) (@Cash.Proof.normAtom ℝ q6 q7) q298
                                         have q300 := Cash.Proof.preB q7 _ _ _ 195 195 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q301 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q300 rfl
                                         have q302 := Cash.Proof.preB q7 _ _ _ 390 390 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q303 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q302 rfl
                                         have q304 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q299 q301) q303
                                         have q305 := Cash.Proof.preB q7 _ _ _ 780 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q306 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q305 rfl
                                         have q307 := Cash.Proof.powSucc _ _ _ _ _ q304 (@Cash.Proof.normAtom ℝ q6 q7) q306
                                         have q308 := Cash.Proof.preB q7 _ _ _ 781 781 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q309 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q308 rfl
                                         have q310 := Cash.Proof.preB q7 _ _ _ 1562 1562 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q311 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q310 rfl
                                         have q312 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q307 q309) q311
                                         have q313 := Cash.Proof.preB q7 _ _ _ 3124 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q314 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q313 rfl
                                         have q315 := Cash.Proof.powSucc _ _ _ _ _ q312 (@Cash.Proof.normAtom ℝ q6 q7) q314
                                         have q316 := Cash.Proof.preB q7 _ _ _ 3125 3125 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q317 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q316 rfl
                                         have q318 := Cash.Proof.preB q7 _ _ _ 6250 6250 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q319 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q318 rfl
                                         have q320 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q315 q317) q319
                                         have q321 := Cash.Proof.preB q7 _ _ _ 12500 12500 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q322 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q321 rfl
                                         have q323 := Cash.Proof.preB q7 _ _ _ 25000 25000 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q324 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q323 rfl
                                         have q325 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q320 q322) q324
                                         have q326 := Cash.Proof.preB q7 _ _ _ 50000 50000 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q327 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q326 rfl
                                         have q328 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q329 := @Cash.Proof.normNeg ℝ _ (q7 ^ 100000 :) q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) (Cash.Proof.powDouble _ _ _ _ q325 q327) q328
                                         have q330 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q12) q329 (@Cash.Proof.ajs ℝ _ _ _)
                                         have q331 := And.right (And.right (And.right (And.right (Dial.pay q2))))
                                         have q332 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q330 (And.left (And.right (And.right q331)))
                                         have q333 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         let q334 := Cash.Proof.pre q12 1 Cash.Proof.eps
                                         have q335 := @Cash.Proof.cLeaf ℝ q6 q334 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q336 := Cash.Proof.both _ _ _ _ _ _ _ q333 q335 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q338 := fun (q5 : Cash.L.D (Cash.Proof.node q11 q14) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q9) (@Cash.L.linkGiven ℝ _ _ q12 _ _
                                           (@Cash.Proof.normAtom ℝ _ q12) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left1 ℝ _ q9 _ _ _ q9 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q9)) (@Cash.Proof.left1 ℝ _ q11 q14 _ _ q11
                                           (@Cash.Proof.cLeaf ℝ _ q13 _ _ rfl) (@Cash.Proof.azr ℝ _ q11)) _ _ 6 _ (Cash.L.refute _ _ q273) (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 q336 (Cash.L.packD _ _ q332)) q5 rfl
                                         have q339 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q340 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q341 := Cash.Proof.both _ _ _ _ _ _ _ q339 q340 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         let q342 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                                         have q343 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q342) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q341 (Cash.L.refute _ _ q338))
                                         have q344 := @Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
                                         have q345 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q346 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                         have q347 := Cash.L.log2Upper _ _ q89 (Cash.Proof.left1 _ _ _ _ _ q345 q346)
                                         have q348 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                         have q349 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q123 rfl
                                         have q350 := Cash.Proof.mulL _ _ _ _ _ _ q348 q349 (@Cash.Proof.aj ℝ _ _ _)
                                         have q351 := Cash.L.posScaleD _ _ _ 1 q344 q350 (Cash.L.packD _ _ q347)
                                         have q352 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q351
                                         have q353 := @Cash.Proof.hpos ℝ q6 (⟨62537047937332216138370991798144, 0, 2550⟩) rfl
                                         have q354 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨62537047937332216138370991798144, 0, 2550⟩) (⟨62537047937332216138370991798144, 0, 2550⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                         have q355 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨62537047937332216138370991798144, 0, 2550⟩) (⟨0, 90221887702281843108057600000000, 2550⟩) q123 rfl
                                         have q356 := Cash.Proof.mulL _ _ _ _ _ _ q354 q355 (@Cash.Proof.aj ℝ _ _ _)
                                         let q357 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 39 Cash.Proof.eps)
                                         let q358 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 78 Cash.Proof.eps)
                                         have q359 := Cash.Proof.preB q60 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q360 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q359 rfl
                                         let q361 := Cash.Proof.pre (Cash.L.Lg q357) 1 Cash.Proof.eps
                                         have q362 := @Cash.Proof.aLeaf ℝ q6 q361 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q363 := @Cash.Proof.cLeaf ℝ q6 q361 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q364 := Cash.Proof.pre (Cash.L.Lg q358) 1 Cash.Proof.eps
                                         let q365 := Cash.Proof.leaf ⟨1, 0, 0⟩ q364
                                         have q366 := Cash.Proof.left1 _ _ _ _ _ q363 (@Cash.Proof.azr ℝ q6 q365)
                                         have q367 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q357) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q358) q360 q362 q366
                                         have q368 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10239871998720000, 0, 0⟩) (⟨10239871998720000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q364) (@Eq.refl Bool true)
                                         have q369 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨10239871998720000, 0, 0⟩) (⟨0, 20479743997440000, 0⟩) (@Cash.Proof.epsR ℝ q6 q361) (@Eq.refl Bool true)
                                         let q370 := Cash.Proof.leaf ⟨10239871998720000, 0, 0⟩ q364
                                         let q371 := Cash.Proof.leaf ⟨0, 20479743997440000, 0⟩ q361
                                         have q372 := Cash.Proof.mulL _ _ _ _ _ _ q368 q369 (@Cash.Proof.aj ℝ q6 q370 q371)
                                         have q373 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q367)) q372
                                         let q375 := Cash.Proof.pre (Cash.L.Lg q25) 1 Cash.Proof.eps
                                         let q376 := Cash.Proof.leaf ⟨1, 0, 0⟩ q375
                                         let q377 := Cash.Proof.pre (Cash.L.Lg q27) 1 Cash.Proof.eps
                                         let q378 := Cash.Proof.node (Cash.Proof.node q376 q229) (Cash.Proof.leaf ⟨0, 1, 0⟩ q377)
                                         let q379 := Cash.Proof.leaf ⟨1, 0, 0⟩ q377
                                         let q380 := Cash.Proof.leaf ⟨1, 0, 0⟩ q225
                                         have q381 := Cash.Proof.left1 _ _ _ _ _ q226 (@Cash.Proof.azr ℝ q6 q376)
                                         have q382 := @Cash.Proof.cLeaf ℝ q6 q377 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q383 := Cash.Proof.both _ _ _ _ _ _ _ q381 q382 (@Cash.Proof.azr ℝ q6 q376)
                                         have q384 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q27) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q58) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q25) q314
                                           (@Cash.Proof.ajs ℝ q6 q379 q380) q383
                                         have q385 := @Cash.L.weaken ℝ _ q25 1 3 rfl (Cash.L.refute _ _ q263)
                                         have q386 := fun (q374 : Cash.L.D q378 3) => Cash.L.orClash _ _ _ _ q384 q385 q374
                                         have q387 := @Cash.L.unpackD ℝ q6 q378 Cash.Proof.Kind.eq (Cash.L.refute _ _ q386)
                                         have q388 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q6 q377) rfl
                                         have q389 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q375) (@Eq.refl Bool true)
                                         have q390 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q6 q225) rfl
                                         let q391 := Cash.Proof.leaf ⟨32, 0, 0⟩ q375
                                         let q392 := Cash.Proof.leaf ⟨0, 32, 0⟩ q225
                                         have q393 := Cash.Proof.mulL _ _ _ _ _ _ q389 q390 (@Cash.Proof.aj ℝ q6 q391 q392)
                                         let q394 := Cash.Proof.leaf ⟨0, 32, 0⟩ q377
                                         have q395 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q391 q392) q394
                                         have q396 := Cash.Proof.heqMul _ _ _ q387 (Cash.Proof.mulL _ _ _ _ _ _ q393 q388 q395)
                                         have q397 := Cash.Proof.hadd _ _ _ _ _ q373 q396 (@Cash.Proof.right0 ℝ _ _ q394 _ _ _ (@Cash.Proof.both ℝ _ q370 q371 q391 q392 _ _ _ (@Cash.Proof.aj ℝ _ q370 q391) (@Cash.Proof.ajs ℝ _ q371 q392)
                                           (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q394))
                                         let q398 := Cash.Proof.node q370 q391
                                         have q399 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨62537047937332216138370991798144, 0, 2550⟩ Cash.Proof.eps) q398
                                         let q400 := Cash.Proof.node (Cash.Proof.leaf ⟨62537047937332216138370991798144, 0, 2550⟩ Cash.Proof.eps) q398
                                         have q401 := @Cash.Proof.aj ℝ q6 q400 (Cash.Proof.leaf ⟨0, 90221887702281843108057600000000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         let q402 := Cash.Proof.node q400 (Cash.Proof.leaf ⟨0, 90221887702281843108057600000000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         let q403 := Cash.Proof.node q392 q371
                                         have q404 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q399 q401) (@Cash.Proof.aj ℝ q6 q402 q403)
                                         have q405 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q402 q403) q394
                                         have q406 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ q352 q353 q356) q397 (Cash.Proof.right0 _ _ _ _ _ q404 q405)
                                         let q407 := Cash.Proof.pre (Cash.L.Lg q35) 1 Cash.Proof.eps
                                         have q408 := @Cash.Proof.aLeaf ℝ q6 q407 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q409 := @Cash.Proof.cLeaf ℝ q6 q407 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q410 := Cash.Proof.pre (Cash.L.Lg q33) 1 Cash.Proof.eps
                                         let q411 := Cash.Proof.leaf ⟨1, 0, 0⟩ q410
                                         have q412 := Cash.Proof.left1 _ _ _ _ _ q409 (@Cash.Proof.azr ℝ q6 q411)
                                         have q413 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q35) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q33) q303 q408 q412
                                         have q414 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q410) (@Eq.refl Bool true)
                                         have q415 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q6 q407) (@Eq.refl Bool true)
                                         let q416 := Cash.Proof.leaf ⟨128, 0, 0⟩ q410
                                         let q417 := Cash.Proof.leaf ⟨0, 256, 0⟩ q407
                                         have q418 := Cash.Proof.mulL _ _ _ _ _ _ q414 q415 (@Cash.Proof.aj ℝ q6 q416 q417)
                                         have q419 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q413)) q418
                                         have q420 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 90221887702281843108057600000000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q417
                                         let q421 := Cash.Proof.node q400 q416
                                         let q422 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 90221887702281843108057600000000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q417
                                         have q423 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q400 q416) q420 (@Cash.Proof.aj ℝ q6 q421 q422)
                                         let q424 := Cash.Proof.node q421 q422
                                         have q425 := Cash.Proof.left0 _ _ _ _ _ q423 (@Cash.Proof.aj ℝ q6 q424 q403)
                                         have q426 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q424 q403) q394
                                         have q427 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q406 q419 (Cash.Proof.left0 _ _ _ _ _ q425 q426)
                                         let q429 : ℝ := Nat.cast q2.N
                                         let q430 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q429 625 Cash.Proof.eps)
                                         let q431 := Cash.Proof.pre (Cash.L.Lg q430) 1 Cash.Proof.eps
                                         let q432 := Cash.Proof.leaf ⟨1, 0, 0⟩ q431
                                         let q433 := Cash.Proof.pre q429 1 Cash.Proof.eps
                                         let q434 := Cash.Proof.leaf ⟨1, 0, 0⟩ q433
                                         let q435 := Cash.Proof.pre (Cash.L.Lg q434) 1 Cash.Proof.eps
                                         let q436 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q429 624 Cash.Proof.eps)
                                         let q437 := Cash.Proof.pre (Cash.L.Lg q436) 1 Cash.Proof.eps
                                         let q438 := Cash.Proof.node (Cash.Proof.node q432 (Cash.Proof.leaf ⟨0, 1, 0⟩ q435)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q437)
                                         have q439 := Cash.Proof.preB q429 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q440 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q439 rfl
                                         let q441 := Cash.Proof.leaf ⟨1, 0, 0⟩ q437
                                         let q442 := Cash.Proof.leaf ⟨1, 0, 0⟩ q435
                                         have q443 := @Cash.Proof.cLeaf ℝ q6 q437 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q444 := @Cash.Proof.cLeaf ℝ q6 q435 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q445 := Cash.Proof.left1 _ _ _ _ _ q444 (@Cash.Proof.azr ℝ q6 q432)
                                         have q446 := Cash.Proof.both _ _ _ _ _ _ _ q445 q443 (@Cash.Proof.azr ℝ q6 q432)
                                         have q447 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q436) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q434)
                                           (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q430) q440 (@Cash.Proof.ajs ℝ q6 q441 q442) q446
                                         let q451 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q429 312 Cash.Proof.eps)
                                         let q453 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q429 156 Cash.Proof.eps)
                                         let q455 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q429 78 Cash.Proof.eps)
                                         let q457 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q429 39 Cash.Proof.eps)
                                         let q459 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q429 38 Cash.Proof.eps)
                                         let q461 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q429 19 Cash.Proof.eps)
                                         let q463 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q429 18 Cash.Proof.eps)
                                         let q465 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q429 9 Cash.Proof.eps)
                                         let q467 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q429 8 Cash.Proof.eps)
                                         let q469 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q429 4 Cash.Proof.eps)
                                         let q471 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q429 2 Cash.Proof.eps)
                                         let q474 := Cash.Proof.pre q60 10000 Cash.Proof.eps
                                         let q475 := Cash.Proof.leaf ⟨1, 0, 0⟩ q474
                                         let q477 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 5000 Cash.Proof.eps)
                                         let q479 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 2500 Cash.Proof.eps)
                                         let q481 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 1250 Cash.Proof.eps)
                                         let q483 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 625 Cash.Proof.eps)
                                         let q485 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 624 Cash.Proof.eps)
                                         let q487 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 312 Cash.Proof.eps)
                                         let q489 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 156 Cash.Proof.eps)
                                         let q493 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 38 Cash.Proof.eps)
                                         let q495 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 19 Cash.Proof.eps)
                                         let q497 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 18 Cash.Proof.eps)
                                         let q499 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 9 Cash.Proof.eps)
                                         have q500 := Cash.Proof.preB q60 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q501 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q500 rfl
                                         have q503 := fun (q498 : Cash.L.D q499 6) => Cash.L.Product.conflict _ _ _ q501 _ _ _ (Cash.L.refute _ _ q193) (Cash.L.refute _ _ q187) q498 (@Eq.refl Bool true)
                                         have q504 := Cash.Proof.preB q60 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q505 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q504 rfl
                                         have q507 := fun (q496 : Cash.L.D q497 6) => Cash.L.Product.conflict _ _ _ q505 _ _ _ (Cash.L.refute _ _ q503) (Cash.L.refute _ _ q503) q496 (@Eq.refl Bool true)
                                         have q508 := Cash.Proof.preB q60 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q509 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q508 rfl
                                         have q511 := fun (q494 : Cash.L.D q495 6) => Cash.L.Product.conflict _ _ _ q509 _ _ _ (Cash.L.refute _ _ q507) (Cash.L.refute _ _ q187) q494 (@Eq.refl Bool true)
                                         have q512 := Cash.Proof.preB q60 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q513 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q512 rfl
                                         have q515 := fun (q492 : Cash.L.D q493 6) => Cash.L.Product.conflict _ _ _ q513 _ _ _ (Cash.L.refute _ _ q511) (Cash.L.refute _ _ q511) q492 (@Eq.refl Bool true)
                                         have q516 := Cash.Proof.preB q60 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q517 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q516 rfl
                                         have q519 := fun (q491 : Cash.L.D q357 6) => Cash.L.Product.conflict _ _ _ q517 _ _ _ (Cash.L.refute _ _ q515) (Cash.L.refute _ _ q187) q491 (@Eq.refl Bool true)
                                         have q521 := fun (q490 : Cash.L.D q358 6) => Cash.L.Product.conflict _ _ _ q360 _ _ _ (Cash.L.refute _ _ q519) (Cash.L.refute _ _ q519) q490 rfl
                                         have q522 := Cash.Proof.preB q60 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q523 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q522 rfl
                                         have q525 := fun (q488 : Cash.L.D q489 6) => Cash.L.Product.conflict _ _ _ q523 _ _ _ (Cash.L.refute _ _ q521) (Cash.L.refute _ _ q521) q488 (@Eq.refl Bool true)
                                         have q526 := Cash.Proof.preB q60 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q527 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q526 rfl
                                         have q529 := fun (q486 : Cash.L.D q487 6) => Cash.L.Product.conflict _ _ _ q527 _ _ _ (Cash.L.refute _ _ q525) (Cash.L.refute _ _ q525) q486 (@Eq.refl Bool true)
                                         have q530 := Cash.Proof.preB q60 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q531 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q530 rfl
                                         have q533 := fun (q484 : Cash.L.D q485 6) => Cash.L.Product.conflict _ _ _ q531 _ _ _ (Cash.L.refute _ _ q529) (Cash.L.refute _ _ q529) q484 (@Eq.refl Bool true)
                                         have q534 := Cash.Proof.preB q60 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q535 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q534 rfl
                                         have q537 := fun (q482 : Cash.L.D q483 6) => Cash.L.Product.conflict _ _ _ q535 _ _ _ (Cash.L.refute _ _ q533) (Cash.L.refute _ _ q187) q482 (@Eq.refl Bool true)
                                         have q538 := Cash.Proof.preB q60 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q539 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q538 rfl
                                         have q541 := fun (q480 : Cash.L.D q481 6) => Cash.L.Product.conflict _ _ _ q539 _ _ _ (Cash.L.refute _ _ q537) (Cash.L.refute _ _ q537) q480 (@Eq.refl Bool true)
                                         have q542 := Cash.Proof.preB q60 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q543 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q542 rfl
                                         have q545 := fun (q478 : Cash.L.D q479 6) => Cash.L.Product.conflict _ _ _ q543 _ _ _ (Cash.L.refute _ _ q541) (Cash.L.refute _ _ q541) q478 (@Eq.refl Bool true)
                                         have q546 := Cash.Proof.preB q60 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q547 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q546 rfl
                                         have q549 := fun (q476 : Cash.L.D q477 6) => Cash.L.Product.conflict _ _ _ q547 _ _ _ (Cash.L.refute _ _ q545) (Cash.L.refute _ _ q545) q476 (@Eq.refl Bool true)
                                         have q550 := Cash.Proof.preB q60 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q551 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q550 rfl
                                         have q553 := fun (q473 : Cash.L.D q475 6) => Cash.L.Product.conflict _ _ _ q551 _ _ _ (Cash.L.refute _ _ q549) (Cash.L.refute _ _ q549) q473 (@Eq.refl Bool true)
                                         have q554 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q205 q207) (@Cash.Proof.normAtom ℝ q6 q60) q501
                                         have q555 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q554 q505) (@Cash.Proof.normAtom ℝ q6 q60) q509
                                         have q556 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q555 q513) (@Cash.Proof.normAtom ℝ q6 q60) q517
                                         have q557 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q556 q360) q523
                                         have q558 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q557 q527) q531
                                         have q559 := Cash.Proof.powSucc _ _ _ _ _ q558 (@Cash.Proof.normAtom ℝ q6 q60) q535
                                         have q560 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q559 q539) q543
                                         have q561 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q560 q547) q551
                                         have q562 := @Cash.Proof.cLeaf ℝ q6 q474 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q563 := @Cash.Proof.normNeg ℝ _ (q60 ^ 10000 :) q475 (Cash.Proof.leaf ⟨0, 1, 0⟩ q474) q561 q562
                                         have q564 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q429) q563 (@Cash.Proof.ajs ℝ _ q434 _)
                                         have q565 := And.left (And.right (And.right (And.right (Dial.pay q2))))
                                         have q566 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q564 q565
                                         have q567 := @Cash.Proof.cLeaf ℝ q6 q474 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q568 := @Cash.Proof.cLeaf ℝ q6 q433 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q569 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q474) q434 q475 (Cash.Proof.leaf ⟨0, 1, 0⟩ q433) Cash.Proof.z Cash.Proof.z Cash.Proof.z q567 q568 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q570 := @Cash.Proof.cLeaf ℝ q6 q433 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q571 := @Cash.Proof.both ℝ _ q475 (Cash.Proof.leaf ⟨0, 1, 0⟩ q433) (Cash.Proof.leaf ⟨0, 1, 0⟩ q474) q434 Cash.Proof.z Cash.Proof.z Cash.Proof.z q562 q570 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q572 := Cash.L.negD _ _ 6 q571 (Cash.L.negD _ _ 5 q569 (Cash.L.packD _ _ q566))
                                         have q573 := Cash.Proof.left0 _ _ _ _ _ q567 (@Cash.Proof.azl ℝ q6 q434)
                                         let q574 := Cash.Proof.pre (Cash.L.Lg q475) 1 Cash.Proof.eps
                                         have q575 := @Cash.Proof.cLeaf ℝ q6 q574 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q576 := Cash.Proof.left1 _ _ _ _ _ q575 (@Cash.Proof.azr ℝ q6 q442)
                                         let q577 := Cash.Proof.node q442 (Cash.Proof.leaf ⟨0, 1, 0⟩ q574)
                                         have q579 := fun (q472 : Cash.L.D q434 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q434)
                                           (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q475) q573 q576 _ _ 5 _ q472 (Cash.L.refute _ _ q553) q572 (@Cash.L.topD ℝ q6 q577) (@Eq.refl Bool true)
                                         have q580 := Cash.Proof.preB q429 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q581 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q580 rfl
                                         have q583 := fun (q470 : Cash.L.D q471 6) => Cash.L.Product.conflict _ _ _ q581 _ _ _ (Cash.L.refute _ _ q579) (Cash.L.refute _ _ q579) q470 (@Eq.refl Bool true)
                                         have q584 := Cash.Proof.preB q429 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q585 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q584 rfl
                                         have q587 := fun (q468 : Cash.L.D q469 6) => Cash.L.Product.conflict _ _ _ q585 _ _ _ (Cash.L.refute _ _ q583) (Cash.L.refute _ _ q583) q468 (@Eq.refl Bool true)
                                         have q588 := Cash.Proof.preB q429 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q589 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q588 rfl
                                         have q591 := fun (q466 : Cash.L.D q467 6) => Cash.L.Product.conflict _ _ _ q589 _ _ _ (Cash.L.refute _ _ q587) (Cash.L.refute _ _ q587) q466 (@Eq.refl Bool true)
                                         have q592 := Cash.Proof.preB q429 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q593 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q592 rfl
                                         have q595 := fun (q464 : Cash.L.D q465 6) => Cash.L.Product.conflict _ _ _ q593 _ _ _ (Cash.L.refute _ _ q591) (Cash.L.refute _ _ q579) q464 (@Eq.refl Bool true)
                                         have q596 := Cash.Proof.preB q429 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q597 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q596 rfl
                                         have q599 := fun (q462 : Cash.L.D q463 6) => Cash.L.Product.conflict _ _ _ q597 _ _ _ (Cash.L.refute _ _ q595) (Cash.L.refute _ _ q595) q462 (@Eq.refl Bool true)
                                         have q600 := Cash.Proof.preB q429 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q601 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q600 rfl
                                         have q603 := fun (q460 : Cash.L.D q461 6) => Cash.L.Product.conflict _ _ _ q601 _ _ _ (Cash.L.refute _ _ q599) (Cash.L.refute _ _ q579) q460 (@Eq.refl Bool true)
                                         have q604 := Cash.Proof.preB q429 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q605 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q604 rfl
                                         have q607 := fun (q458 : Cash.L.D q459 6) => Cash.L.Product.conflict _ _ _ q605 _ _ _ (Cash.L.refute _ _ q603) (Cash.L.refute _ _ q603) q458 (@Eq.refl Bool true)
                                         have q608 := Cash.Proof.preB q429 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q609 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q608 rfl
                                         have q611 := fun (q456 : Cash.L.D q457 6) => Cash.L.Product.conflict _ _ _ q609 _ _ _ (Cash.L.refute _ _ q607) (Cash.L.refute _ _ q579) q456 (@Eq.refl Bool true)
                                         have q612 := Cash.Proof.preB q429 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q613 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q612 rfl
                                         have q615 := fun (q454 : Cash.L.D q455 6) => Cash.L.Product.conflict _ _ _ q613 _ _ _ (Cash.L.refute _ _ q611) (Cash.L.refute _ _ q611) q454 (@Eq.refl Bool true)
                                         have q616 := Cash.Proof.preB q429 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q617 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q616 rfl
                                         have q619 := fun (q452 : Cash.L.D q453 6) => Cash.L.Product.conflict _ _ _ q617 _ _ _ (Cash.L.refute _ _ q615) (Cash.L.refute _ _ q615) q452 (@Eq.refl Bool true)
                                         have q620 := Cash.Proof.preB q429 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q621 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q620 rfl
                                         have q623 := fun (q450 : Cash.L.D q451 6) => Cash.L.Product.conflict _ _ _ q621 _ _ _ (Cash.L.refute _ _ q619) (Cash.L.refute _ _ q619) q450 (@Eq.refl Bool true)
                                         have q624 := Cash.Proof.preB q429 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q625 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q624 rfl
                                         have q627 := fun (q449 : Cash.L.D q436 6) => Cash.L.Product.conflict _ _ _ q625 _ _ _ (Cash.L.refute _ _ q623) (Cash.L.refute _ _ q623) q449 (@Eq.refl Bool true)
                                         have q629 := fun (q448 : Cash.L.D q430 6) => Cash.L.Product.conflict _ _ _ q440 _ _ _ (Cash.L.refute _ _ q627) (Cash.L.refute _ _ q579) q448 rfl
                                         have q630 := @Cash.L.weaken ℝ _ q430 1 3 rfl (Cash.L.refute _ _ q629)
                                         have q631 := fun (q428 : Cash.L.D q438 3) => Cash.L.orClash _ _ _ _ q447 q630 q428
                                         have q632 := @Cash.L.unpackD ℝ q6 q438 Cash.Proof.Kind.eq (Cash.L.refute _ _ q631)
                                         have q633 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨127998399984, 0, 0⟩) (⟨0, 127998399984, 0⟩) (@Cash.Proof.epsR ℝ q6 q437) (@Eq.refl Bool true)
                                         have q634 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨127998399984, 0, 0⟩) (⟨127998399984, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q431) (@Eq.refl Bool true)
                                         have q635 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨127998399984, 0, 0⟩) (⟨0, 127998399984, 0⟩) (@Cash.Proof.epsR ℝ q6 q435) rfl
                                         let q636 := Cash.Proof.leaf ⟨127998399984, 0, 0⟩ q431
                                         let q637 := Cash.Proof.leaf ⟨0, 127998399984, 0⟩ q435
                                         have q638 := Cash.Proof.mulL _ _ _ _ _ _ q634 q635 (@Cash.Proof.aj ℝ q6 q636 q637)
                                         let q639 := Cash.Proof.leaf ⟨0, 127998399984, 0⟩ q437
                                         have q640 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q636 q637) q639
                                         have q641 := Cash.Proof.heqMul _ _ _ q632 (Cash.Proof.mulL _ _ _ _ _ _ q638 q633 q640)
                                         let q642 := Cash.Proof.pre (Cash.L.Lg q47) 1 Cash.Proof.eps
                                         have q643 := @Cash.Proof.aLeaf ℝ q6 q642 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q644 := @Cash.Proof.cLeaf ℝ q6 q642 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q645 := Cash.Proof.pre (Cash.L.Lg q45) 1 Cash.Proof.eps
                                         let q646 := Cash.Proof.leaf ⟨1, 0, 0⟩ q645
                                         have q647 := Cash.Proof.left1 _ _ _ _ _ q644 (@Cash.Proof.azr ℝ q6 q646)
                                         have q648 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q47) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q45) q288 q643 q647
                                         have q649 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2048, 0, 0⟩) (⟨2048, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q645) (@Eq.refl Bool true)
                                         have q650 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2048, 0, 0⟩) (⟨0, 4096, 0⟩) (@Cash.Proof.epsR ℝ q6 q642) (@Eq.refl Bool true)
                                         let q651 := Cash.Proof.leaf ⟨2048, 0, 0⟩ q645
                                         let q652 := Cash.Proof.leaf ⟨0, 4096, 0⟩ q642
                                         have q653 := Cash.Proof.mulL _ _ _ _ _ _ q649 q650 (@Cash.Proof.aj ℝ q6 q651 q652)
                                         have q654 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q648)) q653
                                         have q655 := Cash.Proof.hadd _ _ _ _ _ q641 q654 (@Cash.Proof.both ℝ _ _ q639 q651 q652 _ _ _ (@Cash.Proof.left0 ℝ _ q636 q637 q651 _ _ (@Cash.Proof.aj ℝ _ q636 q651) (@Cash.Proof.aj ℝ _ _ q637))
                                           (@Cash.Proof.aj ℝ _ q639 q652) (@Cash.Proof.aj ℝ _ _ _))
                                         let q656 := Cash.Proof.node q636 q651
                                         let q657 := Cash.Proof.node q421 q656
                                         have q658 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q421 q656) (@Cash.Proof.aj ℝ q6 q657 q637)
                                         let q659 := Cash.Proof.node q657 q637
                                         have q660 := Cash.Proof.left0 _ _ _ _ _ q658 (@Cash.Proof.aj ℝ q6 q659 q422)
                                         let q661 := Cash.Proof.node q659 q422
                                         have q662 := Cash.Proof.left0 _ _ _ _ _ q660 (@Cash.Proof.aj ℝ q6 q661 q403)
                                         let q663 := Cash.Proof.node q639 q652
                                         let q664 := Cash.Proof.node q663 q394
                                         have q665 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q661 q403) q664
                                         have q666 := Cash.Proof.both _ _ _ _ _ _ _ q662 (@Cash.Proof.ajs ℝ q6 q394 q663) q665
                                         have q667 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q427 q655 q666
                                         have q670 := fun (q668 : Cash.L.D q577 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q434) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q475) q573 q576 _ _ 5 _
                                           (@Cash.L.topD ℝ q6 q434) (Cash.L.refute _ _ q553) q572 q668 rfl
                                         have q671 := @Cash.L.unpackD ℝ q6 q577 Cash.Proof.Kind.ge (Cash.L.refute _ _ q670)
                                         have q672 := @Cash.Proof.hpos ℝ q6 (⟨79998999990000, 0, 0⟩) rfl
                                         have q673 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨79998999990000, 0, 0⟩) (⟨79998999990000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q435) rfl
                                         have q674 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨79998999990000, 0, 0⟩) (⟨0, 79998999990000, 0⟩) (@Cash.Proof.epsR ℝ q6 q574) (@Eq.refl Bool true)
                                         let q675 := Cash.Proof.leaf ⟨0, 79998999990000, 0⟩ q574
                                         have q676 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨79998999990000, 0, 0⟩ q435) q675
                                         have q677 := Cash.Proof.hmul _ _ _ _ _ q671 q672 (Cash.Proof.mulL _ _ _ _ _ _ q673 q674 q676)
                                         have q678 := @Cash.Proof.aLeaf ℝ q6 q435 (⟨0, 127998399984, 0⟩) (⟨79998999990000, 0, 0⟩) (⟨79871001590016, 0, 0⟩) rfl
                                         let q679 := Cash.Proof.leaf ⟨79871001590016, 0, 0⟩ q435
                                         have q680 := Cash.Proof.left1 _ _ _ _ _ q678 (@Cash.Proof.aj ℝ q6 q657 q679)
                                         have q681 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 90221887702281843108057600000000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q675
                                         let q682 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 90221887702281843108057600000000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q675
                                         have q683 := Cash.Proof.left0 _ _ _ _ _ q681 (@Cash.Proof.aj ℝ q6 q682 q417)
                                         let q684 := Cash.Proof.node q657 q679
                                         let q685 := Cash.Proof.node q682 q417
                                         have q686 := Cash.Proof.both _ _ _ _ _ _ _ q680 q683 (@Cash.Proof.aj ℝ q6 q684 q685)
                                         let q687 := Cash.Proof.node q684 q685
                                         have q688 := Cash.Proof.left0 _ _ _ _ _ q686 (@Cash.Proof.aj ℝ q6 q687 q403)
                                         have q689 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q687 q403) q664
                                         have q690 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q667 q677 (Cash.Proof.left0 _ _ _ _ _ q688 q689)
                                         have q691 := @Cash.Proof.aLeaf ℝ q6 q645 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q692 := @Cash.Proof.cLeaf ℝ q6 q645 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q693 := Cash.Proof.pre (Cash.L.Lg q43) 1 Cash.Proof.eps
                                         let q694 := Cash.Proof.leaf ⟨1, 0, 0⟩ q693
                                         have q695 := Cash.Proof.left0 _ _ _ _ _ q692 (@Cash.Proof.azl ℝ q6 q694)
                                         have q696 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q45) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q43) q291 q691 q695
                                         have q697 := @Cash.Proof.cLeaf ℝ q6 q693 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q698 := Cash.Proof.both _ _ _ _ _ _ _ q692 q697 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q699 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q645) rfl
                                         have q700 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q693) rfl
                                         let q701 := Cash.Proof.leaf ⟨0, 1, 1⟩ q693
                                         have q702 := Cash.Proof.mulL _ _ _ _ _ _ q699 q700 (@Cash.Proof.aj ℝ q6 q646 q701)
                                         have q703 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q702 (Cash.L.negD _ _ 4 q698 (Cash.L.packD _ _ q696))
                                         have q704 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q646 q701) Cash.Proof.Kind.eq q703
                                         have q705 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ q6 q645) rfl
                                         have q706 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2048, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q693) rfl
                                         let q707 := Cash.Proof.leaf ⟨0, 2048, 0⟩ q645
                                         let q708 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q693
                                         have q709 := Cash.Proof.mulL _ _ _ _ _ _ q705 q706 (@Cash.Proof.aj ℝ q6 q707 q708)
                                         have q710 := @Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
                                         have q711 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                         have q712 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         have q713 := Cash.L.log2Lower _ _ q89 (Cash.Proof.left0 _ _ _ _ _ q711 q712)
                                         have q714 := Cash.Proof.both _ _ _ _ _ _ _ q711 q134 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q715 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                         have q716 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q123 rfl
                                         have q717 := Cash.Proof.mulL _ _ _ _ _ _ q715 q716 (@Cash.Proof.aj ℝ _ _ _)
                                         have q718 := Cash.L.posScaleD _ _ _ 2 q710 q717 (Cash.L.negD _ _ 1 q714 (Cash.L.packD _ _ q713))
                                         have q719 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                         have q720 := Cash.Proof.both _ _ _ _ _ _ _ q115 q719 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q721 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q720 q718)
                                         have q722 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨62537047937332216138370991798144, 0, 2550⟩) (⟨0, 62537047937332216138370991798144, 2550⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                         have q723 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨62537047937332216138370991798144, 0, 2550⟩) (⟨90221889003908543836780800000000, 0, 2550⟩) q123 rfl
                                         have q724 := Cash.Proof.mulL _ _ _ _ _ _ q722 q723 (@Cash.Proof.aj ℝ _ _ _)
                                         have q725 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q704 q709) (Cash.Proof.hmul _ _ _ _ _ q721 q353 q724) (@Cash.Proof.both ℝ _ q707 q708 _ _ _ _ _
                                           (@Cash.Proof.ajs ℝ _ q707 _) (@Cash.Proof.aj ℝ _ q708 _) (@Cash.Proof.aj ℝ _ _ _))
                                         let q726 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 19 Cash.Proof.eps)
                                         let q727 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 38 Cash.Proof.eps)
                                         have q728 := Cash.Proof.preB q12 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q729 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q728 rfl
                                         let q730 := Cash.Proof.pre (Cash.L.Lg q726) 1 Cash.Proof.eps
                                         have q731 := @Cash.Proof.aLeaf ℝ q6 q730 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q732 := @Cash.Proof.cLeaf ℝ q6 q730 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q733 := Cash.Proof.pre (Cash.L.Lg q727) 1 Cash.Proof.eps
                                         let q734 := Cash.Proof.leaf ⟨1, 0, 0⟩ q733
                                         have q735 := Cash.Proof.left1 _ _ _ _ _ q732 (@Cash.Proof.azr ℝ q6 q734)
                                         have q736 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q726) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q727) q729 q731 q735
                                         have q737 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨204800000, 0, 0⟩) (⟨204800000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q733) (@Eq.refl Bool true)
                                         have q738 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨204800000, 0, 0⟩) (⟨0, 409600000, 0⟩) (@Cash.Proof.epsR ℝ q6 q730) (@Eq.refl Bool true)
                                         let q739 := Cash.Proof.leaf ⟨204800000, 0, 0⟩ q733
                                         let q740 := Cash.Proof.leaf ⟨0, 409600000, 0⟩ q730
                                         have q741 := Cash.Proof.mulL _ _ _ _ _ _ q737 q738 (@Cash.Proof.aj ℝ q6 q739 q740)
                                         have q742 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q736)) q741
                                         let q743 := Cash.Proof.pre (Cash.L.Lg q477) 1 Cash.Proof.eps
                                         have q744 := @Cash.Proof.aLeaf ℝ q6 q743 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q745 := @Cash.Proof.cLeaf ℝ q6 q743 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q746 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q574)
                                         have q747 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q477) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q475) q551 q744 (Cash.Proof.left1 _ _ _ _ _ q745 q746)
                                         have q748 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨79998999990000, 0, 0⟩) (⟨79998999990000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q574) rfl
                                         have q749 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨79998999990000, 0, 0⟩) (⟨0, 159997999980000, 0⟩) (@Cash.Proof.epsR ℝ q6 q743) (@Eq.refl Bool true)
                                         let q750 := Cash.Proof.leaf ⟨79998999990000, 0, 0⟩ q574
                                         let q751 := Cash.Proof.leaf ⟨0, 159997999980000, 0⟩ q743
                                         have q752 := Cash.Proof.mulL _ _ _ _ _ _ q748 q749 (@Cash.Proof.aj ℝ q6 q750 q751)
                                         have q753 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q747)) q752
                                         let q754 := Cash.Proof.pre (Cash.L.Lg q469) 1 Cash.Proof.eps
                                         have q755 := @Cash.Proof.aLeaf ℝ q6 q754 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q756 := @Cash.Proof.cLeaf ℝ q6 q754 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q757 := Cash.Proof.pre (Cash.L.Lg q467) 1 Cash.Proof.eps
                                         let q758 := Cash.Proof.leaf ⟨1, 0, 0⟩ q757
                                         have q759 := Cash.Proof.left1 _ _ _ _ _ q756 (@Cash.Proof.azr ℝ q6 q758)
                                         have q760 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q469) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q467) q589 q755 q759
                                         have q761 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8191897598976, 0, 0⟩) (⟨8191897598976, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q757) (@Eq.refl Bool true)
                                         have q762 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8191897598976, 0, 0⟩) (⟨0, 16383795197952, 0⟩) (@Cash.Proof.epsR ℝ q6 q754) (@Eq.refl Bool true)
                                         let q763 := Cash.Proof.leaf ⟨8191897598976, 0, 0⟩ q757
                                         let q764 := Cash.Proof.leaf ⟨0, 16383795197952, 0⟩ q754
                                         have q765 := Cash.Proof.mulL _ _ _ _ _ _ q761 q762 (@Cash.Proof.aj ℝ q6 q763 q764)
                                         have q766 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q760)) q765
                                         have q767 := Cash.Proof.hadd _ _ _ _ _ q753 q766 (@Cash.Proof.right0 ℝ _ q763 q764 _ _ _ (@Cash.Proof.left0 ℝ _ q750 q751 q763 _ _ (@Cash.Proof.aj ℝ _ q750 q763) (@Cash.Proof.aj ℝ _ _ q751))
                                           (@Cash.Proof.aj ℝ _ _ q764))
                                         let q768 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q429 2500 Cash.Proof.eps)
                                         let q769 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q429 5000 Cash.Proof.eps)
                                         have q770 := Cash.Proof.preB q429 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q771 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q770 rfl
                                         let q772 := Cash.Proof.pre (Cash.L.Lg q768) 1 Cash.Proof.eps
                                         have q773 := @Cash.Proof.aLeaf ℝ q6 q772 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q774 := @Cash.Proof.cLeaf ℝ q6 q772 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q775 := Cash.Proof.pre (Cash.L.Lg q769) 1 Cash.Proof.eps
                                         let q776 := Cash.Proof.leaf ⟨1, 0, 0⟩ q775
                                         have q777 := Cash.Proof.left1 _ _ _ _ _ q774 (@Cash.Proof.azr ℝ q6 q776)
                                         have q778 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q768) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q769) q771 q773 q777
                                         have q779 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨15999799998, 0, 0⟩) (⟨15999799998, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q775) (@Eq.refl Bool true)
                                         have q780 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨15999799998, 0, 0⟩) (⟨0, 31999599996, 0⟩) (@Cash.Proof.epsR ℝ q6 q772) (@Eq.refl Bool true)
                                         let q781 := Cash.Proof.leaf ⟨15999799998, 0, 0⟩ q775
                                         let q782 := Cash.Proof.leaf ⟨0, 31999599996, 0⟩ q772
                                         have q783 := Cash.Proof.mulL _ _ _ _ _ _ q779 q780 (@Cash.Proof.aj ℝ q6 q781 q782)
                                         have q784 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q778)) q783
                                         let q785 := Cash.Proof.node q750 q763
                                         let q786 := Cash.Proof.node q785 q781
                                         have q787 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q785 q781) (@Cash.Proof.aj ℝ q6 q786 q751)
                                         let q788 := Cash.Proof.node q786 q751
                                         have q789 := Cash.Proof.left0 _ _ _ _ _ q787 (@Cash.Proof.aj ℝ q6 q788 q764)
                                         have q790 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q788 q764) q782
                                         have q791 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q767 q784 (Cash.Proof.right0 _ _ _ _ _ q789 q790)
                                         let q792 := Cash.Proof.pre (Cash.L.Lg q81) 1 Cash.Proof.eps
                                         have q793 := @Cash.Proof.aLeaf ℝ q6 q792 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q794 := @Cash.Proof.cLeaf ℝ q6 q792 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q795 := Cash.Proof.pre (Cash.L.Lg q79) 1 Cash.Proof.eps
                                         let q796 := Cash.Proof.leaf ⟨1, 0, 0⟩ q795
                                         have q797 := Cash.Proof.left1 _ _ _ _ _ q794 (@Cash.Proof.azr ℝ q6 q796)
                                         have q798 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q81) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q79) q161 q793 q797
                                         have q799 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1599979999800000000, 0, 0⟩) (⟨1599979999800000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q795) (@Eq.refl Bool true)
                                         have q800 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1599979999800000000, 0, 0⟩) (⟨0, 3199959999600000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q792) (@Eq.refl Bool true)
                                         let q801 := Cash.Proof.leaf ⟨1599979999800000000, 0, 0⟩ q795
                                         let q802 := Cash.Proof.leaf ⟨0, 3199959999600000000, 0⟩ q792
                                         have q803 := Cash.Proof.mulL _ _ _ _ _ _ q799 q800 (@Cash.Proof.aj ℝ q6 q801 q802)
                                         have q804 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q798)) q803
                                         let q805 := Cash.Proof.node q786 q801
                                         have q806 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q786 q801) (@Cash.Proof.aj ℝ q6 q805 q751)
                                         let q807 := Cash.Proof.node q805 q751
                                         have q808 := Cash.Proof.left0 _ _ _ _ _ q806 (@Cash.Proof.aj ℝ q6 q807 q764)
                                         let q809 := Cash.Proof.node q782 q802
                                         have q810 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q807 q764) q809
                                         have q811 := Cash.Proof.both _ _ _ _ _ _ _ q808 (@Cash.Proof.aj ℝ q6 q782 q802) q810
                                         have q812 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q791 q804 q811
                                         let q813 := Cash.Proof.node q739 q805
                                         have q814 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q739 q805) (@Cash.Proof.aj ℝ q6 q813 q751)
                                         let q815 := Cash.Proof.node q813 q751
                                         have q816 := Cash.Proof.right0 _ _ _ _ _ q814 (@Cash.Proof.aj ℝ q6 q815 q764)
                                         let q817 := Cash.Proof.node q815 q764
                                         have q818 := Cash.Proof.right0 _ _ _ _ _ q816 (@Cash.Proof.aj ℝ q6 q817 q809)
                                         have q819 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q817 q809) q740
                                         have q820 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q742 q812 (Cash.Proof.left0 _ _ _ _ _ q818 q819)
                                         let q821 := Cash.Proof.pre (Cash.L.Lg q479) 1 Cash.Proof.eps
                                         have q822 := @Cash.Proof.aLeaf ℝ q6 q821 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q823 := @Cash.Proof.cLeaf ℝ q6 q821 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q824 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q743)
                                         have q825 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q479) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q477) q547 q822 (Cash.Proof.left1 _ _ _ _ _ q823 q824)
                                         have q826 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨159997999980000, 0, 0⟩) (⟨159997999980000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q743) rfl
                                         have q827 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨159997999980000, 0, 0⟩) (⟨0, 319995999960000, 0⟩) (@Cash.Proof.epsR ℝ q6 q821) (@Eq.refl Bool true)
                                         let q828 := Cash.Proof.leaf ⟨0, 319995999960000, 0⟩ q821
                                         have q829 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨159997999980000, 0, 0⟩ q743) q828
                                         have q830 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q825)) (Cash.Proof.mulL _ _ _ _ _ _ q826 q827 q829)
                                         have q831 := @Cash.Proof.aLeaf ℝ q6 q225 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q832 := @Cash.Proof.cLeaf ℝ q6 q225 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q833 := Cash.Proof.pre (Cash.L.Lg q55) 1 Cash.Proof.eps
                                         let q834 := Cash.Proof.leaf ⟨1, 0, 0⟩ q833
                                         have q835 := Cash.Proof.left1 _ _ _ _ _ q832 (@Cash.Proof.azr ℝ q6 q834)
                                         have q836 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q58) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q55) q276 q831 q835
                                         have q837 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32768, 0, 0⟩) (⟨32768, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q833) (@Eq.refl Bool true)
                                         have q838 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32768, 0, 0⟩) (⟨0, 65536, 0⟩) (@Cash.Proof.epsR ℝ q6 q225) rfl
                                         let q839 := Cash.Proof.leaf ⟨32768, 0, 0⟩ q833
                                         let q840 := Cash.Proof.leaf ⟨0, 65536, 0⟩ q225
                                         have q841 := Cash.Proof.mulL _ _ _ _ _ _ q837 q838 (@Cash.Proof.aj ℝ q6 q839 q840)
                                         have q842 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q836)) q841
                                         have q843 := Cash.Proof.hadd _ _ _ _ _ q830 q842 (@Cash.Proof.both ℝ _ _ q828 q839 q840 _ _ _ (@Cash.Proof.aj ℝ _ _ q839) (@Cash.Proof.ajs ℝ _ q828 q840) (@Cash.Proof.aj ℝ _ _ _))
                                         have q844 := @Cash.Proof.cLeaf ℝ q6 q743 (⟨0, 159997999980000, 0⟩) (⟨159997999980000, 0, 0⟩) rfl
                                         have q845 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨159997999980000, 0, 0⟩ q743) q839 q751 Cash.Proof.z q839 q844 (@Cash.Proof.azl ℝ q6 q839)
                                         have q846 := Cash.Proof.left1 _ _ _ _ _ q845 (@Cash.Proof.aj ℝ q6 q813 q839)
                                         let q847 := Cash.Proof.node q813 q839
                                         have q848 := Cash.Proof.left0 _ _ _ _ _ q846 (@Cash.Proof.aj ℝ q6 q847 q764)
                                         let q849 := Cash.Proof.node q840 q782
                                         let q850 := Cash.Proof.node q802 q828
                                         have q851 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q782 q840) (@Cash.Proof.aj ℝ q6 q802 q828) (@Cash.Proof.aj ℝ q6 q849 q850)
                                         let q852 := Cash.Proof.node q847 q764
                                         let q853 := Cash.Proof.node q849 q850
                                         have q854 := Cash.Proof.both _ _ _ _ _ _ _ q848 q851 (@Cash.Proof.aj ℝ q6 q852 q853)
                                         have q855 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q852 q853) q740
                                         have q856 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q820 q843 (Cash.Proof.left0 _ _ _ _ _ q854 q855)
                                         let q857 := Cash.Proof.node q708 (Cash.Proof.leaf ⟨90221889003908543836780800000000, 0, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         let q858 := Cash.Proof.node q857 q847
                                         have q859 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q857 q847) (@Cash.Proof.aj ℝ q6 q858 q764)
                                         let q860 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 62537047937332216138370991798144, 2550⟩ Cash.Proof.eps) q707
                                         let q861 := Cash.Proof.node q858 q764
                                         have q862 := Cash.Proof.left1 _ _ _ _ _ q859 (@Cash.Proof.aj ℝ q6 q860 q861)
                                         let q863 := Cash.Proof.node q860 q861
                                         have q864 := Cash.Proof.right0 _ _ _ _ _ q862 (@Cash.Proof.aj ℝ q6 q863 q853)
                                         have q865 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q863 q853) q740
                                         have q866 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q725 q856 (Cash.Proof.right0 _ _ _ _ _ q864 q865)
                                         let q867 := Cash.Proof.pre (Cash.L.Lg q37) 1 Cash.Proof.eps
                                         have q868 := @Cash.Proof.aLeaf ℝ q6 q867 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q869 := @Cash.Proof.cLeaf ℝ q6 q867 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q870 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q407)
                                         have q871 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q37) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q35) q301 q868 (Cash.Proof.left1 _ _ _ _ _ q869 q870)
                                         have q872 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q407) rfl
                                         have q873 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨256, 0, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q6 q867) (@Eq.refl Bool true)
                                         let q874 := Cash.Proof.leaf ⟨256, 0, 0⟩ q407
                                         let q875 := Cash.Proof.leaf ⟨0, 512, 0⟩ q867
                                         have q876 := Cash.Proof.mulL _ _ _ _ _ _ q872 q873 (@Cash.Proof.aj ℝ q6 q874 q875)
                                         have q877 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q871)) q876
                                         let q878 := Cash.Proof.pre (Cash.L.Lg q495) 1 Cash.Proof.eps
                                         have q879 := @Cash.Proof.aLeaf ℝ q6 q878 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q880 := @Cash.Proof.cLeaf ℝ q6 q878 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q881 := Cash.Proof.pre (Cash.L.Lg q493) 1 Cash.Proof.eps
                                         let q882 := Cash.Proof.leaf ⟨1, 0, 0⟩ q881
                                         have q883 := Cash.Proof.left1 _ _ _ _ _ q880 (@Cash.Proof.azr ℝ q6 q882)
                                         have q884 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q495) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q493) q513 q879 q883
                                         have q885 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20479743997440000, 0, 0⟩) (⟨20479743997440000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q881) (@Eq.refl Bool true)
                                         have q886 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨20479743997440000, 0, 0⟩) (⟨0, 40959487994880000, 0⟩) (@Cash.Proof.epsR ℝ q6 q878) (@Eq.refl Bool true)
                                         let q887 := Cash.Proof.leaf ⟨20479743997440000, 0, 0⟩ q881
                                         let q888 := Cash.Proof.leaf ⟨0, 40959487994880000, 0⟩ q878
                                         have q889 := Cash.Proof.mulL _ _ _ _ _ _ q885 q886 (@Cash.Proof.aj ℝ q6 q887 q888)
                                         have q890 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q884)) q889
                                         have q891 := Cash.Proof.hadd _ _ _ _ _ q877 q890 (@Cash.Proof.both ℝ _ q874 q875 q887 q888 _ _ _ (@Cash.Proof.aj ℝ _ q874 q887) (@Cash.Proof.aj ℝ _ q875 q888) (@Cash.Proof.aj ℝ _ _ _))
                                         let q892 := Cash.Proof.pre (Cash.L.Lg q471) 1 Cash.Proof.eps
                                         have q893 := @Cash.Proof.aLeaf ℝ q6 q892 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q894 := @Cash.Proof.cLeaf ℝ q6 q892 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q895 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q754)
                                         have q896 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q471) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q469) q585 q893 (Cash.Proof.left1 _ _ _ _ _ q894 q895)
                                         have q897 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16383795197952, 0, 0⟩) (⟨16383795197952, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q754) rfl
                                         have q898 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16383795197952, 0, 0⟩) (⟨0, 32767590395904, 0⟩) (@Cash.Proof.epsR ℝ q6 q892) (@Eq.refl Bool true)
                                         let q899 := Cash.Proof.leaf ⟨16383795197952, 0, 0⟩ q754
                                         let q900 := Cash.Proof.leaf ⟨0, 32767590395904, 0⟩ q892
                                         have q901 := Cash.Proof.mulL _ _ _ _ _ _ q897 q898 (@Cash.Proof.aj ℝ q6 q899 q900)
                                         have q902 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q896)) q901
                                         let q904 := Cash.Proof.pre (Shape.vol a) 1 Cash.Proof.eps
                                         let q905 := Cash.Proof.pre q3 8 q904
                                         let q906 := Cash.Proof.leaf ⟨1, 0, 0⟩ q905
                                         let q907 := Cash.Proof.pre (Cash.L.Lg q906) 1 Cash.Proof.eps
                                         let q908 := Cash.Proof.leaf ⟨1, 0, 0⟩ q907
                                         let q909 := q12⁻¹
                                         let q910 := Cash.Proof.pre (Real.log q909) 1 Cash.Proof.eps
                                         let q911 := Cash.Proof.leaf ⟨0, 1, 0⟩ q910
                                         let q912 := Cash.Proof.node q908 q911
                                         let q914 := Cash.Proof.pre q909 1 Cash.Proof.eps
                                         let q915 := Cash.Proof.leaf ⟨1, 0, 0⟩ q914
                                         have q916 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q12))
                                         have q918 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q919 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q12 q12 _ q915 (@Cash.Proof.normAtom ℝ q6 q12) (@Cash.Proof.normAtom ℝ q6 q12) (@Cash.Proof.normAtom ℝ _ q909)) q918
                                           (@Cash.Proof.azr ℝ q6 q915)
                                         let q926 := Cash.Proof.leaf ⟨1, 0, 0⟩ q334
                                         have q927 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q12) (@Cash.Proof.normAtom ℝ q6 (Real.log q12))
                                         let q929 := q2.n
                                         let q930 : ℝ := Cash.Proof.pre (Nat.cast q929) 1 Cash.Proof.eps
                                         let q931 := Cash.Proof.leaf ⟨1, 0, 0⟩ q930
                                         let q933 := Cash.Proof.pre q429 10000 Cash.Proof.eps
                                         let q934 := Cash.Proof.leaf ⟨1, 0, 0⟩ q933
                                         let q938 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q429 1250 Cash.Proof.eps)
                                         have q939 := Cash.Proof.preB q429 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q940 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q939 rfl
                                         have q942 := fun (q937 : Cash.L.D q938 6) => Cash.L.Product.conflict _ _ _ q940 _ _ _ (Cash.L.refute _ _ q629) (Cash.L.refute _ _ q629) q937 (@Eq.refl Bool true)
                                         have q943 := Cash.Proof.preB q429 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q944 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q943 rfl
                                         have q946 := fun (q936 : Cash.L.D q768 6) => Cash.L.Product.conflict _ _ _ q944 _ _ _ (Cash.L.refute _ _ q942) (Cash.L.refute _ _ q942) q936 (@Eq.refl Bool true)
                                         have q948 := fun (q935 : Cash.L.D q769 6) => Cash.L.Product.conflict _ _ _ q771 _ _ _ (Cash.L.refute _ _ q946) (Cash.L.refute _ _ q946) q935 rfl
                                         have q949 := Cash.Proof.preB q429 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q950 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q949 rfl
                                         have q952 := fun (q932 : Cash.L.D q934 6) => Cash.L.Product.conflict _ _ _ q950 _ _ _ (Cash.L.refute _ _ q948) (Cash.L.refute _ _ q948) q932 (@Eq.refl Bool true)
                                         have q953 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q429)
                                         have q954 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q953 q581) q585
                                         have q955 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q954 q589) (@Cash.Proof.normAtom ℝ q6 q429) q593
                                         have q956 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q955 q597) (@Cash.Proof.normAtom ℝ q6 q429) q601
                                         have q957 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q956 q605) (@Cash.Proof.normAtom ℝ q6 q429) q609
                                         have q958 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q957 q613) q617
                                         have q959 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q958 q621) q625
                                         have q960 := Cash.Proof.powSucc _ _ _ _ _ q959 (@Cash.Proof.normAtom ℝ q6 q429) q440
                                         have q961 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q960 q940) q944
                                         have q962 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q961 q771) q950
                                         have q963 := @Cash.Proof.cLeaf ℝ q6 q933 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q964 := @Cash.Proof.normNeg ℝ _ (q429 ^ 10000 :) q934 (Cash.Proof.leaf ⟨0, 1, 0⟩ q933) q962 q963
                                         have q965 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast q929)) q964 (@Cash.Proof.ajs ℝ _ q931 _)
                                         have q966 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q965 (And.left q331)
                                         have q967 := @Cash.Proof.cLeaf ℝ q6 q933 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q968 := @Cash.Proof.cLeaf ℝ q6 q930 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q969 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q933) q931 q934 (Cash.Proof.leaf ⟨0, 1, 0⟩ q930) Cash.Proof.z Cash.Proof.z Cash.Proof.z q967 q968 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q970 := @Cash.Proof.cLeaf ℝ q6 q930 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q971 := @Cash.Proof.both ℝ _ q934 (Cash.Proof.leaf ⟨0, 1, 0⟩ q930) (Cash.Proof.leaf ⟨0, 1, 0⟩ q933) q931 Cash.Proof.z Cash.Proof.z Cash.Proof.z q963 q970 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q972 := Cash.L.negD _ _ 6 q971 (Cash.L.negD _ _ 5 q969 (Cash.L.packD _ _ q966))
                                         have q973 := Cash.Proof.left0 _ _ _ _ _ q967 (@Cash.Proof.azl ℝ q6 q931)
                                         let q974 := Cash.Proof.pre (Cash.L.Lg q934) 1 Cash.Proof.eps
                                         have q975 := @Cash.Proof.cLeaf ℝ q6 q974 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         let q976 := Cash.Proof.pre (Cash.L.Lg q931) 1 Cash.Proof.eps
                                         let q977 := Cash.Proof.leaf ⟨1, 0, 0⟩ q976
                                         have q978 := Cash.Proof.left1 _ _ _ _ _ q975 (@Cash.Proof.azr ℝ q6 q977)
                                         let q979 := Cash.Proof.node q977 (Cash.Proof.leaf ⟨0, 1, 0⟩ q974)
                                         have q981 := fun (q928 : Cash.L.D q931 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q931)
                                           (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q934) q973 q978 _ _ 5 _ q928 (Cash.L.refute _ _ q952) q972 (@Cash.L.topD ℝ q6 q979) (@Eq.refl Bool true)
                                         have q982 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q12 _ q926 _ _ (@Cash.Proof.normAtom ℝ q6 q12) (@Cash.Proof.normNeg ℝ _ _ q931 _ (@Cash.Proof.normAtom ℝ q6
                                           (Nat.cast q929)) q968) (@Cash.Proof.ajs ℝ _ q926 _)) (And.left (And.right q331))
                                         have q983 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ q926 q931 _ _ _ _ q970 q335 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.packD _ _ q982)
                                         have q984 := @Cash.Proof.cLeaf ℝ q6 q334 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q985 := @Cash.Proof.left1 ℝ _ q931 (Cash.Proof.leaf ⟨0, 1, 0⟩ q334) q926 Cash.Proof.z q931 q984 (@Cash.Proof.azr ℝ q6 q931)
                                         have q986 := Cash.Proof.left1 _ _ _ _ _ q340 (@Cash.Proof.azr ℝ q6 q977)
                                         let q987 := Cash.Proof.node q977 q14
                                         have q989 := fun (q925 : Cash.L.D q926 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q931) q927 q985 q986 _ _ 6 _ (Cash.L.refute _ _ q981) q925 q983
                                           (@Cash.L.topD ℝ q6 q987) (@Eq.refl Bool true)
                                         have q991 := fun (q923 : q12 ≤ 0) => have q924 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q12 _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.normNeg ℝ _ q12 _ _
                                           (@Cash.Proof.normAtom ℝ q6 q12) q335) (@Cash.Proof.azl ℝ _ _)) q923 :); have q990 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q924) (Cash.L.negD _ _ _ q335 (Cash.L.refute _ _ q989)) :);
                                           (Cash.L.botD _ q990 :)
                                         have q992 := fun (q913 : Cash.L.D q915 6) => have q922 := (fun (q917 : 0 < q12⁻¹) => have q920 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q919 q917 :); have q921 := (Cash.L.intersect _ 1 _
                                           (Cash.L.packD _ _ q920) q913 :); (Cash.L.botD _ q921 :) :); (Or.elim (And.left q916) q922 q991 :)
                                         have q993 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q3)
                                         have q994 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q995 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q994 rfl
                                         have q996 := Cash.Proof.preB q3 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q997 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q996 rfl
                                         have q998 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q993 q995) q997
                                         have q999 := Cash.Proof.preB q3 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q1000 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q999 rfl
                                         have q1001 := Cash.Proof.preL q3 _ _ _ 8 (@Cash.Proof.epsL ℝ q6 q904)
                                         have q1002 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1001 rfl
                                         have q1003 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q998 q1000) (@Cash.Proof.normAtom ℝ q6 (Shape.vol a)) q1002
                                         have q1004 := @Cash.Proof.cLeaf ℝ q6 q914 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q1005 := @Cash.Proof.normNeg ℝ _ q909 q915 (Cash.Proof.leaf ⟨0, 1, 0⟩ q914) (@Cash.Proof.normAtom ℝ q6 q909) q1004
                                         have q1006 := @Cash.Proof.ajs ℝ q6 q906 (Cash.Proof.leaf ⟨0, 1, 0⟩ q914)
                                         have q1008 := @Cash.Proof.cLeaf ℝ q6 q914 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q1009 := @Cash.Proof.cLeaf ℝ q6 q905 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q1010 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q914) q906 q915 (Cash.Proof.leaf ⟨0, 1, 0⟩ q905) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1008 q1009 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1011 := @Cash.Proof.cLeaf ℝ q6 q905 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q1012 := @Cash.Proof.both ℝ _ q915 (Cash.Proof.leaf ⟨0, 1, 0⟩ q905) (Cash.Proof.leaf ⟨0, 1, 0⟩ q914) q906 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1004 q1011 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1014 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q909) (@Cash.Proof.normAtom ℝ _ _)
                                         have q1015 := Cash.Proof.left0 _ _ _ _ _ q1008 (@Cash.Proof.azl ℝ q6 q906)
                                         have q1016 := @Cash.Proof.cLeaf ℝ q6 q910 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q1017 := Cash.Proof.left1 _ _ _ _ _ q1016 (@Cash.Proof.azr ℝ q6 q908)
                                         have q1021 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q907) (@Eq.refl Bool true)
                                         have q1022 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000, 0, 0⟩) (⟨0, 100000, 0⟩) (@Cash.Proof.epsR ℝ q6 q910) rfl
                                         let q1023 := Cash.Proof.leaf ⟨100000, 0, 0⟩ q907
                                         have q1024 := @Cash.Proof.aj ℝ q6 q1023 (Cash.Proof.leaf ⟨0, 100000, 0⟩ q910)
                                         have q1027 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q1028 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (Real.log q12)) q1027
                                         have q1029 := @Cash.Proof.cLeaf ℝ q6 q910 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q1030 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q1029
                                         have q1031 := Cash.Proof.normSub _ _ _ _ _ q1028 q1030 (@Cash.Proof.aj ℝ q6 q14 q911)
                                         have q1032 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q1031 (And.right (And.right (Cash.L.Rules.inv q12)))
                                         have q1033 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ q14 q911 q342 _ _ _ _ q340 q1016 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.packD _ _ q1032)
                                         have q1034 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q342 (Cash.Proof.leaf ⟨1, 0, 0⟩ q910)) Cash.Proof.Kind.eq q1033
                                         have q1035 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
                                         have q1036 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q910) rfl
                                         have q1037 := Cash.Proof.mulL _ _ _ _ _ _ q1035 q1036 (@Cash.Proof.aj ℝ _ _ _)
                                         let q1039 := Cash.Proof.pre (Cash.L.Lg q489) 1 Cash.Proof.eps
                                         have q1040 := @Cash.Proof.aLeaf ℝ q6 q1039 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1041 := @Cash.Proof.cLeaf ℝ q6 q1039 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q1042 := Cash.Proof.pre (Cash.L.Lg q487) 1 Cash.Proof.eps
                                         let q1043 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1042
                                         have q1044 := Cash.Proof.left1 _ _ _ _ _ q1041 (@Cash.Proof.azr ℝ q6 q1043)
                                         have q1045 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q489) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q487) q527 q1040 q1044
                                         have q1046 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2559967999680000, 0, 0⟩) (⟨2559967999680000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1042) (@Eq.refl Bool true)
                                         have q1047 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2559967999680000, 0, 0⟩) (⟨0, 5119935999360000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1039) (@Eq.refl Bool true)
                                         let q1048 := Cash.Proof.leaf ⟨2559967999680000, 0, 0⟩ q1042
                                         let q1049 := Cash.Proof.leaf ⟨0, 5119935999360000, 0⟩ q1039
                                         have q1050 := Cash.Proof.mulL _ _ _ _ _ _ q1046 q1047 (@Cash.Proof.aj ℝ q6 q1048 q1049)
                                         have q1051 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1045)) q1050
                                         let q1052 := Cash.Proof.pre (Cash.L.Lg q17) 1 Cash.Proof.eps
                                         have q1053 := @Cash.Proof.aLeaf ℝ q6 q1052 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1054 := @Cash.Proof.cLeaf ℝ q6 q1052 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q1055 := Cash.Proof.leaf ⟨0, 2, 0⟩ q1052
                                         let q1056 := Cash.Proof.leaf ⟨2, 0, 0⟩ q1052
                                         have q1057 := @Cash.Proof.left1 ℝ _ q11 q1055 q1056 Cash.Proof.z q11 q1054 (@Cash.Proof.azr ℝ q6 q11)
                                         have q1058 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q17) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q9) q327 q1053 q1057
                                         have q1059 := Cash.Proof.hadd _ _ _ _ _ q1051 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1058)) (@Cash.Proof.both ℝ _ q1048 q1049 q11 q1055 _ _ _ (@Cash.Proof.aj ℝ _ q1048 q11)
                                           (@Cash.Proof.ajs ℝ _ q1049 q1055) (@Cash.Proof.aj ℝ _ _ _))
                                         let q1061 := Cash.Proof.node q1049 q888
                                         have q1062 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q888 q1049) (@Cash.Proof.aj ℝ q6 q875 q1061)
                                         let q1063 := Cash.Proof.node q875 q1061
                                         have q1064 := Cash.Proof.right1 _ _ _ _ _ q1062 (@Cash.Proof.aj ℝ q6 q1055 q1063)
                                         let q1065 := Cash.Proof.node q1055 q1063
                                         have q1066 := Cash.Proof.right1 _ _ _ _ _ q1064 (@Cash.Proof.aj ℝ q6 q900 q1065)
                                         let q1067 := Cash.Proof.node q874 q887
                                         let q1068 := Cash.Proof.node q1048 q11
                                         let q1069 := Cash.Proof.node (Cash.Proof.node q899 q1023) q1068
                                         let q1070 := Cash.Proof.node q1067 q1069
                                         let q1071 := Cash.Proof.leaf ⟨100000, 0, 0⟩ q13
                                         have q1072 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1067 q1069) (@Cash.Proof.aj ℝ q6 q1070 q1071)
                                         have q1073 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1070 q1071) (Cash.Proof.node q900 q1065)
                                         have q1075 := @Cash.Proof.cLeaf ℝ q6 q754 (⟨0, 16383795197952, 0⟩) (⟨16383795197952, 0, 0⟩) rfl
                                         have q1076 := @Cash.Proof.right0 ℝ _ q899 q1023 q764 Cash.Proof.z q1023 q1075 (@Cash.Proof.azl ℝ q6 q1023)
                                         let q1077 := Cash.Proof.node q1023 q1068
                                         have q1078 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node q899 q1023) q1068 q764 q1023 q1077 q1076 (@Cash.Proof.aj ℝ q6 q1023 q1068)
                                         have q1079 := Cash.Proof.right1 _ _ _ _ _ q1078 (@Cash.Proof.aj ℝ q6 q1067 q1077)
                                         let q1080 := Cash.Proof.node q1067 q1077
                                         have q1081 := Cash.Proof.left1 _ _ _ _ _ q1079 (@Cash.Proof.aj ℝ q6 q858 q1080)
                                         let q1082 := Cash.Proof.node q858 q1080
                                         have q1083 := Cash.Proof.left1 _ _ _ _ _ q1081 (@Cash.Proof.aj ℝ q6 q860 q1082)
                                         let q1084 := Cash.Proof.node q828 q1071
                                         have q1085 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q828 q1071) (@Cash.Proof.aj ℝ q6 q802 q1084)
                                         let q1086 := Cash.Proof.node q802 q1084
                                         have q1087 := Cash.Proof.left1 _ _ _ _ _ q1085 (@Cash.Proof.aj ℝ q6 q849 q1086)
                                         let q1088 := Cash.Proof.node q860 q1082
                                         let q1089 := Cash.Proof.node q849 q1086
                                         have q1090 := Cash.Proof.both _ _ _ _ _ _ _ q1083 q1087 (@Cash.Proof.aj ℝ q6 q1088 q1089)
                                         let q1091 := Cash.Proof.node q740 q1055
                                         have q1092 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q740 q1055) (@Cash.Proof.aj ℝ q6 q1091 q1063)
                                         let q1093 := Cash.Proof.node q1091 q1063
                                         have q1094 := Cash.Proof.right1 _ _ _ _ _ q1092 (@Cash.Proof.aj ℝ q6 q900 q1093)
                                         have q1095 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1088 q1089) (Cash.Proof.node q900 q1093)
                                         have q1097 := @Cash.Proof.cLeaf ℝ q6 q645 (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
                                         have q1098 := @Cash.Proof.left1 ℝ _ q636 q651 q707 Cash.Proof.z q636 q1097 (@Cash.Proof.azr ℝ q6 q636)
                                         have q1099 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨62537047937332216138370991798144, 0, 2550⟩) (⟨0, 62537047937332216138370991798144, 2550⟩) rfl
                                         have q1100 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨62537047937332216138370991798144, 0, 2550⟩ Cash.Proof.eps) q398 (Cash.Proof.leaf
                                           ⟨0, 62537047937332216138370991798144, 2550⟩ Cash.Proof.eps) Cash.Proof.z q398 q1099 (@Cash.Proof.azl ℝ q6 q398)
                                         have q1101 := Cash.Proof.left0 _ _ _ _ _ q1100 (@Cash.Proof.aj ℝ q6 q398 q416)
                                         let q1102 := Cash.Proof.node q398 q416
                                         have q1103 := Cash.Proof.both _ _ _ _ _ _ _ q1101 q1098 (@Cash.Proof.aj ℝ q6 q1102 q636)
                                         let q1104 := Cash.Proof.node q1102 q636
                                         have q1105 := Cash.Proof.left0 _ _ _ _ _ q1103 (@Cash.Proof.aj ℝ q6 q1104 q679)
                                         have q1106 := @Cash.Proof.cLeaf ℝ q6 q574 (⟨0, 79998999990000, 0⟩) (⟨79998999990000, 0, 0⟩) rfl
                                         have q1107 := @Cash.Proof.right0 ℝ _ q750 q763 q675 Cash.Proof.z q763 q1106 (@Cash.Proof.azl ℝ q6 q763)
                                         let q1108 := Cash.Proof.node q763 q781
                                         have q1109 := @Cash.Proof.right0 ℝ _ q785 q781 q675 q763 q1108 q1107 (@Cash.Proof.aj ℝ q6 q763 q781)
                                         have q1110 := Cash.Proof.right0 _ _ _ _ _ q1109 (@Cash.Proof.aj ℝ q6 q1108 q801)
                                         let q1111 := Cash.Proof.node q1108 q801
                                         have q1112 := Cash.Proof.right1 _ _ _ _ _ q1110 (@Cash.Proof.aj ℝ q6 q739 q1111)
                                         let q1113 := Cash.Proof.node q739 q1111
                                         have q1114 := Cash.Proof.right0 _ _ _ _ _ q1112 (@Cash.Proof.aj ℝ q6 q1113 q839)
                                         have q1115 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 90221887702281843108057600000000, 2550⟩)
                                           (⟨90221889003908543836780800000000, 0, 2550⟩) (⟨1301626700728723200000000, 0, 2550⟩) rfl
                                         have q1116 := @Cash.Proof.aj ℝ q6 q708 (Cash.Proof.leaf ⟨1301626700728723200000000, 0, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         let q1117 := Cash.Proof.node q708 (Cash.Proof.leaf ⟨1301626700728723200000000, 0, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         let q1118 := Cash.Proof.node q1113 q839
                                         have q1119 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1115 q1116) q1114 (@Cash.Proof.aj ℝ q6 q1117 q1118)
                                         have q1120 := @Cash.Proof.cLeaf ℝ q6 q407 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                                         have q1121 := @Cash.Proof.right0 ℝ _ q874 q887 q417 Cash.Proof.z q887 q1120 (@Cash.Proof.azl ℝ q6 q887)
                                         have q1122 := @Cash.Proof.right0 ℝ _ q1067 q1077 q417 q887 (Cash.Proof.node q887 q1077) q1121 (@Cash.Proof.aj ℝ q6 q887 q1077)
                                         have q1123 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1117 q1118) (Cash.Proof.node q887 q1077)
                                         have q1124 := Cash.Proof.both _ _ _ _ _ _ _ q1105 (Cash.Proof.both _ _ _ _ _ _ _ q1119 q1122 q1123) (@Cash.Proof.aj ℝ _ _ _)
                                         have q1125 := @Cash.Proof.aLeaf ℝ q6 q225 (⟨0, 32, 0⟩) (⟨0, 65536, 0⟩) (⟨0, 65568, 0⟩) rfl
                                         let q1126 := Cash.Proof.leaf ⟨0, 65568, 0⟩ q225
                                         have q1127 := Cash.Proof.left0 _ _ _ _ _ q1125 (@Cash.Proof.aj ℝ q6 q1126 q371)
                                         let q1128 := Cash.Proof.node q1126 q371
                                         have q1129 := Cash.Proof.right0 _ _ _ _ _ q1127 (@Cash.Proof.aj ℝ q6 q1128 q782)
                                         have q1130 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1128 q782) q1086
                                         have q1131 := Cash.Proof.both _ _ _ _ _ _ _ q1124 (Cash.Proof.right0 _ _ _ _ _ q1129 q1130) (@Cash.Proof.aj ℝ _ _ _)
                                         let q1132 := Cash.Proof.node q652 q900
                                         have q1133 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q652 q900) (@Cash.Proof.aj ℝ q6 q639 q1132)
                                         let q1134 := Cash.Proof.node q875 q394
                                         have q1135 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q394 q875) (@Cash.Proof.aj ℝ q6 q1134 q1061)
                                         let q1136 := Cash.Proof.node q1134 q1061
                                         have q1137 := Cash.Proof.right1 _ _ _ _ _ q1135 (@Cash.Proof.aj ℝ q6 q1091 q1136)
                                         have q1138 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q639 q1132) (Cash.Proof.node q1091 q1136)
                                         have q1139 := Cash.Proof.both _ _ _ _ _ _ _ q1131 (Cash.Proof.both _ _ _ _ _ _ _ q1133 q1137 q1138) (@Cash.Proof.aj ℝ _ _ _)
                                         have q1143 := fun (q1141 : Cash.L.D q979 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q931)
                                           (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q934) q973 q978 _ _ 5 _ (@Cash.L.topD ℝ q6 q931) (Cash.L.refute _ _ q952) q972 q1141 rfl
                                         have q1144 := @Cash.L.unpackD ℝ q6 q979 Cash.Proof.Kind.ge (Cash.L.refute _ _ q1143)
                                         have q1145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7999899999, 0, 0⟩) (⟨7999899999, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q976) rfl
                                         have q1146 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨7999899999, 0, 0⟩) (⟨0, 7999899999, 0⟩) (@Cash.Proof.epsR ℝ q6 q974) rfl
                                         have q1147 := Cash.Proof.mulL _ _ _ _ _ _ q1145 q1146 (@Cash.Proof.aj ℝ _ _ _)
                                         have q1148 := Cash.Proof.hmul _ _ _ _ _ q1144 (@Cash.Proof.hpos ℝ q6 (⟨7999899999, 0, 0⟩) rfl) q1147
                                         let q1149 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 39 Cash.Proof.eps)
                                         let q1150 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 78 Cash.Proof.eps)
                                         have q1151 := Cash.Proof.preB q12 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q1152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1151 rfl
                                         let q1153 := Cash.Proof.pre (Cash.L.Lg q1149) 1 Cash.Proof.eps
                                         have q1154 := @Cash.Proof.aLeaf ℝ q6 q1153 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1155 := @Cash.Proof.cLeaf ℝ q6 q1153 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q1156 := Cash.Proof.pre (Cash.L.Lg q1150) 1 Cash.Proof.eps
                                         let q1157 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1156
                                         have q1158 := Cash.Proof.left1 _ _ _ _ _ q1155 (@Cash.Proof.azr ℝ q6 q1157)
                                         have q1159 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1149) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1150) q1152 q1154 q1158
                                         have q1160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨102400000, 0, 0⟩) (⟨102400000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1156) (@Eq.refl Bool true)
                                         have q1161 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨102400000, 0, 0⟩) (⟨0, 204800000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1153) (@Eq.refl Bool true)
                                         let q1162 := Cash.Proof.leaf ⟨102400000, 0, 0⟩ q1156
                                         let q1163 := Cash.Proof.leaf ⟨0, 204800000, 0⟩ q1153
                                         have q1164 := Cash.Proof.mulL _ _ _ _ _ _ q1160 q1161 (@Cash.Proof.aj ℝ q6 q1162 q1163)
                                         have q1165 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1159)) q1164
                                         have q1166 := @Cash.Proof.aLeaf ℝ q6 q178 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1167 := @Cash.Proof.cLeaf ℝ q6 q178 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q1168 := Cash.Proof.pre (Cash.L.Lg q70) 1 Cash.Proof.eps
                                         let q1169 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1168
                                         have q1170 := Cash.Proof.left1 _ _ _ _ _ q1167 (@Cash.Proof.azr ℝ q6 q1169)
                                         have q1171 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q73) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q70) q202 q1166 q1170
                                         have q1172 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨327675903959040000, 0, 0⟩) (⟨327675903959040000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1168) (@Eq.refl Bool true)
                                         have q1173 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨327675903959040000, 0, 0⟩) (⟨0, 655351807918080000, 0⟩) (@Cash.Proof.epsR ℝ q6 q178) rfl
                                         let q1174 := Cash.Proof.leaf ⟨327675903959040000, 0, 0⟩ q1168
                                         have q1175 := @Cash.Proof.aj ℝ q6 q1174 (Cash.Proof.leaf ⟨0, 655351807918080000, 0⟩ q178)
                                         have q1176 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1171)) (Cash.Proof.mulL _ _ _ _ _ _ q1172 q1173 q1175)
                                         have q1177 := Cash.Proof.hadd _ _ _ _ _ q1165 q1176 (@Cash.Proof.right0 ℝ _ q1174 _ _ _ _ (@Cash.Proof.left0 ℝ _ q1162 q1163 q1174 _ _ (@Cash.Proof.aj ℝ _ q1162 q1174) (@Cash.Proof.aj ℝ _ _ q1163))
                                           (@Cash.Proof.aj ℝ _ _ _))
                                         have q1178 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q1148 q1177 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ q1163 _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                           (@Cash.Proof.aj ℝ _ _ q1163)) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                         have q1179 := @Cash.Proof.aLeaf ℝ q6 q795 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1180 := @Cash.Proof.cLeaf ℝ q6 q795 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1181 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q795) q184 (Cash.Proof.leaf ⟨2, 0, 0⟩ q795) Cash.Proof.z q184 q1180 (@Cash.Proof.azl ℝ q6 q184)
                                         have q1182 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q79) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q77) q164 q1179 q1181
                                         have q1183 := Cash.Proof.both _ _ _ _ _ _ _ q1180 q181 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1184 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q795) rfl
                                         have q1185 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q176) rfl
                                         let q1186 := Cash.Proof.leaf ⟨0, 1, 1⟩ q176
                                         have q1187 := Cash.Proof.mulL _ _ _ _ _ _ q1184 q1185 (@Cash.Proof.aj ℝ q6 q796 q1186)
                                         have q1188 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q1187 (Cash.L.negD _ _ 4 q1183 (Cash.L.packD _ _ q1182))
                                         have q1189 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q796 q1186) Cash.Proof.Kind.eq q1188
                                         have q1190 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1599979999800000000, 0⟩) (⟨0, 1599979999800000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q795) rfl
                                         have q1191 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1599979999800000000, 0⟩) (⟨799989999900000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q176) rfl
                                         let q1192 := Cash.Proof.leaf ⟨0, 1599979999800000000, 0⟩ q795
                                         let q1193 := Cash.Proof.leaf ⟨799989999900000000, 0, 0⟩ q176
                                         have q1194 := Cash.Proof.mulL _ _ _ _ _ _ q1190 q1191 (@Cash.Proof.aj ℝ q6 q1192 q1193)
                                         let q1195 := Cash.Proof.pre (Cash.L.Lg q483) 1 Cash.Proof.eps
                                         have q1196 := @Cash.Proof.aLeaf ℝ q6 q1195 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1197 := @Cash.Proof.cLeaf ℝ q6 q1195 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q1198 := Cash.Proof.pre (Cash.L.Lg q481) 1 Cash.Proof.eps
                                         let q1199 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1198
                                         have q1200 := Cash.Proof.left1 _ _ _ _ _ q1197 (@Cash.Proof.azr ℝ q6 q1199)
                                         have q1201 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q483) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q481) q539 q1196 q1200
                                         have q1202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨639991999920000, 0, 0⟩) (⟨639991999920000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1198) (@Eq.refl Bool true)
                                         have q1203 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨639991999920000, 0, 0⟩) (⟨0, 1279983999840000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1195) (@Eq.refl Bool true)
                                         let q1204 := Cash.Proof.leaf ⟨639991999920000, 0, 0⟩ q1198
                                         let q1205 := Cash.Proof.leaf ⟨0, 1279983999840000, 0⟩ q1195
                                         have q1206 := Cash.Proof.mulL _ _ _ _ _ _ q1202 q1203 (@Cash.Proof.aj ℝ q6 q1204 q1205)
                                         have q1207 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1201)) q1206
                                         let q1208 := Cash.Proof.pre (Cash.L.Lg q85) 1 Cash.Proof.eps
                                         have q1209 := @Cash.Proof.aLeaf ℝ q6 q1208 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1210 := @Cash.Proof.cLeaf ℝ q6 q1208 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q1211 := Cash.Proof.pre (Cash.L.Lg q83) 1 Cash.Proof.eps
                                         let q1212 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1211
                                         have q1213 := Cash.Proof.left1 _ _ _ _ _ q1210 (@Cash.Proof.azr ℝ q6 q1212)
                                         have q1214 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q85) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q83) q156 q1209 q1213
                                         have q1215 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6399919999200000000, 0, 0⟩) (⟨6399919999200000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1211) (@Eq.refl Bool true)
                                         have q1216 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨6399919999200000000, 0, 0⟩) (⟨0, 12799839998400000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1208) (@Eq.refl Bool true)
                                         let q1217 := Cash.Proof.leaf ⟨6399919999200000000, 0, 0⟩ q1211
                                         let q1218 := Cash.Proof.leaf ⟨0, 12799839998400000000, 0⟩ q1208
                                         have q1219 := Cash.Proof.mulL _ _ _ _ _ _ q1215 q1216 (@Cash.Proof.aj ℝ q6 q1217 q1218)
                                         have q1220 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1214)) q1219
                                         have q1221 := Cash.Proof.hadd _ _ _ _ _ q1207 q1220 (@Cash.Proof.right0 ℝ _ q1217 q1218 _ _ _ (@Cash.Proof.left0 ℝ _ q1204 q1205 q1217 _ _ (@Cash.Proof.aj ℝ _ q1204 q1217)
                                           (@Cash.Proof.aj ℝ _ _ q1205)) (@Cash.Proof.aj ℝ _ _ q1218))
                                         let q1222 := Cash.Proof.node q1204 q1217
                                         let q1223 := Cash.Proof.node q1193 q1222
                                         have q1224 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1193 q1222) (@Cash.Proof.aj ℝ q6 q1223 q1205)
                                         let q1225 := Cash.Proof.node q1223 q1205
                                         have q1226 := Cash.Proof.left1 _ _ _ _ _ q1224 (@Cash.Proof.aj ℝ q6 q1192 q1225)
                                         have q1227 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1192 q1225) q1218
                                         have q1228 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q1189 q1194) q1221 (Cash.Proof.right0 _ _ _ _ _ q1226 q1227)
                                         let q1229 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 625 Cash.Proof.eps)
                                         let q1230 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 1250 Cash.Proof.eps)
                                         have q1231 := Cash.Proof.preB q12 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q1232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1231 rfl
                                         let q1233 := Cash.Proof.pre (Cash.L.Lg q1229) 1 Cash.Proof.eps
                                         have q1234 := @Cash.Proof.aLeaf ℝ q6 q1233 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1235 := @Cash.Proof.cLeaf ℝ q6 q1233 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q1236 := Cash.Proof.pre (Cash.L.Lg q1230) 1 Cash.Proof.eps
                                         let q1237 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1236
                                         have q1238 := Cash.Proof.left1 _ _ _ _ _ q1235 (@Cash.Proof.azr ℝ q6 q1237)
                                         have q1239 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1229) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1230) q1232 q1234 q1238
                                         have q1240 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6400000, 0, 0⟩) (⟨6400000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1236) (@Eq.refl Bool true)
                                         have q1241 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨6400000, 0, 0⟩) (⟨0, 12800000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1233) (@Eq.refl Bool true)
                                         let q1242 := Cash.Proof.leaf ⟨6400000, 0, 0⟩ q1236
                                         let q1243 := Cash.Proof.leaf ⟨0, 12800000, 0⟩ q1233
                                         have q1244 := Cash.Proof.mulL _ _ _ _ _ _ q1240 q1241 (@Cash.Proof.aj ℝ q6 q1242 q1243)
                                         have q1245 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1239)) q1244
                                         let q1247 := Cash.Proof.leaf ⟨1, 0, 0⟩ q904
                                         let q1248 := Cash.Proof.pre (Cash.L.Lg q1247) 1 Cash.Proof.eps
                                         have q1249 := @Cash.Proof.cLeaf ℝ q6 q904 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q1250 := Cash.Proof.left0 _ _ _ _ _ q1249 (@Cash.Proof.azl ℝ q6 q58)
                                         let q1253 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 8 Cash.Proof.eps)
                                         let q1255 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 4 Cash.Proof.eps)
                                         let q1257 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 2 Cash.Proof.eps)
                                         have q1258 := And.right (And.right (And.right (And.right q331)))
                                         have q1259 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6)
                                           (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q1258
                                         have q1261 := fun (q1256 : Cash.L.D q1257 6) => Cash.L.Product.conflict _ _ _ q995 1 1 _ (Cash.L.packD _ _ q1259) (Cash.L.packD _ _ q1259) q1256 rfl
                                         have q1263 := fun (q1254 : Cash.L.D q1255 6) => Cash.L.Product.conflict _ _ _ q997 _ _ _ (Cash.L.refute _ _ q1261) (Cash.L.refute _ _ q1261) q1254 rfl
                                         have q1265 := fun (q1252 : Cash.L.D q1253 6) => Cash.L.Product.conflict _ _ _ q1000 _ _ _ (Cash.L.refute _ _ q1263) (Cash.L.refute _ _ q1263) q1252 rfl
                                         have q1275 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast q929)) q918 (@Cash.Proof.azr ℝ q6 q931)
                                         have q1276 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q1275 (@Cash.Rules.natNonneg ℝ q6 q929)
                                         have q1278 := fun (q1274 : Cash.L.D q926 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q931) q927 q985 q986 5 _ 6 _ (Cash.L.packD _ _ q1276) q1274 q983
                                           (@Cash.L.topD ℝ q6 q987) rfl
                                         have q1280 := fun (q1272 : q12 < 0) => have q1273 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ q12 _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.normNeg ℝ _ q12 q926 _
                                           (@Cash.Proof.normAtom ℝ q6 q12) q335) (@Cash.Proof.azl ℝ _ _)) q1272 :); have q1279 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q1273) (Cash.L.negD _ _ _ q335 (Cash.L.refute _ _ q1278)) :);
                                           (Cash.L.botD _ q1279 :)
                                         have q1282 := fun (q1267 : Cash.L.D q915 2) => have q1271 := (fun (q1268 : 0 ≤ q12⁻¹) => have q1269 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q919 q1268 :);
                                           have q1270 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q1269) q1267 :); (Cash.L.botD _ q1270 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ q6 q12)) q1271 q1280 :)
                                         have q1287 := @Cash.Proof.cLeaf ℝ q6 q904 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q1288 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (Shape.vol a)) q1287
                                         have q1289 := @Cash.Proof.ajs ℝ q6 q58 (Cash.Proof.leaf ⟨0, 1, 0⟩ q904)
                                         have q1290 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q7) q1288 q1289
                                         have q1291 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q1290 v
                                         have q1292 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ q58 q1247 _ _ _ _ q1249 q221 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.packD _ _ q1291)
                                         have q1293 := Cash.Proof.both _ _ _ _ _ _ _ q1287 q223 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1294 := @Cash.Proof.cLeaf ℝ q6 q1248 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q1295 := Cash.Proof.left0 _ _ _ _ _ q1294 (@Cash.Proof.azl ℝ q6 q380)
                                         have q1296 := @Cash.Proof.cLeaf ℝ q6 q1248 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q1297 := Cash.Proof.both _ _ _ _ _ _ _ q1296 q226 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         let q1301 := Cash.Proof.leaf ⟨0, 1, 0⟩ q1248
                                         have q1303 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000, 0, 0⟩) (⟨0, 100000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1248) rfl
                                         have q1304 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q225) rfl
                                         have q1305 := Cash.Proof.mulL _ _ _ _ _ _ q1303 q1304 (@Cash.Proof.aj ℝ _ _ _)
                                         let q1309 := Cash.Proof.node (Cash.Proof.node q882 (Cash.Proof.leaf ⟨0, 1, 0⟩ q361)) q179
                                         have q1310 := @Cash.Proof.cLeaf ℝ q6 q881 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         let q1311 := Cash.Proof.leaf ⟨1, 0, 0⟩ q361
                                         have q1312 := Cash.Proof.left0 _ _ _ _ _ q1310 (@Cash.Proof.azl ℝ q6 q1311)
                                         have q1313 := Cash.Proof.both _ _ _ _ _ _ _ q1312 q182 (@Cash.Proof.azr ℝ q6 q1311)
                                         have q1314 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q493) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q73)
                                           (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q357) q517 (@Cash.Proof.aj ℝ q6 q882 q179) q1313
                                         have q1315 := @Cash.L.weaken ℝ _ q357 1 3 rfl (Cash.L.refute _ _ q519)
                                         have q1316 := @Cash.Proof.cLeaf ℝ q6 q178 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q1317 := @Cash.Proof.cLeaf ℝ q6 q881 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q1318 := @Cash.Proof.cLeaf ℝ q6 q361 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q1319 := @Cash.Proof.both ℝ _ q882 (Cash.Proof.leaf ⟨0, 1, 0⟩ q361) (Cash.Proof.leaf ⟨0, 1, 0⟩ q881) q1311 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1317 q1318 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1320 := Cash.Proof.both _ _ _ _ _ _ _ q1319 q1316 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1322 := fun (q1308 : Cash.L.D q1309 3) => Cash.L.orClash _ _ _ _ q1314 q1315 (Cash.L.negD _ _ _ q1320 q1308)
                                         have q1323 := @Cash.L.unpackD ℝ q6 q1309 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1322)
                                         have q1324 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20479743997440000, 0⟩) (⟨0, 20479743997440000, 0⟩) (@Cash.Proof.epsR ℝ q6 q178) rfl
                                         have q1325 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20479743997440000, 0⟩) (⟨0, 20479743997440000, 0⟩) (@Cash.Proof.epsR ℝ q6 q881) rfl
                                         have q1326 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 20479743997440000, 0⟩) (⟨20479743997440000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q361) rfl
                                         let q1327 := Cash.Proof.leaf ⟨0, 20479743997440000, 0⟩ q881
                                         let q1328 := Cash.Proof.leaf ⟨20479743997440000, 0, 0⟩ q361
                                         have q1329 := Cash.Proof.mulL _ _ _ _ _ _ q1325 q1326 (@Cash.Proof.aj ℝ q6 q1327 q1328)
                                         let q1330 := Cash.Proof.leaf ⟨0, 20479743997440000, 0⟩ q178
                                         have q1331 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1327 q1328) q1330
                                         have q1332 := Cash.Proof.heqMul _ _ _ q1323 (Cash.Proof.mulL _ _ _ _ _ _ q1329 q1324 q1331)
                                         let q1333 := Cash.Proof.leaf ⟨0, 100000, 0⟩ q1248
                                         let q1334 := Cash.Proof.node q1242 (Cash.Proof.leaf ⟨100000, 0, 0⟩ q225)
                                         let q1335 := Cash.Proof.node q1334 q1328
                                         have q1336 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1334 q1328) (@Cash.Proof.aj ℝ q6 q1335 q1243)
                                         let q1337 := Cash.Proof.node q1327 q1333
                                         let q1338 := Cash.Proof.node q1335 q1243
                                         have q1339 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1333 q1327) q1336 (@Cash.Proof.aj ℝ q6 q1337 q1338)
                                         have q1340 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1337 q1338) q1330
                                         let q1342 := Cash.Proof.node q1223 q1335
                                         let q1343 := Cash.Proof.node q1205 q1243
                                         have q1344 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1223 q1335) (@Cash.Proof.aj ℝ q6 q1205 q1243) (@Cash.Proof.aj ℝ q6 q1342 q1343)
                                         let q1345 := Cash.Proof.node q1192 q1337
                                         let q1346 := Cash.Proof.node q1342 q1343
                                         have q1347 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1192 q1337) q1344 (@Cash.Proof.aj ℝ q6 q1345 q1346)
                                         have q1348 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1345 q1346) (Cash.Proof.node q1218 q1330)
                                         have q1349 := Cash.Proof.both _ _ _ _ _ _ _ q1347 (@Cash.Proof.aj ℝ q6 q1218 q1330) q1348
                                         let q1351 := Cash.Proof.node q1162 q1174
                                         let q1352 := Cash.Proof.node (Cash.Proof.leaf ⟨7999899999, 0, 0⟩ q976) q1351
                                         let q1353 := Cash.Proof.node q1352 q1342
                                         have q1354 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1352 q1342) (@Cash.Proof.aj ℝ q6 q1353 q1163)
                                         let q1355 := Cash.Proof.node q1353 q1163
                                         have q1356 := Cash.Proof.right0 _ _ _ _ _ q1354 (@Cash.Proof.aj ℝ q6 q1355 q1343)
                                         let q1357 := Cash.Proof.node q1355 q1343
                                         have q1358 := Cash.Proof.right1 _ _ _ _ _ q1356 (@Cash.Proof.aj ℝ q6 q1345 q1357)
                                         have q1359 := @Cash.Proof.aLeaf ℝ q6 q178 (⟨0, 655351807918080000, 0⟩) (⟨0, 20479743997440000, 0⟩) (⟨0, 675831551915520000, 0⟩) rfl
                                         let q1360 := Cash.Proof.leaf ⟨0, 675831551915520000, 0⟩ q178
                                         let q1361 := Cash.Proof.leaf ⟨0, 7999899999, 0⟩ q974
                                         have q1362 := Cash.Proof.left0 _ _ _ _ _ q1359 (@Cash.Proof.aj ℝ q6 q1360 q1361)
                                         let q1363 := Cash.Proof.node q1360 q1361
                                         have q1364 := Cash.Proof.right1 _ _ _ _ _ q1362 (@Cash.Proof.aj ℝ q6 q1218 q1363)
                                         have q1365 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1345 q1357) (Cash.Proof.node q1218 q1363)
                                         let q1367 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 312 Cash.Proof.eps)
                                         let q1368 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 624 Cash.Proof.eps)
                                         have q1369 := Cash.Proof.preB q12 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q1370 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1369 rfl
                                         let q1371 := Cash.Proof.pre (Cash.L.Lg q1367) 1 Cash.Proof.eps
                                         have q1372 := @Cash.Proof.aLeaf ℝ q6 q1371 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1373 := @Cash.Proof.cLeaf ℝ q6 q1371 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q1374 := Cash.Proof.pre (Cash.L.Lg q1368) 1 Cash.Proof.eps
                                         let q1375 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1374
                                         have q1376 := Cash.Proof.left1 _ _ _ _ _ q1373 (@Cash.Proof.azr ℝ q6 q1375)
                                         have q1377 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1367) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1368) q1370 q1372 q1376
                                         have q1378 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12800000, 0, 0⟩) (⟨12800000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1374) (@Eq.refl Bool true)
                                         have q1379 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨12800000, 0, 0⟩) (⟨0, 25600000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1371) (@Eq.refl Bool true)
                                         let q1380 := Cash.Proof.leaf ⟨12800000, 0, 0⟩ q1374
                                         let q1381 := Cash.Proof.leaf ⟨0, 25600000, 0⟩ q1371
                                         have q1382 := Cash.Proof.mulL _ _ _ _ _ _ q1378 q1379 (@Cash.Proof.aj ℝ q6 q1380 q1381)
                                         have q1383 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1377)) q1382
                                         have q1384 := @Cash.Proof.aLeaf ℝ q6 q1042 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1385 := @Cash.Proof.cLeaf ℝ q6 q1042 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q1386 := Cash.Proof.pre (Cash.L.Lg q485) 1 Cash.Proof.eps
                                         let q1387 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1386
                                         have q1388 := Cash.Proof.left0 _ _ _ _ _ q1385 (@Cash.Proof.azl ℝ q6 q1387)
                                         have q1389 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q487) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q485) q531 q1384 q1388
                                         have q1390 := @Cash.Proof.cLeaf ℝ q6 q1386 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q1391 := Cash.Proof.both _ _ _ _ _ _ _ q1385 q1390 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1392 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1042) rfl
                                         have q1393 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1386) rfl
                                         let q1394 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1386
                                         have q1395 := Cash.Proof.mulL _ _ _ _ _ _ q1392 q1393 (@Cash.Proof.aj ℝ q6 q1043 q1394)
                                         have q1396 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q1395 (Cash.L.negD _ _ 4 q1391 (Cash.L.packD _ _ q1389))
                                         have q1397 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1043 q1394) Cash.Proof.Kind.eq q1396
                                         have q1398 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2559967999680000, 0⟩) (⟨0, 2559967999680000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1042) rfl
                                         have q1399 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2559967999680000, 0⟩) (⟨1279983999840000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1386) rfl
                                         let q1400 := Cash.Proof.leaf ⟨0, 2559967999680000, 0⟩ q1042
                                         let q1401 := Cash.Proof.leaf ⟨1279983999840000, 0, 0⟩ q1386
                                         have q1402 := Cash.Proof.mulL _ _ _ _ _ _ q1398 q1399 (@Cash.Proof.aj ℝ q6 q1400 q1401)
                                         have q1403 := Cash.Proof.hadd _ _ _ _ _ q1383 (Cash.Proof.heqMul _ _ _ q1397 q1402) (@Cash.Proof.left0 ℝ _ q1380 q1381 _ _ _ (@Cash.Proof.right1 ℝ _ q1400 q1401 q1380 _ _
                                           (@Cash.Proof.aj ℝ _ q1380 q1401) (@Cash.Proof.aj ℝ _ q1400 _)) (@Cash.Proof.aj ℝ _ _ q1381))
                                         let q1405 := Cash.Proof.node q734 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q1153) q342)
                                         have q1406 := Cash.Proof.preB q12 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q1407 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1406 rfl
                                         have q1408 := @Cash.Proof.cLeaf ℝ q6 q733 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         let q1409 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1153
                                         have q1410 := Cash.Proof.left1 _ _ _ _ _ q340 (@Cash.Proof.azr ℝ q6 q1409)
                                         have q1411 := Cash.Proof.both _ _ _ _ _ _ _ q1408 q1410 (@Cash.Proof.azl ℝ q6 q1409)
                                         have q1412 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q727) q927 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1149) q1407 (@Cash.Proof.aj ℝ q6 q734 q342) q1411
                                         let q1417 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 18 Cash.Proof.eps)
                                         let q1419 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 9 Cash.Proof.eps)
                                         let q1421 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 8 Cash.Proof.eps)
                                         let q1423 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 4 Cash.Proof.eps)
                                         let q1425 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 2 Cash.Proof.eps)
                                         have q1426 := Cash.Proof.preB q12 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q1427 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1426 rfl
                                         have q1429 := fun (q1424 : Cash.L.D q1425 6) => Cash.L.Product.conflict _ _ _ q1427 _ _ _ (Cash.L.refute _ _ q989) (Cash.L.refute _ _ q989) q1424 (@Eq.refl Bool true)
                                         have q1430 := Cash.Proof.preB q12 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q1431 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1430 rfl
                                         have q1433 := fun (q1422 : Cash.L.D q1423 6) => Cash.L.Product.conflict _ _ _ q1431 _ _ _ (Cash.L.refute _ _ q1429) (Cash.L.refute _ _ q1429) q1422 (@Eq.refl Bool true)
                                         have q1434 := Cash.Proof.preB q12 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q1435 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1434 rfl
                                         have q1437 := fun (q1420 : Cash.L.D q1421 6) => Cash.L.Product.conflict _ _ _ q1435 _ _ _ (Cash.L.refute _ _ q1433) (Cash.L.refute _ _ q1433) q1420 (@Eq.refl Bool true)
                                         have q1438 := Cash.Proof.preB q12 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q1439 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1438 rfl
                                         have q1441 := fun (q1418 : Cash.L.D q1419 6) => Cash.L.Product.conflict _ _ _ q1439 _ _ _ (Cash.L.refute _ _ q1437) (Cash.L.refute _ _ q989) q1418 (@Eq.refl Bool true)
                                         have q1442 := Cash.Proof.preB q12 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q1443 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1442 rfl
                                         have q1445 := fun (q1416 : Cash.L.D q1417 6) => Cash.L.Product.conflict _ _ _ q1443 _ _ _ (Cash.L.refute _ _ q1441) (Cash.L.refute _ _ q1441) q1416 (@Eq.refl Bool true)
                                         have q1446 := Cash.Proof.preB q12 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q1447 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1446 rfl
                                         have q1449 := fun (q1415 : Cash.L.D q726 6) => Cash.L.Product.conflict _ _ _ q1447 _ _ _ (Cash.L.refute _ _ q1445) (Cash.L.refute _ _ q989) q1415 (@Eq.refl Bool true)
                                         have q1451 := fun (q1414 : Cash.L.D q727 6) => Cash.L.Product.conflict _ _ _ q729 _ _ _ (Cash.L.refute _ _ q1449) (Cash.L.refute _ _ q1449) q1414 rfl
                                         have q1453 := fun (q1413 : Cash.L.D q1149 6) => Cash.L.Product.conflict _ _ _ q1407 _ _ _ (Cash.L.refute _ _ q1451) (Cash.L.refute _ _ q989) q1413 rfl
                                         have q1454 := @Cash.L.weaken ℝ _ q1149 1 3 rfl (Cash.L.refute _ _ q1453)
                                         have q1455 := @Cash.Proof.cLeaf ℝ q6 q733 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q1456 := @Cash.Proof.cLeaf ℝ q6 q1153 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q1457 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q1153) q342 q1409 q14 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1456 q1027 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1458 := Cash.Proof.both _ _ _ _ _ _ _ q1455 q1457 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1460 := fun (q1404 : Cash.L.D q1405 3) => Cash.L.orClash _ _ _ _ q1412 q1454 (Cash.L.negD _ _ _ q1458 q1404)
                                         have q1461 := @Cash.L.unpackD ℝ q6 q1405 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1460)
                                         have q1462 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 204800000, 0⟩) (⟨0, 204800000, 0⟩) (@Cash.Proof.epsR ℝ q6 q733) rfl
                                         have q1463 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 204800000, 0⟩) (⟨204800000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1153) rfl
                                         have q1464 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 204800000, 0⟩) (⟨0, 204800000, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
                                         let q1465 := Cash.Proof.leaf ⟨204800000, 0, 0⟩ q1153
                                         let q1466 := Cash.Proof.leaf ⟨0, 204800000, 0⟩ q13
                                         have q1467 := Cash.Proof.mulL _ _ _ _ _ _ q1463 q1464 (@Cash.Proof.aj ℝ q6 q1465 q1466)
                                         let q1468 := Cash.Proof.leaf ⟨0, 204800000, 0⟩ q733
                                         have q1469 := @Cash.Proof.aj ℝ q6 q1468 (Cash.Proof.node q1465 q1466)
                                         have q1470 := Cash.Proof.heqMul _ _ _ q1461 (Cash.Proof.mulL _ _ _ _ _ _ q1462 q1467 q1469)
                                         let q1471 := Cash.Proof.pre (Cash.L.Lg q938) 1 Cash.Proof.eps
                                         have q1472 := @Cash.Proof.aLeaf ℝ q6 q1471 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1473 := @Cash.Proof.cLeaf ℝ q6 q1471 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1474 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q772)
                                         have q1475 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q938) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q768) q944 q1472 (Cash.Proof.left1 _ _ _ _ _ q1473 q1474)
                                         have q1476 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨31999599996, 0, 0⟩) (⟨31999599996, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q772) rfl
                                         have q1477 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨31999599996, 0, 0⟩) (⟨0, 63999199992, 0⟩) (@Cash.Proof.epsR ℝ q6 q1471) (@Eq.refl Bool true)
                                         let q1478 := Cash.Proof.leaf ⟨31999599996, 0, 0⟩ q772
                                         let q1479 := Cash.Proof.leaf ⟨0, 63999199992, 0⟩ q1471
                                         have q1480 := Cash.Proof.mulL _ _ _ _ _ _ q1476 q1477 (@Cash.Proof.aj ℝ q6 q1478 q1479)
                                         have q1481 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1475)) q1480
                                         let q1482 := Cash.Proof.pre (Cash.L.Lg q1425) 1 Cash.Proof.eps
                                         have q1483 := @Cash.Proof.aLeaf ℝ q6 q1482 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1484 := @Cash.Proof.cLeaf ℝ q6 q1482 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q1485 := Cash.Proof.pre (Cash.L.Lg q1423) 1 Cash.Proof.eps
                                         let q1486 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1485
                                         have q1487 := Cash.Proof.left1 _ _ _ _ _ q1484 (@Cash.Proof.azr ℝ q6 q1486)
                                         have q1488 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1425) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1423) q1431 q1483 q1487
                                         have q1489 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1638400000, 0, 0⟩) (⟨1638400000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1485) (@Eq.refl Bool true)
                                         have q1490 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1638400000, 0, 0⟩) (⟨0, 3276800000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1482) (@Eq.refl Bool true)
                                         let q1491 := Cash.Proof.leaf ⟨1638400000, 0, 0⟩ q1485
                                         let q1492 := Cash.Proof.leaf ⟨0, 3276800000, 0⟩ q1482
                                         have q1493 := Cash.Proof.mulL _ _ _ _ _ _ q1489 q1490 (@Cash.Proof.aj ℝ q6 q1491 q1492)
                                         have q1494 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1488)) q1493
                                         have q1495 := Cash.Proof.hadd _ _ _ _ _ q1481 q1494 (@Cash.Proof.both ℝ _ q1478 q1479 q1491 q1492 _ _ _ (@Cash.Proof.aj ℝ _ q1478 q1491) (@Cash.Proof.aj ℝ _ q1479 q1492) (@Cash.Proof.aj ℝ _ _ _))
                                         let q1496 := Cash.Proof.node q1478 q1491
                                         let q1497 := Cash.Proof.node q1465 q1496
                                         have q1498 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1465 q1496) (@Cash.Proof.aj ℝ q6 q1497 q1466)
                                         let q1499 := Cash.Proof.node q1497 q1466
                                         have q1500 := Cash.Proof.left1 _ _ _ _ _ q1498 (@Cash.Proof.aj ℝ q6 q1468 q1499)
                                         have q1501 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1468 q1499) (Cash.Proof.node q1479 q1492)
                                         have q1502 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q1470 q1495 (Cash.Proof.right0 _ _ _ _ _ q1500 q1501)
                                         let q1503 := Cash.Proof.node q1380 q1401
                                         let q1504 := Cash.Proof.node q1503 q1497
                                         have q1505 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1503 q1497) (@Cash.Proof.aj ℝ q6 q1504 q1466)
                                         let q1506 := Cash.Proof.node q1468 q1400
                                         let q1507 := Cash.Proof.node q1504 q1466
                                         have q1508 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1400 q1468) q1505 (@Cash.Proof.aj ℝ q6 q1506 q1507)
                                         let q1509 := Cash.Proof.node q1492 q1381
                                         have q1510 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1381 q1492) (@Cash.Proof.aj ℝ q6 q1479 q1509)
                                         have q1511 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1506 q1507) (Cash.Proof.node q1479 q1509)
                                         have q1512 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1403 q1502 (Cash.Proof.both _ _ _ _ _ _ _ q1508 q1510 q1511)
                                         have q1513 := @Cash.Proof.cLeaf ℝ q6 q1153 (⟨0, 204800000, 0⟩) (⟨204800000, 0, 0⟩) rfl
                                         have q1514 := @Cash.Proof.right0 ℝ _ q1465 q1496 q1163 Cash.Proof.z q1496 q1513 (@Cash.Proof.azl ℝ q6 q1496)
                                         let q1515 := Cash.Proof.node q1503 q1496
                                         have q1516 := @Cash.Proof.right1 ℝ _ q1503 q1497 q1163 q1496 q1515 q1514 (@Cash.Proof.aj ℝ q6 q1503 q1496)
                                         have q1517 := Cash.Proof.left1 _ _ _ _ _ q1516 (@Cash.Proof.aj ℝ q6 q1353 q1515)
                                         let q1518 := Cash.Proof.node q1243 q1466
                                         have q1519 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1243 q1466) (@Cash.Proof.aj ℝ q6 q1205 q1518)
                                         let q1520 := Cash.Proof.node q1353 q1515
                                         let q1521 := Cash.Proof.node q1205 q1518
                                         have q1522 := Cash.Proof.both _ _ _ _ _ _ _ q1517 q1519 (@Cash.Proof.aj ℝ q6 q1520 q1521)
                                         let q1523 := Cash.Proof.node q1333 q1400
                                         have q1524 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1333 q1400) (@Cash.Proof.aj ℝ q6 q1327 q1523)
                                         let q1525 := Cash.Proof.node q1468 q1192
                                         let q1526 := Cash.Proof.node q1327 q1523
                                         have q1527 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1192 q1468) q1524 (@Cash.Proof.aj ℝ q6 q1525 q1526)
                                         have q1528 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1525 q1526) (Cash.Proof.node q1520 q1521)
                                         let q1529 := Cash.Proof.node q1381 q1360
                                         have q1530 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1360 q1381) (@Cash.Proof.aj ℝ q6 q1529 q1361)
                                         let q1531 := Cash.Proof.node q1529 q1361
                                         have q1532 := Cash.Proof.right1 _ _ _ _ _ q1530 (@Cash.Proof.aj ℝ q6 q1492 q1531)
                                         let q1533 := Cash.Proof.node q1218 q1479
                                         have q1534 := @Cash.Proof.aj ℝ q6 q1533 (Cash.Proof.node q1492 q1531)
                                         have q1535 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1218 q1479) q1532 q1534
                                         have q1536 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1527 q1522 q1528) q1535 (@Cash.Proof.aj ℝ _ _ _)
                                         let q1538 := Cash.Proof.pre (Cash.L.Lg q68) 1 Cash.Proof.eps
                                         have q1539 := @Cash.Proof.aLeaf ℝ q6 q1538 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1540 := @Cash.Proof.cLeaf ℝ q6 q1538 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q1541 := Cash.Proof.pre (Cash.L.Lg q66) 1 Cash.Proof.eps
                                         let q1542 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1541
                                         have q1543 := Cash.Proof.left1 _ _ _ _ _ q1540 (@Cash.Proof.azr ℝ q6 q1542)
                                         have q1544 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q68) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q66) q207 q1539 q1543
                                         have q1545 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨81918975989760000, 0, 0⟩) (⟨81918975989760000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1541) (@Eq.refl Bool true)
                                         have q1546 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨81918975989760000, 0, 0⟩) (⟨0, 163837951979520000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1538) (@Eq.refl Bool true)
                                         let q1547 := Cash.Proof.leaf ⟨81918975989760000, 0, 0⟩ q1541
                                         let q1548 := Cash.Proof.leaf ⟨0, 163837951979520000, 0⟩ q1538
                                         have q1549 := Cash.Proof.mulL _ _ _ _ _ _ q1545 q1546 (@Cash.Proof.aj ℝ q6 q1547 q1548)
                                         have q1550 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1544)) q1549
                                         have q1551 := @Cash.Proof.aLeaf ℝ q6 q1485 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1552 := @Cash.Proof.cLeaf ℝ q6 q1485 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q1553 := Cash.Proof.pre (Cash.L.Lg q1421) 1 Cash.Proof.eps
                                         let q1554 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1553
                                         have q1555 := Cash.Proof.left0 _ _ _ _ _ q1552 (@Cash.Proof.azl ℝ q6 q1554)
                                         have q1556 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1423) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1421) q1435 q1551 q1555
                                         have q1557 := @Cash.Proof.cLeaf ℝ q6 q1553 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q1558 := Cash.Proof.both _ _ _ _ _ _ _ q1552 q1557 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1559 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1485) rfl
                                         have q1560 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1553) rfl
                                         let q1561 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1553
                                         have q1562 := Cash.Proof.mulL _ _ _ _ _ _ q1559 q1560 (@Cash.Proof.aj ℝ q6 q1486 q1561)
                                         have q1563 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q1562 (Cash.L.negD _ _ 4 q1558 (Cash.L.packD _ _ q1556))
                                         have q1564 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1486 q1561) Cash.Proof.Kind.eq q1563
                                         have q1565 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1638400000, 0⟩) (⟨0, 1638400000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1485) rfl
                                         have q1566 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1638400000, 0⟩) (⟨819200000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1553) rfl
                                         let q1567 := Cash.Proof.leaf ⟨0, 1638400000, 0⟩ q1485
                                         let q1568 := Cash.Proof.leaf ⟨819200000, 0, 0⟩ q1553
                                         have q1569 := Cash.Proof.mulL _ _ _ _ _ _ q1565 q1566 (@Cash.Proof.aj ℝ q6 q1567 q1568)
                                         have q1570 := @Cash.Proof.aLeaf ℝ q6 q1211 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1571 := @Cash.Proof.cLeaf ℝ q6 q1211 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1572 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q792)
                                         have q1573 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q83) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q81) q159 q1570 (Cash.Proof.left0 _ _ _ _ _ q1571 q1572)
                                         have q1574 := @Cash.Proof.cLeaf ℝ q6 q792 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q1575 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1211) (Cash.Proof.leaf ⟨1, 0, 0⟩ q792) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1211) (Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ q792) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1571 q1574 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1576 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1211) rfl
                                         have q1577 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q792) rfl
                                         let q1578 := Cash.Proof.leaf ⟨0, 1, 1⟩ q792
                                         have q1579 := Cash.Proof.mulL _ _ _ _ _ _ q1576 q1577 (@Cash.Proof.aj ℝ q6 q1212 q1578)
                                         have q1580 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q1579 (Cash.L.negD _ _ 4 q1575 (Cash.L.packD _ _ q1573))
                                         have q1581 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1212 q1578) Cash.Proof.Kind.eq q1580
                                         have q1582 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 6399919999200000000, 0⟩) (⟨0, 6399919999200000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1211) rfl
                                         have q1583 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 6399919999200000000, 0⟩) (⟨3199959999600000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q792) rfl
                                         let q1584 := Cash.Proof.leaf ⟨0, 6399919999200000000, 0⟩ q1211
                                         let q1585 := Cash.Proof.leaf ⟨3199959999600000000, 0, 0⟩ q792
                                         have q1586 := Cash.Proof.mulL _ _ _ _ _ _ q1582 q1583 (@Cash.Proof.aj ℝ q6 q1584 q1585)
                                         have q1587 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                         have q1588 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q1587 rfl
                                         have q1589 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                         have q1590 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q1589 (@Eq.refl Bool true)
                                         have q1591 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                         have q1592 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨17857, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         have q1593 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q89 q96 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨15625, 0, 0⟩) rfl) q1588 q1590 (Cash.Proof.left0 _ _ _ _ _ q1591 q1592)
                                           (@Eq.refl Bool true)
                                         have q1594 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨17857, 0, 0⟩) (⟨0, 17857, 0⟩) rfl
                                         have q1595 := Cash.Proof.both _ _ _ _ _ _ _ q1591 q1594 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1596 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) q123 rfl
                                         have q1597 := Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) q125 rfl
                                         have q1598 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 17857, 248775⟩
                                           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         have q1599 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 248775⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q1596 q1597 q1598) (Cash.L.negD _ _ 1 q1595 (Cash.L.packD _ _ q1593))
                                         have q1600 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 17857, 248775⟩) (⟨17857, 0, 248775⟩) rfl
                                         have q1601 := Cash.Proof.both _ _ _ _ _ _ _ q134 q1600 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1602 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                           ⟨17857, 0, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q1601 q1599)
                                         have q1603 := @Cash.Proof.hpos ℝ q6 (⟨909797998697702400000000, 0, 2550⟩) rfl
                                         have q1604 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨909797998697702400000000, 0, 2550⟩) (⟨0, 909797998697702400000000, 2550⟩) q123 rfl
                                         have q1605 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨909797998697702400000000, 0, 2550⟩) (⟨25599679996800000000, 0, 0⟩) q125 rfl
                                         have q1606 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 909797998697702400000000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                           ⟨25599679996800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         have q1607 := Cash.Proof.hmul _ _ _ _ _ q1602 q1603 (Cash.Proof.mulL _ _ _ _ _ _ q1604 q1605 q1606)
                                         have q1608 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q1581 q1586) q1607 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q1584 q1585 _ _ _
                                           (@Cash.Proof.aj ℝ _ q1585 _) (@Cash.Proof.aj ℝ _ q1584 _)) (@Cash.Proof.aj ℝ _ _ _))
                                         have q1609 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q1564 q1569) q1608 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q1567 q1568 q1584 _ _ _ _
                                           (@Cash.Proof.ajs ℝ _ q1567 q1584) (@Cash.Proof.aj ℝ _ q1568 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                         let q1611 := Cash.Proof.node (Cash.Proof.node q1387 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1195)) q179
                                         have q1612 := @Cash.Proof.cLeaf ℝ q6 q1386 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         let q1613 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1195
                                         have q1614 := Cash.Proof.left0 _ _ _ _ _ q1612 (@Cash.Proof.azl ℝ q6 q1613)
                                         have q1615 := Cash.Proof.both _ _ _ _ _ _ _ q1614 q182 (@Cash.Proof.azr ℝ q6 q1613)
                                         have q1616 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q485) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q73)
                                           (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q483) q535 (@Cash.Proof.aj ℝ q6 q1387 q179) q1615
                                         have q1617 := @Cash.L.weaken ℝ _ q483 1 3 rfl (Cash.L.refute _ _ q537)
                                         have q1618 := @Cash.Proof.cLeaf ℝ q6 q1195 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q1619 := @Cash.Proof.both ℝ _ q1387 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1195) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1386) q1613 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1390 q1618
                                           (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1620 := Cash.Proof.both _ _ _ _ _ _ _ q1619 q1316 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1622 := fun (q1610 : Cash.L.D q1611 3) => Cash.L.orClash _ _ _ _ q1616 q1617 (Cash.L.negD _ _ _ q1620 q1610)
                                         have q1623 := @Cash.L.unpackD ℝ q6 q1611 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1622)
                                         have q1624 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1279983999840000, 0⟩) (⟨0, 1279983999840000, 0⟩) (@Cash.Proof.epsR ℝ q6 q178) rfl
                                         have q1625 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1279983999840000, 0⟩) (⟨0, 1279983999840000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1386) rfl
                                         have q1626 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1279983999840000, 0⟩) (⟨1279983999840000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1195) rfl
                                         let q1627 := Cash.Proof.leaf ⟨0, 1279983999840000, 0⟩ q1386
                                         let q1628 := Cash.Proof.leaf ⟨1279983999840000, 0, 0⟩ q1195
                                         have q1629 := Cash.Proof.mulL _ _ _ _ _ _ q1625 q1626 (@Cash.Proof.aj ℝ q6 q1627 q1628)
                                         let q1630 := Cash.Proof.leaf ⟨0, 1279983999840000, 0⟩ q178
                                         have q1631 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1627 q1628) q1630
                                         have q1632 := Cash.Proof.heqMul _ _ _ q1623 (Cash.Proof.mulL _ _ _ _ _ _ q1629 q1624 q1631)
                                         let q1633 := Cash.Proof.node q1627 q1567
                                         have q1634 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1567 q1627) (@Cash.Proof.aj ℝ q6 q1584 q1633)
                                         let q1635 := Cash.Proof.node q1568 (Cash.Proof.node q1585 (Cash.Proof.leaf ⟨25599679996800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                         let q1636 := Cash.Proof.node q1584 q1633
                                         let q1637 := Cash.Proof.node q1635 q1628
                                         have q1638 := Cash.Proof.both _ _ _ _ _ _ _ q1634 (@Cash.Proof.aj ℝ q6 q1635 q1628) (@Cash.Proof.aj ℝ q6 q1636 q1637)
                                         let q1639 := Cash.Proof.node q1636 q1637
                                         have q1640 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 909797998697702400000000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1639
                                         have q1641 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 909797998697702400000000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1639) q1630
                                         have q1642 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1638 q1640) q1641
                                         have q1643 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q1609 q1632 q1642
                                         let q1644 := Cash.Proof.node q1547 q1637
                                         have q1645 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1547 q1637) (@Cash.Proof.aj ℝ q6 q1636 q1644)
                                         let q1646 := Cash.Proof.node q1636 q1644
                                         have q1647 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 909797998697702400000000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1646
                                         have q1648 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 909797998697702400000000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1646) (Cash.Proof.node q1548 q1630)
                                         have q1649 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1645 q1647) (@Cash.Proof.aj ℝ q6 q1548 q1630) q1648
                                         have q1650 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q1550 q1643 q1649
                                         let q1651 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 5000 Cash.Proof.eps)
                                         let q1652 := Cash.Proof.pre q12 10000 Cash.Proof.eps
                                         let q1653 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1652
                                         have q1654 := Cash.Proof.preB q12 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q1655 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1654 rfl
                                         let q1656 := Cash.Proof.pre (Cash.L.Lg q1651) 1 Cash.Proof.eps
                                         have q1657 := @Cash.Proof.aLeaf ℝ q6 q1656 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1658 := @Cash.Proof.cLeaf ℝ q6 q1656 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q1659 := Cash.Proof.pre (Cash.L.Lg q1653) 1 Cash.Proof.eps
                                         let q1660 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1659
                                         have q1661 := Cash.Proof.left1 _ _ _ _ _ q1658 (@Cash.Proof.azr ℝ q6 q1660)
                                         have q1662 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1651) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1653) q1655 q1657 q1661
                                         have q1663 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨800000, 0, 0⟩) (⟨800000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1659) rfl
                                         have q1664 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨800000, 0, 0⟩) (⟨0, 1600000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1656) (@Eq.refl Bool true)
                                         let q1665 := Cash.Proof.leaf ⟨800000, 0, 0⟩ q1659
                                         let q1666 := Cash.Proof.leaf ⟨0, 1600000, 0⟩ q1656
                                         have q1667 := Cash.Proof.mulL _ _ _ _ _ _ q1663 q1664 (@Cash.Proof.aj ℝ q6 q1665 q1666)
                                         have q1668 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1662)) q1667
                                         have q1669 := @Cash.Proof.aLeaf ℝ q6 q1198 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1670 := @Cash.Proof.cLeaf ℝ q6 q1198 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1671 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q821)
                                         have q1672 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q481) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q479) q543 q1669 (Cash.Proof.left0 _ _ _ _ _ q1670 q1671)
                                         have q1673 := @Cash.Proof.cLeaf ℝ q6 q821 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q1674 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1198) (Cash.Proof.leaf ⟨1, 0, 0⟩ q821) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1198) (Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ q821) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1670 q1673 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1675 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1198) rfl
                                         have q1676 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q821) rfl
                                         let q1677 := Cash.Proof.leaf ⟨0, 1, 1⟩ q821
                                         have q1678 := Cash.Proof.mulL _ _ _ _ _ _ q1675 q1676 (@Cash.Proof.aj ℝ q6 q1199 q1677)
                                         have q1679 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q1678 (Cash.L.negD _ _ 4 q1674 (Cash.L.packD _ _ q1672))
                                         have q1680 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1199 q1677) Cash.Proof.Kind.eq q1679
                                         have q1681 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 639991999920000, 0⟩) (⟨0, 639991999920000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1198) rfl
                                         have q1682 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 639991999920000, 0⟩) (⟨319995999960000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q821) rfl
                                         let q1683 := Cash.Proof.leaf ⟨0, 639991999920000, 0⟩ q1198
                                         let q1684 := Cash.Proof.leaf ⟨319995999960000, 0, 0⟩ q821
                                         have q1685 := Cash.Proof.mulL _ _ _ _ _ _ q1681 q1682 (@Cash.Proof.aj ℝ q6 q1683 q1684)
                                         let q1686 := Cash.Proof.pre (Cash.L.Lg q1255) 1 Cash.Proof.eps
                                         have q1687 := @Cash.Proof.aLeaf ℝ q6 q1686 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1688 := @Cash.Proof.cLeaf ℝ q6 q1686 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q1689 := Cash.Proof.pre (Cash.L.Lg q1253) 1 Cash.Proof.eps
                                         have q1690 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1689)
                                         have q1691 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1255) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1253) q1000 q1687 (Cash.Proof.left1 _ _ _ _ _ q1688 q1690)
                                         have q1692 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 100000, 0⟩) (⟨0, 100000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1689) (@Eq.refl Bool true)
                                         have q1693 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 100000, 0⟩) (⟨200000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1686) (@Eq.refl Bool true)
                                         let q1694 := Cash.Proof.leaf ⟨0, 100000, 0⟩ q1689
                                         let q1695 := Cash.Proof.leaf ⟨200000, 0, 0⟩ q1686
                                         have q1696 := Cash.Proof.mulL _ _ _ _ _ _ q1692 q1693 (@Cash.Proof.aj ℝ q6 q1694 q1695)
                                         have q1697 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1691)) q1696
                                         have q1698 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1680 q1685) q1697 (@Cash.Proof.right0 ℝ _ q1694 q1695 _ _ _ (@Cash.Proof.left1 ℝ _ q1683 q1684 q1694 _ _
                                           (@Cash.Proof.aj ℝ _ q1684 q1694) (@Cash.Proof.aj ℝ _ q1683 _)) (@Cash.Proof.aj ℝ _ _ q1695))
                                         let q1699 := Cash.Proof.pre (Real.log q3) 1 Cash.Proof.eps
                                         have q1700 := @Cash.Proof.cLeaf ℝ q6 q1699 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q1701 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (Real.log q3)) q1700
                                         let q1702 := q3⁻¹
                                         let q1703 := Cash.Proof.pre (Real.log q1702) 1 Cash.Proof.eps
                                         have q1704 := @Cash.Proof.cLeaf ℝ q6 q1703 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q1705 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (Real.log q1702)) q1704
                                         let q1706 := Cash.Proof.leaf ⟨0, 1, 0⟩ q1703
                                         have q1707 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1699) q1706
                                         have q1708 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q1701 q1705 q1707) (And.right (And.right (Cash.L.Rules.inv q3)))
                                         have q1709 := @Cash.Proof.cLeaf ℝ q6 q1699 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q1710 := @Cash.Proof.cLeaf ℝ q6 q1703 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         let q1711 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1699
                                         let q1712 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1703
                                         have q1713 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q1699) q1706 q1711 q1712 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1709 q1710 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1714 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1711 q1712) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q1713 (Cash.L.packD _ _ q1708))
                                         have q1715 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 800000, 0⟩) (⟨0, 800000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1699) (@Eq.refl Bool true)
                                         have q1716 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 800000, 0⟩) (⟨0, 800000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1703) rfl
                                         let q1717 := Cash.Proof.leaf ⟨0, 800000, 0⟩ q1699
                                         let q1718 := Cash.Proof.leaf ⟨0, 800000, 0⟩ q1703
                                         have q1719 := Cash.Proof.mulL _ _ _ _ _ _ q1715 q1716 (@Cash.Proof.aj ℝ q6 q1717 q1718)
                                         have q1720 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1698 (Cash.Proof.heqMul _ _ _ q1714 q1719) (@Cash.Proof.both ℝ _ _ q1695 q1717 q1718 _ _ _ (@Cash.Proof.left1 ℝ _ q1683 _ q1717 _ _
                                           (@Cash.Proof.aj ℝ _ _ q1717) (@Cash.Proof.aj ℝ _ q1683 _)) (@Cash.Proof.aj ℝ _ q1695 q1718) (@Cash.Proof.aj ℝ _ _ _))
                                         have q1721 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q1668 q1720 (@Cash.Proof.both ℝ _ q1665 q1666 _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q1683 _ q1665 _ _ (@Cash.Proof.aj ℝ _ q1665 _)
                                           (@Cash.Proof.aj ℝ _ q1683 _)) (@Cash.Proof.right0 ℝ _ q1695 q1718 q1666 _ _ (@Cash.Proof.ajs ℝ _ q1666 q1695) (@Cash.Proof.aj ℝ _ _ q1718)) (@Cash.Proof.aj ℝ _ _ _))
                                         let q1723 := Cash.Proof.node q1375 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q1233) q342)
                                         have q1724 := Cash.Proof.preB q12 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q1725 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1724 rfl
                                         have q1726 := @Cash.Proof.cLeaf ℝ q6 q1374 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         let q1727 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1233
                                         have q1728 := Cash.Proof.left1 _ _ _ _ _ q340 (@Cash.Proof.azr ℝ q6 q1727)
                                         have q1729 := Cash.Proof.both _ _ _ _ _ _ _ q1726 q1728 (@Cash.Proof.azl ℝ q6 q1727)
                                         have q1730 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1368) q927 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1229) q1725 (@Cash.Proof.aj ℝ q6 q1375 q342) q1729
                                         let q1735 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 156 Cash.Proof.eps)
                                         have q1738 := fun (q1736 : Cash.L.D q1150 6) => Cash.L.Product.conflict _ _ _ q1152 _ _ _ (Cash.L.refute _ _ q1453) (Cash.L.refute _ _ q1453) q1736 rfl
                                         have q1739 := Cash.Proof.preB q12 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q1740 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1739 rfl
                                         have q1742 := fun (q1734 : Cash.L.D q1735 6) => Cash.L.Product.conflict _ _ _ q1740 _ _ _ (Cash.L.refute _ _ q1738) (Cash.L.refute _ _ q1738) q1734 (@Eq.refl Bool true)
                                         have q1743 := Cash.Proof.preB q12 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q1744 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1743 rfl
                                         have q1746 := fun (q1733 : Cash.L.D q1367 6) => Cash.L.Product.conflict _ _ _ q1744 _ _ _ (Cash.L.refute _ _ q1742) (Cash.L.refute _ _ q1742) q1733 (@Eq.refl Bool true)
                                         have q1748 := fun (q1732 : Cash.L.D q1368 6) => Cash.L.Product.conflict _ _ _ q1370 _ _ _ (Cash.L.refute _ _ q1746) (Cash.L.refute _ _ q1746) q1732 rfl
                                         have q1750 := fun (q1731 : Cash.L.D q1229 6) => Cash.L.Product.conflict _ _ _ q1725 _ _ _ (Cash.L.refute _ _ q1748) (Cash.L.refute _ _ q989) q1731 rfl
                                         have q1751 := @Cash.L.weaken ℝ _ q1229 1 3 rfl (Cash.L.refute _ _ q1750)
                                         have q1752 := @Cash.Proof.cLeaf ℝ q6 q1374 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q1753 := @Cash.Proof.cLeaf ℝ q6 q1233 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q1754 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q1233) q342 q1727 q14 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1753 q1027 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1755 := Cash.Proof.both _ _ _ _ _ _ _ q1752 q1754 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1757 := fun (q1722 : Cash.L.D q1723 3) => Cash.L.orClash _ _ _ _ q1730 q1751 (Cash.L.negD _ _ _ q1755 q1722)
                                         have q1758 := @Cash.L.unpackD ℝ q6 q1723 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1757)
                                         have q1759 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 12800000, 0⟩) (⟨0, 12800000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1374) rfl
                                         have q1760 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 12800000, 0⟩) (⟨12800000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1233) rfl
                                         have q1761 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 12800000, 0⟩) (⟨0, 12800000, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
                                         let q1762 := Cash.Proof.leaf ⟨12800000, 0, 0⟩ q1233
                                         let q1763 := Cash.Proof.leaf ⟨0, 12800000, 0⟩ q13
                                         have q1764 := Cash.Proof.mulL _ _ _ _ _ _ q1760 q1761 (@Cash.Proof.aj ℝ q6 q1762 q1763)
                                         let q1765 := Cash.Proof.leaf ⟨0, 12800000, 0⟩ q1374
                                         have q1766 := @Cash.Proof.aj ℝ q6 q1765 (Cash.Proof.node q1762 q1763)
                                         have q1767 := Cash.Proof.heqMul _ _ _ q1758 (Cash.Proof.mulL _ _ _ _ _ _ q1759 q1764 q1766)
                                         let q1768 := Cash.Proof.node q1665 (Cash.Proof.node (Cash.Proof.node q1684 q1694) q1717)
                                         let q1769 := Cash.Proof.node q1768 q1762
                                         have q1770 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1768 q1762) (@Cash.Proof.aj ℝ q6 q1769 q1763)
                                         let q1771 := Cash.Proof.node q1683 q1765
                                         let q1772 := Cash.Proof.node q1769 q1763
                                         have q1773 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1683 q1765) q1770 (@Cash.Proof.aj ℝ q6 q1771 q1772)
                                         let q1774 := Cash.Proof.node q1695 q1666
                                         let q1775 := Cash.Proof.node q1774 q1718
                                         have q1776 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1771 q1772) q1775
                                         have q1777 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1721 q1767 (Cash.Proof.left0 _ _ _ _ _ q1773 q1776)
                                         have q1780 := fun (q1778 : Cash.L.D q987 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q931) q927 q985 q986 _ _ 6 _ (Cash.L.refute _ _ q981)
                                           (@Cash.L.topD ℝ q6 q926) q983 q1778 rfl
                                         have q1781 := @Cash.Proof.cLeaf ℝ q6 q976 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q1782 := Cash.Proof.both _ _ _ _ _ _ _ q1781 q340 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1783 := Cash.L.negD _ _ _ q1782 (Cash.L.refute _ _ q1780)
                                         have q1784 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q976) q342) Cash.Proof.Kind.ge q1783
                                         have q1785 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨7999899999, 0, 0⟩) (⟨0, 7999899999, 0⟩) (@Cash.Proof.epsR ℝ q6 q976) rfl
                                         have q1786 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7999899999, 0, 0⟩) (⟨7999899999, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
                                         have q1787 := Cash.Proof.mulL _ _ _ _ _ _ q1785 q1786 (@Cash.Proof.aj ℝ _ _ _)
                                         have q1788 := Cash.Proof.hmul _ _ _ _ _ q1784 (@Cash.Proof.hpos ℝ q6 (⟨7999899999, 0, 0⟩) rfl) q1787
                                         let q1789 := Cash.Proof.pre (Cash.L.Lg q465) 1 Cash.Proof.eps
                                         have q1790 := @Cash.Proof.aLeaf ℝ q6 q1789 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1791 := @Cash.Proof.cLeaf ℝ q6 q1789 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q1792 := Cash.Proof.pre (Cash.L.Lg q463) 1 Cash.Proof.eps
                                         let q1793 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1792
                                         have q1794 := Cash.Proof.left1 _ _ _ _ _ q1791 (@Cash.Proof.azr ℝ q6 q1793)
                                         have q1795 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q465) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q463) q597 q1790 q1794
                                         have q1796 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4095948799488, 0, 0⟩) (⟨4095948799488, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1792) (@Eq.refl Bool true)
                                         have q1797 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4095948799488, 0, 0⟩) (⟨0, 8191897598976, 0⟩) (@Cash.Proof.epsR ℝ q6 q1789) (@Eq.refl Bool true)
                                         let q1798 := Cash.Proof.leaf ⟨4095948799488, 0, 0⟩ q1792
                                         let q1799 := Cash.Proof.leaf ⟨0, 8191897598976, 0⟩ q1789
                                         have q1800 := Cash.Proof.mulL _ _ _ _ _ _ q1796 q1797 (@Cash.Proof.aj ℝ q6 q1798 q1799)
                                         have q1801 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1795)) q1800
                                         have q1802 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q1788 q1801 (@Cash.Proof.right0 ℝ _ q1798 q1799 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q1798 _ _ (@Cash.Proof.aj ℝ _ _ q1798)
                                           (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q1799))
                                         let q1803 := Cash.Proof.leaf ⟨0, 7999899999, 0⟩ q976
                                         let q1804 := Cash.Proof.node q1803 q1683
                                         have q1805 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1683 q1803) (@Cash.Proof.aj ℝ q6 q1804 q1765)
                                         have q1806 := @Cash.Proof.aLeaf ℝ q6 q13 (⟨0, 12800000, 0⟩) (⟨7999899999, 0, 0⟩) (⟨7987099999, 0, 0⟩) rfl
                                         let q1807 := Cash.Proof.leaf ⟨7987099999, 0, 0⟩ q13
                                         have q1808 := Cash.Proof.right0 _ _ _ _ _ q1806 (@Cash.Proof.aj ℝ q6 q1807 q1798)
                                         let q1809 := Cash.Proof.node q1807 q1798
                                         have q1810 := Cash.Proof.left1 _ _ _ _ _ q1808 (@Cash.Proof.aj ℝ q6 q1769 q1809)
                                         let q1811 := Cash.Proof.node q1804 q1765
                                         let q1812 := Cash.Proof.node q1769 q1809
                                         have q1813 := Cash.Proof.both _ _ _ _ _ _ _ q1805 q1810 (@Cash.Proof.aj ℝ q6 q1811 q1812)
                                         have q1814 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1811 q1812) (Cash.Proof.node q1799 q1775)
                                         have q1815 := Cash.Proof.both _ _ _ _ _ _ _ q1813 (@Cash.Proof.ajs ℝ q6 q1775 q1799) q1814
                                         have q1816 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q1777 q1802 q1815
                                         let q1817 := Cash.Proof.node q1683 q1584
                                         have q1818 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1584 q1683) (@Cash.Proof.aj ℝ q6 q1803 q1817)
                                         let q1819 := Cash.Proof.node q1765 q1627
                                         have q1820 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1627 q1765) (@Cash.Proof.aj ℝ q6 q1819 q1567)
                                         let q1821 := Cash.Proof.node q1803 q1817
                                         let q1822 := Cash.Proof.node q1819 q1567
                                         have q1823 := Cash.Proof.both _ _ _ _ _ _ _ q1818 q1820 (@Cash.Proof.aj ℝ q6 q1821 q1822)
                                         let q1824 := Cash.Proof.node q1821 q1822
                                         let q1825 := Cash.Proof.node q1644 q1812
                                         have q1826 := Cash.Proof.both _ _ _ _ _ _ _ q1823 (@Cash.Proof.aj ℝ q6 q1644 q1812) (@Cash.Proof.aj ℝ q6 q1824 q1825)
                                         let q1827 := Cash.Proof.node q1824 q1825
                                         have q1828 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 909797998697702400000000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1827
                                         let q1829 := Cash.Proof.node q1630 q1718
                                         have q1830 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1630 q1718) (@Cash.Proof.aj ℝ q6 q1774 q1829)
                                         let q1831 := Cash.Proof.node q1799 q1548
                                         let q1832 := Cash.Proof.node q1774 q1829
                                         have q1833 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1548 q1799) q1830 (@Cash.Proof.aj ℝ q6 q1831 q1832)
                                         have q1834 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 909797998697702400000000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1827) (Cash.Proof.node q1831 q1832)
                                         have q1835 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1826 q1828) q1833 q1834
                                         have q1836 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q1650 q1816 q1835
                                         have q1837 := @Cash.Proof.cLeaf ℝ q6 q1198 (⟨639991999920000, 0, 0⟩) (⟨0, 639991999920000, 0⟩) rfl
                                         have q1838 := @Cash.Proof.cLeaf ℝ q6 q1211 (⟨6399919999200000000, 0, 0⟩) (⟨0, 6399919999200000000, 0⟩) rfl
                                         have q1839 := @Cash.Proof.both ℝ _ q1204 q1217 q1683 q1584 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1837 q1838 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1840 := @Cash.Proof.left1 ℝ _ q1193 q1222 q1817 Cash.Proof.z q1193 q1839 (@Cash.Proof.azr ℝ q6 q1193)
                                         let q1841 := Cash.Proof.node q1193 q1335
                                         have q1842 := @Cash.Proof.left0 ℝ _ q1223 q1335 q1817 q1193 q1841 q1840 (@Cash.Proof.aj ℝ q6 q1193 q1335)
                                         have q1843 := @Cash.Proof.cLeaf ℝ q6 q976 (⟨7999899999, 0, 0⟩) (⟨0, 7999899999, 0⟩) rfl
                                         have q1844 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨7999899999, 0, 0⟩ q976) q1351 q1803 Cash.Proof.z q1351 q1843 (@Cash.Proof.azl ℝ q6 q1351)
                                         have q1845 := Cash.Proof.both _ _ _ _ _ _ _ q1844 q1842 (@Cash.Proof.aj ℝ q6 q1351 q1841)
                                         have q1846 := @Cash.Proof.cLeaf ℝ q6 q1374 (⟨12800000, 0, 0⟩) (⟨0, 12800000, 0⟩) rfl
                                         have q1847 := @Cash.Proof.cLeaf ℝ q6 q1386 (⟨1279983999840000, 0, 0⟩) (⟨0, 1279983999840000, 0⟩) rfl
                                         have q1848 := @Cash.Proof.both ℝ _ q1380 q1401 q1765 q1627 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1846 q1847 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1849 := @Cash.Proof.cLeaf ℝ q6 q1485 (⟨1638400000, 0, 0⟩) (⟨0, 1638400000, 0⟩) rfl
                                         have q1850 := @Cash.Proof.left1 ℝ _ q1478 q1491 q1567 Cash.Proof.z q1478 q1849 (@Cash.Proof.azr ℝ q6 q1478)
                                         have q1851 := @Cash.Proof.both ℝ _ q1503 q1496 q1819 q1567 Cash.Proof.z q1478 q1478 q1848 q1850 (@Cash.Proof.azl ℝ q6 q1478)
                                         let q1852 := Cash.Proof.node q1351 q1841
                                         have q1853 := Cash.Proof.both _ _ _ _ _ _ _ q1845 q1851 (@Cash.Proof.aj ℝ q6 q1852 q1478)
                                         have q1854 := @Cash.Proof.cLeaf ℝ q6 q1195 (⟨0, 1279983999840000, 0⟩) (⟨1279983999840000, 0, 0⟩) rfl
                                         have q1855 := @Cash.Proof.right1 ℝ _ q1635 q1628 q1205 Cash.Proof.z q1635 q1854 (@Cash.Proof.azr ℝ q6 q1635)
                                         let q1856 := Cash.Proof.node q1547 q1635
                                         have q1857 := @Cash.Proof.right1 ℝ _ q1547 q1637 q1205 q1635 q1856 q1855 (@Cash.Proof.aj ℝ q6 q1547 q1635)
                                         have q1858 := @Cash.Proof.cLeaf ℝ q6 q1233 (⟨0, 12800000, 0⟩) (⟨12800000, 0, 0⟩) rfl
                                         have q1859 := @Cash.Proof.right1 ℝ _ q1768 q1762 q1243 Cash.Proof.z q1768 q1858 (@Cash.Proof.azr ℝ q6 q1768)
                                         have q1860 := @Cash.Proof.aLeaf ℝ q6 q13 (⟨0, 204800000, 0⟩) (⟨7987099999, 0, 0⟩) (⟨7782299999, 0, 0⟩) rfl
                                         let q1861 := Cash.Proof.leaf ⟨7782299999, 0, 0⟩ q13
                                         have q1862 := Cash.Proof.right0 _ _ _ _ _ q1860 (@Cash.Proof.aj ℝ q6 q1861 q1798)
                                         let q1863 := Cash.Proof.node q1861 q1798
                                         have q1864 := Cash.Proof.both _ _ _ _ _ _ _ q1859 q1862 (@Cash.Proof.aj ℝ q6 q1768 q1863)
                                         let q1865 := Cash.Proof.node q1768 q1863
                                         have q1866 := Cash.Proof.both _ _ _ _ _ _ _ q1857 q1864 (@Cash.Proof.aj ℝ q6 q1856 q1865)
                                         have q1867 := Cash.Proof.both _ _ _ _ _ _ _ q1853 q1866 (@Cash.Proof.aj ℝ _ _ _)
                                         have q1868 := @Cash.Proof.ajs ℝ q6 q1525 (Cash.Proof.leaf ⟨0, 909797998697702400000000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         let q1869 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 909797998697702400000000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1525
                                         have q1870 := Cash.Proof.left0 _ _ _ _ _ q1868 (@Cash.Proof.aj ℝ q6 q1869 q1526)
                                         have q1871 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1869 q1526) (Cash.Proof.node (Cash.Proof.node q1852 q1478) (Cash.Proof.node q1856 q1865))
                                         have q1872 := @Cash.Proof.aLeaf ℝ q6 q178 (⟨0, 675831551915520000, 0⟩) (⟨0, 1279983999840000, 0⟩) (⟨0, 677111535915360000, 0⟩) rfl
                                         let q1873 := Cash.Proof.leaf ⟨0, 677111535915360000, 0⟩ q178
                                         have q1874 := Cash.Proof.right0 _ _ _ _ _ q1872 (@Cash.Proof.aj ℝ q6 q1873 q1718)
                                         let q1875 := Cash.Proof.node q1873 q1718
                                         have q1876 := Cash.Proof.left1 _ _ _ _ _ q1874 (@Cash.Proof.aj ℝ q6 q1381 q1875)
                                         let q1877 := Cash.Proof.node q1381 q1875
                                         have q1878 := Cash.Proof.left0 _ _ _ _ _ q1876 (@Cash.Proof.aj ℝ q6 q1877 q1361)
                                         let q1879 := Cash.Proof.node q1666 q1492
                                         have q1880 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1492 q1666) (@Cash.Proof.aj ℝ q6 q1695 q1879)
                                         let q1881 := Cash.Proof.node q1695 q1879
                                         let q1882 := Cash.Proof.node q1877 q1361
                                         have q1883 := Cash.Proof.both _ _ _ _ _ _ _ q1880 q1878 (@Cash.Proof.aj ℝ q6 q1881 q1882)
                                         have q1884 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1831 q1533) (Cash.Proof.node q1881 q1882)
                                         have q1885 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1533 q1831) q1883 q1884
                                         have q1886 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1870 q1867 q1871) q1885 (@Cash.Proof.aj ℝ _ _ _)
                                         have q1888 := @Cash.Proof.cLeaf ℝ q6 q733 (⟨204800000, 0, 0⟩) (⟨0, 204800000, 0⟩) rfl
                                         have q1889 := @Cash.Proof.cLeaf ℝ q6 q795 (⟨1599979999800000000, 0, 0⟩) (⟨0, 1599979999800000000, 0⟩) rfl
                                         have q1890 := @Cash.Proof.left1 ℝ _ q1108 q801 q1192 Cash.Proof.z q1108 q1889 (@Cash.Proof.azr ℝ q6 q1108)
                                         have q1891 := @Cash.Proof.both ℝ _ q739 q1111 q1468 q1192 Cash.Proof.z q1108 q1108 q1888 q1890 (@Cash.Proof.azl ℝ q6 q1108)
                                         let q1892 := Cash.Proof.node q1108 q839
                                         have q1893 := @Cash.Proof.left0 ℝ _ q1113 q839 q1525 q1108 q1892 q1891 (@Cash.Proof.aj ℝ q6 q1108 q839)
                                         have q1894 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1301626700728723200000000, 0, 2550⟩)
                                           (⟨0, 909797998697702400000000, 2550⟩) (⟨153598079980800000000, 0, 0⟩) rfl
                                         have q1895 := @Cash.Proof.aj ℝ q6 q708 (Cash.Proof.leaf ⟨153598079980800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         let q1896 := Cash.Proof.node q708 (Cash.Proof.leaf ⟨153598079980800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         have q1897 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1894 q1895) q1893 (@Cash.Proof.aj ℝ q6 q1896 q1892)
                                         have q1898 := @Cash.Proof.cLeaf ℝ q6 q881 (⟨20479743997440000, 0, 0⟩) (⟨0, 20479743997440000, 0⟩) rfl
                                         have q1899 := @Cash.Proof.cLeaf ℝ q6 q1042 (⟨2559967999680000, 0, 0⟩) (⟨0, 2559967999680000, 0⟩) rfl
                                         have q1900 := @Cash.Proof.left0 ℝ _ q1048 q11 q1400 Cash.Proof.z q11 q1899 (@Cash.Proof.azl ℝ q6 q11)
                                         let q1901 := Cash.Proof.node q1023 q1333
                                         have q1902 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1023 q1333) q1900 (@Cash.Proof.aj ℝ q6 q1901 q11)
                                         let q1903 := Cash.Proof.node q1901 q11
                                         have q1904 := Cash.Proof.both _ _ _ _ _ _ _ q1898 q1902 (@Cash.Proof.azl ℝ q6 q1903)
                                         have q1905 := Cash.Proof.both _ _ _ _ _ _ _ q1897 q1904 (@Cash.Proof.aj ℝ _ _ q1903)
                                         have q1906 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1104 q679) (Cash.Proof.node (Cash.Proof.node q1896 q1892) q1903)
                                         have q1907 := @Cash.Proof.cLeaf ℝ q6 q361 (⟨0, 20479743997440000, 0⟩) (⟨20479743997440000, 0, 0⟩) rfl
                                         have q1908 := @Cash.Proof.aLeaf ℝ q6 q225 (⟨0, 65568, 0⟩) (⟨100000, 0, 0⟩) (⟨34432, 0, 0⟩) rfl
                                         let q1909 := Cash.Proof.leaf ⟨34432, 0, 0⟩ q225
                                         have q1910 := Cash.Proof.right1 _ _ _ _ _ q1908 (@Cash.Proof.aj ℝ q6 q1242 q1909)
                                         let q1911 := Cash.Proof.node q1242 q1909
                                         have q1912 := Cash.Proof.both _ _ _ _ _ _ _ q1910 q1907 (@Cash.Proof.azr ℝ q6 q1911)
                                         have q1913 := Cash.Proof.right1 _ _ _ _ _ q1912 (@Cash.Proof.aj ℝ q6 q1193 q1911)
                                         let q1914 := Cash.Proof.node q1193 q1911
                                         have q1915 := Cash.Proof.right1 _ _ _ _ _ q1913 (@Cash.Proof.aj ℝ q6 q1351 q1914)
                                         have q1916 := @Cash.Proof.cLeaf ℝ q6 q772 (⟨0, 31999599996, 0⟩) (⟨31999599996, 0, 0⟩) rfl
                                         have q1917 := @Cash.Proof.azr ℝ q6 (Cash.Proof.node q1351 q1914)
                                         have q1918 := @Cash.Proof.cLeaf ℝ q6 q792 (⟨0, 3199959999600000000, 0⟩) (⟨3199959999600000000, 0, 0⟩) rfl
                                         have q1919 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨25599679996800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         have q1920 := @Cash.Proof.aj ℝ q6 q1568 (Cash.Proof.leaf ⟨25599679996800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         have q1921 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q1918 q1919) q1920
                                         have q1922 := @Cash.Proof.aj ℝ q6 q1547 (Cash.Proof.node q1568 (Cash.Proof.leaf ⟨25599679996800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                           ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                         have q1923 := @Cash.Proof.cLeaf ℝ q6 q821 (⟨0, 319995999960000, 0⟩) (⟨319995999960000, 0, 0⟩) rfl
                                         have q1924 := @Cash.Proof.right0 ℝ _ q1684 q1694 q828 Cash.Proof.z q1694 q1923 (@Cash.Proof.azl ℝ q6 q1694)
                                         let q1925 := Cash.Proof.node q1694 q1717
                                         have q1926 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node q1684 q1694) q1717 q828 q1694 q1925 q1924 (@Cash.Proof.aj ℝ q6 q1694 q1717)
                                         have q1927 := Cash.Proof.right1 _ _ _ _ _ q1926 (@Cash.Proof.aj ℝ q6 q1665 q1925)
                                         have q1928 := @Cash.Proof.aLeaf ℝ q6 q13 (⟨100000, 0, 0⟩) (⟨7782299999, 0, 0⟩) (⟨7782399999, 0, 0⟩) rfl
                                         let q1929 := Cash.Proof.leaf ⟨7782399999, 0, 0⟩ q13
                                         have q1930 := Cash.Proof.right0 _ _ _ _ _ q1928 (@Cash.Proof.aj ℝ q6 q1929 q1798)
                                         have q1931 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1665 q1925) (Cash.Proof.node q1929 q1798)
                                         have q1932 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1921 q1922) (Cash.Proof.both _ _ _ _ _ _ _ q1927 q1930 q1931) (@Cash.Proof.aj ℝ _ _ _)
                                         have q1933 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1915 q1916 q1917) q1932 (@Cash.Proof.aj ℝ _ _ _)
                                         have q1934 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1905 q1906) q1933 (@Cash.Proof.aj ℝ _ _ _)
                                         let q1935 := Cash.Proof.node q1479 q652
                                         have q1936 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q652 q1479) (@Cash.Proof.aj ℝ q6 q1935 q900)
                                         let q1937 := Cash.Proof.node q639 q1218
                                         let q1938 := Cash.Proof.node q1935 q900
                                         have q1939 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q639 q1218) q1936 (@Cash.Proof.aj ℝ q6 q1937 q1938)
                                         have q1940 := @Cash.Proof.aj ℝ q6 q1831 (Cash.Proof.node q1937 q1938)
                                         let q1941 := Cash.Proof.node q1091 q1879
                                         have q1942 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1091 q1879) (@Cash.Proof.aj ℝ q6 q1695 q1941)
                                         let q1943 := Cash.Proof.node q1361 q1061
                                         have q1944 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1061 q1361) (@Cash.Proof.aj ℝ q6 q1134 q1943)
                                         let q1945 := Cash.Proof.node q1134 q1943
                                         have q1946 := Cash.Proof.right1 _ _ _ _ _ q1944 (@Cash.Proof.aj ℝ q6 q1877 q1945)
                                         have q1947 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1695 q1941) (Cash.Proof.node q1877 q1945)
                                         have q1948 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1939 q1940) (Cash.Proof.both _ _ _ _ _ _ _ q1942 q1946 q1947) (@Cash.Proof.aj ℝ _ _ _)
                                         have q1949 := Cash.Proof.both _ _ _ _ _ _ _ q1934 q1948 (@Cash.Proof.aj ℝ _ _ _)
                                         let q1952 := Cash.Proof.node (Cash.Proof.node q908 q1301) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1689)
                                         have q1957 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 100000, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1689) rfl
                                         have q1958 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 100000, 0⟩) (⟨0, 100000, 0⟩) (@Cash.Proof.epsR ℝ q6 q907) rfl
                                         have q1959 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 100000, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1248) rfl
                                         let q1960 := Cash.Proof.leaf ⟨0, 100000, 0⟩ q907
                                         let q1961 := Cash.Proof.leaf ⟨100000, 0, 0⟩ q1248
                                         have q1962 := Cash.Proof.mulL _ _ _ _ _ _ q1958 q1959 (@Cash.Proof.aj ℝ q6 q1960 q1961)
                                         let q1963 := Cash.Proof.node q1960 q1961
                                         let q1964 := Cash.Proof.leaf ⟨100000, 0, 0⟩ q1689
                                         have q1965 := Cash.Proof.mulL _ _ _ _ _ _ q1962 q1957 (@Cash.Proof.aj ℝ q6 q1963 q1964)
                                         let q1967 := Cash.Proof.pre (Cash.L.Lg q41) 1 Cash.Proof.eps
                                         let q1968 := Cash.Proof.node (Cash.Proof.node q694 q380) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1967)
                                         have q1969 := @Cash.Proof.cLeaf ℝ q6 q693 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q1970 := Cash.Proof.both _ _ _ _ _ _ _ q1969 q226 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         let q1971 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1967
                                         have q1972 := Cash.Proof.left0 _ _ _ _ _ q1970 (@Cash.Proof.azl ℝ q6 q1971)
                                         have q1973 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q43) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q58) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q41) q293
                                           (@Cash.Proof.aj ℝ q6 q694 q380) q1972
                                         have q1974 := @Cash.L.weaken ℝ _ q41 1 3 rfl (Cash.L.refute _ _ q247)
                                         have q1975 := @Cash.Proof.cLeaf ℝ q6 q1967 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q1976 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q694 q380 _ q229 _ _ _ q697 (@Cash.Proof.cLeaf ℝ _ q225 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q1975
                                           (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q1978 := fun (q1966 : Cash.L.D q1968 3) => Cash.L.orClash _ _ _ _ q1973 q1974 (Cash.L.negD _ _ _ q1976 q1966)
                                         have q1979 := @Cash.L.unpackD ℝ q6 q1968 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1978)
                                         have q1980 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1967) rfl
                                         have q1981 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q6 q693) rfl
                                         have q1982 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q6 q225) rfl
                                         have q1983 := Cash.Proof.mulL _ _ _ _ _ _ q1981 q1982 (@Cash.Proof.aj ℝ _ _ _)
                                         let q1984 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q693
                                         let q1985 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q1967
                                         have q1986 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1984 (Cash.Proof.leaf ⟨0, 1024, 0⟩ q225)) q1985
                                         have q1987 := Cash.Proof.heqMul _ _ _ q1979 (Cash.Proof.mulL _ _ _ _ _ _ q1983 q1980 q1986)
                                         let q1989 := Cash.Proof.pre (Cash.L.Lg q1419) 1 Cash.Proof.eps
                                         have q1990 := @Cash.Proof.aLeaf ℝ q6 q1989 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q1991 := @Cash.Proof.cLeaf ℝ q6 q1989 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q1992 := Cash.Proof.pre (Cash.L.Lg q1417) 1 Cash.Proof.eps
                                         let q1993 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1992
                                         have q1994 := Cash.Proof.left1 _ _ _ _ _ q1991 (@Cash.Proof.azr ℝ q6 q1993)
                                         have q1995 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1419) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1417) q1443 q1990 q1994
                                         have q1996 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨409600000, 0, 0⟩) (⟨409600000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1992) (@Eq.refl Bool true)
                                         have q1997 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨409600000, 0, 0⟩) (⟨0, 819200000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1989) (@Eq.refl Bool true)
                                         let q1998 := Cash.Proof.leaf ⟨409600000, 0, 0⟩ q1992
                                         let q1999 := Cash.Proof.leaf ⟨0, 819200000, 0⟩ q1989
                                         have q2000 := Cash.Proof.mulL _ _ _ _ _ _ q1996 q1997 (@Cash.Proof.aj ℝ q6 q1998 q1999)
                                         have q2001 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1995)) q2000
                                         let q2003 := Cash.Proof.pre (Cash.L.Lg q455) 1 Cash.Proof.eps
                                         have q2004 := @Cash.Proof.aLeaf ℝ q6 q2003 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2005 := @Cash.Proof.cLeaf ℝ q6 q2003 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q2006 := Cash.Proof.pre (Cash.L.Lg q453) 1 Cash.Proof.eps
                                         let q2007 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2006
                                         have q2008 := Cash.Proof.left1 _ _ _ _ _ q2005 (@Cash.Proof.azr ℝ q6 q2007)
                                         have q2009 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q455) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q453) q617 q2004 q2008
                                         have q2010 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨511993599936, 0, 0⟩) (⟨511993599936, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2006) (@Eq.refl Bool true)
                                         have q2011 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨511993599936, 0, 0⟩) (⟨0, 1023987199872, 0⟩) (@Cash.Proof.epsR ℝ q6 q2003) (@Eq.refl Bool true)
                                         let q2012 := Cash.Proof.leaf ⟨511993599936, 0, 0⟩ q2006
                                         let q2013 := Cash.Proof.leaf ⟨0, 1023987199872, 0⟩ q2003
                                         have q2014 := Cash.Proof.mulL _ _ _ _ _ _ q2010 q2011 (@Cash.Proof.aj ℝ q6 q2012 q2013)
                                         have q2015 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q2009)) q2014
                                         let q2017 := Cash.Proof.pre (Cash.L.Lg q53) 1 Cash.Proof.eps
                                         let q2018 := Cash.Proof.node (Cash.Proof.node q834 q380) (Cash.Proof.leaf ⟨0, 1, 0⟩ q2017)
                                         have q2019 := @Cash.Proof.cLeaf ℝ q6 q833 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q2020 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q833) q229 q834 q380 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2019 q226 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         let q2021 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2017
                                         have q2022 := Cash.Proof.left0 _ _ _ _ _ q2020 (@Cash.Proof.azl ℝ q6 q2021)
                                         have q2023 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q55) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q58) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q53) q278
                                           (@Cash.Proof.aj ℝ q6 q834 q380) q2022
                                         have q2024 := @Cash.L.weaken ℝ _ q53 1 3 rfl (Cash.L.refute _ _ q235)
                                         have q2025 := @Cash.Proof.cLeaf ℝ q6 q2017 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q2026 := @Cash.Proof.cLeaf ℝ q6 q833 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2027 := @Cash.Proof.cLeaf ℝ q6 q225 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2028 := @Cash.Proof.both ℝ _ q834 q380 (Cash.Proof.leaf ⟨0, 1, 0⟩ q833) q229 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2026 q2027 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2029 := Cash.Proof.both _ _ _ _ _ _ _ q2028 q2025 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2031 := fun (q2016 : Cash.L.D q2018 3) => Cash.L.orClash _ _ _ _ q2023 q2024 (Cash.L.negD _ _ _ q2029 q2016)
                                         have q2032 := @Cash.L.unpackD ℝ q6 q2018 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2031)
                                         have q2033 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32768, 0⟩) (⟨32768, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2017) rfl
                                         have q2034 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32768, 0⟩) (⟨0, 32768, 0⟩) (@Cash.Proof.epsR ℝ q6 q833) rfl
                                         have q2035 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32768, 0⟩) (⟨0, 32768, 0⟩) (@Cash.Proof.epsR ℝ q6 q225) rfl
                                         let q2036 := Cash.Proof.leaf ⟨0, 32768, 0⟩ q833
                                         let q2037 := Cash.Proof.leaf ⟨0, 32768, 0⟩ q225
                                         have q2038 := Cash.Proof.mulL _ _ _ _ _ _ q2034 q2035 (@Cash.Proof.aj ℝ q6 q2036 q2037)
                                         let q2039 := Cash.Proof.leaf ⟨32768, 0, 0⟩ q2017
                                         have q2040 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2036 q2037) q2039
                                         have q2041 := Cash.Proof.heqMul _ _ _ q2032 (Cash.Proof.mulL _ _ _ _ _ _ q2038 q2033 q2040)
                                         have q2042 := Cash.Proof.hadd _ _ _ _ _ q2015 q2041 (@Cash.Proof.right1 ℝ _ _ q2039 _ _ _ (@Cash.Proof.left0 ℝ _ q2012 q2013 q2039 _ _ (@Cash.Proof.aj ℝ _ q2012 q2039) (@Cash.Proof.aj ℝ _ _ q2013))
                                           (@Cash.Proof.aj ℝ _ _ _))
                                         have q2044 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                         have q2045 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q2046 := Cash.Proof.both _ _ _ _ _ _ _ q2044 q2045 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2047 := Cash.Proof.left0 _ _ _ _ _ q2046 (@Cash.Proof.azl ℝ q6 q130)
                                         have q2050 := fun (q2043 : Cash.L.D q138 1) => have q2048 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q6 (⟨6, 0, 0⟩) rfl) q132 (@Cash.L.negD ℝ _ q138 _ 1 q137 q2043) :);
                                           (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q88) q98 q100 q2047 _ _ _ _ (@Cash.L.topD ℝ q6 q88) q103 q122 q2048 (@Eq.refl Bool true) :)
                                         have q2051 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           (Cash.Proof.leaf ⟨0, 1, 5⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 5⟩ q128)) Cash.Proof.Kind.ge
                                           (Cash.L.negD _ _ _ q137 (Cash.L.refute _ _ q2050))
                                         have q2052 := @Cash.Proof.hpos ℝ q6 (⟨153598079980800000000, 0, 0⟩) rfl
                                         have q2053 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨153598079980800000000, 0, 0⟩) (⟨25599679996800000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q128) rfl
                                         have q2054 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨153598079980800000000, 0, 0⟩) (⟨0, 153598079980800000000, 0⟩) q123 rfl
                                         have q2055 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨153598079980800000000, 0, 0⟩) (⟨0, 25599679996800000000, 0⟩) q125 rfl
                                         have q2056 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 153598079980800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                           ⟨0, 25599679996800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         let q2057 := Cash.Proof.leaf ⟨25599679996800000000, 0, 0⟩ q128
                                         have q2058 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 153598079980800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           (Cash.Proof.leaf ⟨0, 25599679996800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q2057
                                         have q2059 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q2054 q2055 q2056) q2053 q2058
                                         have q2060 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q2042 (Cash.Proof.hmul _ _ _ _ _ q2051 q2052 q2059) (@Cash.Proof.both ℝ _ _ _ _ q2057 _ _ _
                                           (@Cash.Proof.both ℝ _ q2036 q2037 _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q2036 _) (@Cash.Proof.aj ℝ _ q2037 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left0 ℝ _ _ q2013 q2057 _ _
                                           (@Cash.Proof.aj ℝ _ _ q2057) (@Cash.Proof.aj ℝ _ _ q2013)) (@Cash.Proof.aj ℝ _ _ _))
                                         have q2061 := @Cash.Proof.aj ℝ q6 q1984 (Cash.Proof.leaf ⟨0, 153598079980800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         let q2062 := Cash.Proof.node q1984 (Cash.Proof.leaf ⟨0, 153598079980800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         have q2063 := Cash.Proof.right0 _ _ _ _ _ q2061 (@Cash.Proof.aj ℝ q6 q2062 q2036)
                                         let q2064 := Cash.Proof.node q2062 q2036
                                         have q2065 := Cash.Proof.left0 _ _ _ _ _ q2063 (@Cash.Proof.aj ℝ q6 q2064 q1963)
                                         have q2066 := @Cash.Proof.aLeaf ℝ q6 q225 (⟨0, 1024, 0⟩) (⟨0, 32768, 0⟩) (⟨0, 33792, 0⟩) rfl
                                         have q2067 := @Cash.Proof.ajs ℝ q6 q1964 (Cash.Proof.leaf ⟨0, 25599679996800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         let q2068 := Cash.Proof.leaf ⟨0, 33792, 0⟩ q225
                                         let q2069 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 25599679996800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1964
                                         have q2070 := Cash.Proof.both _ _ _ _ _ _ _ q2066 q2067 (@Cash.Proof.aj ℝ q6 q2068 q2069)
                                         let q2071 := Cash.Proof.node q2064 q1963
                                         let q2072 := Cash.Proof.node q2068 q2069
                                         have q2073 := Cash.Proof.both _ _ _ _ _ _ _ q2065 q2070 (@Cash.Proof.aj ℝ q6 q2071 q2072)
                                         let q2074 := Cash.Proof.node q1985 q1998
                                         let q2075 := Cash.Proof.node (Cash.Proof.node q2012 q2039) q2057
                                         let q2076 := Cash.Proof.node q2074 q2075
                                         have q2077 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2074 q2075) (@Cash.Proof.aj ℝ q6 q2076 q1999)
                                         let q2078 := Cash.Proof.node q2076 q1999
                                         have q2079 := Cash.Proof.right0 _ _ _ _ _ q2077 (@Cash.Proof.aj ℝ q6 q2078 q2013)
                                         have q2080 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2071 q2072) (Cash.Proof.node q2078 q2013)
                                         let q2083 := Cash.Proof.node (Cash.Proof.node q1554 q342) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1989)
                                         have q2084 := @Cash.Proof.cLeaf ℝ q6 q1553 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q2085 := Cash.Proof.both _ _ _ _ _ _ _ q2084 q340 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2086 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1989)
                                         have q2087 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1421) q927 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1419) q1439 (@Cash.Proof.aj ℝ q6 q1554 q342)
                                           (Cash.Proof.left0 _ _ _ _ _ q2085 q2086)
                                         have q2088 := @Cash.L.weaken ℝ _ q1419 1 3 rfl (Cash.L.refute _ _ q1441)
                                         have q2090 := fun (q2082 : Cash.L.D q2083 3) => Cash.L.orClash _ _ _ _ q2087 q2088 (@Cash.L.negD ℝ _ q2083 _ 3 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                           (@Cash.Proof.both ℝ _ q1554 q342 _ q14 _ _ _ q1557 q1027 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q1989 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q2082)
                                         have q2091 := @Cash.L.unpackD ℝ q6 q2083 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2090)
                                         have q2092 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 819200000, 0⟩) (⟨819200000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1989) rfl
                                         have q2093 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 819200000, 0⟩) (⟨0, 819200000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1553) rfl
                                         have q2094 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 819200000, 0⟩) (⟨0, 819200000, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
                                         have q2095 := Cash.Proof.mulL _ _ _ _ _ _ q2093 q2094 (@Cash.Proof.aj ℝ _ _ _)
                                         let q2096 := Cash.Proof.leaf ⟨0, 819200000, 0⟩ q1553
                                         let q2097 := Cash.Proof.leaf ⟨0, 819200000, 0⟩ q13
                                         let q2098 := Cash.Proof.node q2096 q2097
                                         let q2099 := Cash.Proof.leaf ⟨819200000, 0, 0⟩ q1989
                                         have q2100 := Cash.Proof.mulL _ _ _ _ _ _ q2095 q2092 (@Cash.Proof.aj ℝ q6 q2098 q2099)
                                         have q2101 := @Cash.Proof.aLeaf ℝ q6 q1236 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q2102 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 2500 Cash.Proof.eps)
                                         have q2103 := Cash.Proof.preB q12 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q2104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q2103 rfl
                                         have q2105 := @Cash.Proof.cLeaf ℝ q6 q1236 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q2106 := Cash.Proof.pre (Cash.L.Lg q2102) 1 Cash.Proof.eps
                                         let q2107 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2106
                                         have q2108 := Cash.Proof.left0 _ _ _ _ _ q2105 (@Cash.Proof.azl ℝ q6 q2107)
                                         have q2109 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1230) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q2102) q2104 q2101 q2108
                                         have q2110 := @Cash.Proof.cLeaf ℝ q6 q2106 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2111 := Cash.Proof.both _ _ _ _ _ _ _ q2105 q2110 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2112 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1236) rfl
                                         have q2113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q2106) rfl
                                         let q2114 := Cash.Proof.leaf ⟨0, 1, 1⟩ q2106
                                         have q2115 := Cash.Proof.mulL _ _ _ _ _ _ q2112 q2113 (@Cash.Proof.aj ℝ q6 q1237 q2114)
                                         have q2116 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2115 (Cash.L.negD _ _ 4 q2111 (Cash.L.packD _ _ q2109))
                                         have q2117 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1237 q2114) Cash.Proof.Kind.eq q2116
                                         have q2118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 6400000, 0⟩) (⟨0, 6400000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1236) rfl
                                         have q2119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 6400000, 0⟩) (⟨3200000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2106) rfl
                                         let q2120 := Cash.Proof.leaf ⟨0, 6400000, 0⟩ q1236
                                         let q2121 := Cash.Proof.leaf ⟨3200000, 0, 0⟩ q2106
                                         have q2122 := Cash.Proof.mulL _ _ _ _ _ _ q2118 q2119 (@Cash.Proof.aj ℝ q6 q2120 q2121)
                                         have q2123 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2091 q2100) (Cash.Proof.heqMul _ _ _ q2117 q2122) (@Cash.Proof.both ℝ _ q2098 q2099 q2120 q2121 _ _ _
                                           (@Cash.Proof.ajs ℝ _ q2098 q2120) (@Cash.Proof.aj ℝ _ q2099 q2121) (@Cash.Proof.aj ℝ _ _ _))
                                         let q2125 := Cash.Proof.node (Cash.Proof.node q442 q758) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1789)
                                         have q2126 := @Cash.Proof.cLeaf ℝ q6 q757 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q2127 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q435) (Cash.Proof.leaf ⟨0, 1, 0⟩ q757) q442 q758 Cash.Proof.z Cash.Proof.z Cash.Proof.z q444 q2126 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2128 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1789)
                                         have q2129 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q467) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q434)
                                           (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q465) q593 (@Cash.Proof.ajs ℝ q6 q758 q442) (Cash.Proof.left0 _ _ _ _ _ q2127 q2128)
                                         have q2130 := @Cash.L.weaken ℝ _ q465 1 3 rfl (Cash.L.refute _ _ q595)
                                         have q2131 := @Cash.Proof.cLeaf ℝ q6 q1789 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q2132 := @Cash.Proof.cLeaf ℝ q6 q435 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2133 := @Cash.Proof.cLeaf ℝ q6 q757 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2134 := @Cash.Proof.both ℝ _ q442 q758 (Cash.Proof.leaf ⟨0, 1, 0⟩ q435) (Cash.Proof.leaf ⟨0, 1, 0⟩ q757) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2132 q2133 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2135 := Cash.Proof.both _ _ _ _ _ _ _ q2134 q2131 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2137 := fun (q2124 : Cash.L.D q2125 3) => Cash.L.orClash _ _ _ _ q2129 q2130 (Cash.L.negD _ _ _ q2135 q2124)
                                         have q2138 := @Cash.L.unpackD ℝ q6 q2125 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2137)
                                         have q2139 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8191897598976, 0⟩) (⟨8191897598976, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1789) rfl
                                         have q2140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8191897598976, 0⟩) (⟨0, 8191897598976, 0⟩) (@Cash.Proof.epsR ℝ q6 q435) rfl
                                         have q2141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8191897598976, 0⟩) (⟨0, 8191897598976, 0⟩) (@Cash.Proof.epsR ℝ q6 q757) rfl
                                         let q2142 := Cash.Proof.leaf ⟨0, 8191897598976, 0⟩ q435
                                         let q2143 := Cash.Proof.leaf ⟨0, 8191897598976, 0⟩ q757
                                         have q2144 := Cash.Proof.mulL _ _ _ _ _ _ q2140 q2141 (@Cash.Proof.aj ℝ q6 q2142 q2143)
                                         let q2145 := Cash.Proof.node q2142 q2143
                                         let q2146 := Cash.Proof.leaf ⟨8191897598976, 0, 0⟩ q1789
                                         have q2147 := Cash.Proof.mulL _ _ _ _ _ _ q2144 q2139 (@Cash.Proof.aj ℝ q6 q2145 q2146)
                                         have q2148 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q2123 (Cash.Proof.heqMul _ _ _ q2138 q2147) (@Cash.Proof.both ℝ _ _ _ q2145 q2146 _ _ _ (@Cash.Proof.ajs ℝ _ _ q2145)
                                           (@Cash.Proof.aj ℝ _ _ q2146) (@Cash.Proof.aj ℝ _ _ _))
                                         have q2149 := @Cash.Proof.aLeaf ℝ q6 q1168 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2150 := @Cash.Proof.cLeaf ℝ q6 q1168 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2151 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1538)
                                         have q2152 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q70) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q68) q204 q2149 (Cash.Proof.left0 _ _ _ _ _ q2150 q2151)
                                         have q2153 := @Cash.Proof.cLeaf ℝ q6 q1538 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2154 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1168) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1538) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1168) (Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ q1538) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2150 q2153 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2155 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1168) rfl
                                         have q2156 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1538) rfl
                                         let q2157 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1538
                                         have q2158 := Cash.Proof.mulL _ _ _ _ _ _ q2155 q2156 (@Cash.Proof.aj ℝ q6 q1169 q2157)
                                         have q2159 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2158 (Cash.L.negD _ _ 4 q2154 (Cash.L.packD _ _ q2152))
                                         have q2160 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1169 q2157) Cash.Proof.Kind.eq q2159
                                         have q2161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 327675903959040000, 0⟩) (⟨0, 327675903959040000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1168) rfl
                                         have q2162 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 327675903959040000, 0⟩) (⟨163837951979520000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1538) rfl
                                         let q2163 := Cash.Proof.leaf ⟨0, 327675903959040000, 0⟩ q1168
                                         let q2164 := Cash.Proof.leaf ⟨163837951979520000, 0, 0⟩ q1538
                                         have q2165 := Cash.Proof.mulL _ _ _ _ _ _ q2161 q2162 (@Cash.Proof.aj ℝ q6 q2163 q2164)
                                         let q2166 := Cash.Proof.pre (Cash.L.Lg q23) 1 Cash.Proof.eps
                                         have q2167 := @Cash.Proof.aLeaf ℝ q6 q2166 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2168 := @Cash.Proof.cLeaf ℝ q6 q2166 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q2169 := Cash.Proof.pre (Cash.L.Lg q21) 1 Cash.Proof.eps
                                         let q2170 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2169
                                         have q2171 := Cash.Proof.left1 _ _ _ _ _ q2168 (@Cash.Proof.azr ℝ q6 q2170)
                                         have q2172 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q23) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q21) q319 q2167 q2171
                                         have q2173 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2169) (@Eq.refl Bool true)
                                         have q2174 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q6 q2166) (@Eq.refl Bool true)
                                         let q2175 := Cash.Proof.leaf ⟨8, 0, 0⟩ q2169
                                         let q2176 := Cash.Proof.leaf ⟨0, 16, 0⟩ q2166
                                         have q2177 := Cash.Proof.mulL _ _ _ _ _ _ q2173 q2174 (@Cash.Proof.aj ℝ q6 q2175 q2176)
                                         have q2178 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q2172)) q2177
                                         have q2179 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2160 q2165) q2178 (@Cash.Proof.left1 ℝ _ q2163 q2164 _ _ _ (@Cash.Proof.right0 ℝ _ q2175 q2176 q2164 _ _
                                           (@Cash.Proof.aj ℝ _ q2164 q2175) (@Cash.Proof.aj ℝ _ _ q2176)) (@Cash.Proof.aj ℝ _ q2163 _))
                                         let q2180 := Cash.Proof.node q2163 q2120
                                         have q2181 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2120 q2163) (@Cash.Proof.aj ℝ q6 q2180 q2098)
                                         let q2182 := Cash.Proof.node q2180 q2098
                                         have q2183 := Cash.Proof.left1 _ _ _ _ _ q2181 (@Cash.Proof.aj ℝ q6 q2145 q2182)
                                         let q2184 := Cash.Proof.node (Cash.Proof.node q2099 q2121) q2146
                                         let q2185 := Cash.Proof.node q2164 q2175
                                         let q2186 := Cash.Proof.node q2184 q2185
                                         have q2187 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2184 q2185) (@Cash.Proof.aj ℝ q6 q2186 q2176)
                                         have q2188 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2145 q2182) (Cash.Proof.node q2186 q2176)
                                         have q2189 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2148 q2179 (Cash.Proof.both _ _ _ _ _ _ _ q2183 q2187 q2188)
                                         let q2190 := Cash.Proof.node q2143 q2036
                                         have q2191 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2036 q2143) (@Cash.Proof.aj ℝ q6 q2062 q2190)
                                         let q2192 := Cash.Proof.node q2062 q2190
                                         have q2193 := Cash.Proof.left0 _ _ _ _ _ q2191 (@Cash.Proof.aj ℝ q6 q2192 q1963)
                                         let q2194 := Cash.Proof.node q2192 q1963
                                         have q2195 := Cash.Proof.right1 _ _ _ _ _ q2193 (@Cash.Proof.aj ℝ q6 q2142 q2194)
                                         let q2196 := Cash.Proof.node q2120 q2068
                                         have q2197 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2068 q2120) (@Cash.Proof.aj ℝ q6 q2163 q2196)
                                         have q2198 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 25599679996800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q2096
                                         let q2199 := Cash.Proof.node q2096 (Cash.Proof.leaf ⟨0, 25599679996800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         let q2200 := Cash.Proof.node q1964 q2097
                                         have q2201 := Cash.Proof.both _ _ _ _ _ _ _ q2198 (@Cash.Proof.aj ℝ q6 q1964 q2097) (@Cash.Proof.aj ℝ q6 q2199 q2200)
                                         let q2202 := Cash.Proof.node q2163 q2196
                                         let q2203 := Cash.Proof.node q2199 q2200
                                         have q2204 := Cash.Proof.both _ _ _ _ _ _ _ q2197 q2201 (@Cash.Proof.aj ℝ q6 q2202 q2203)
                                         let q2205 := Cash.Proof.node q2202 q2203
                                         have q2206 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2142 q2194) q2205
                                         have q2207 := @Cash.Proof.cLeaf ℝ q6 q1989 (⟨0, 819200000, 0⟩) (⟨819200000, 0, 0⟩) rfl
                                         have q2208 := @Cash.Proof.right0 ℝ _ q2099 q2121 q1999 Cash.Proof.z q2121 q2207 (@Cash.Proof.azl ℝ q6 q2121)
                                         let q2209 := Cash.Proof.node q2121 q2146
                                         have q2210 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node q2099 q2121) q2146 q1999 q2121 q2209 q2208 (@Cash.Proof.aj ℝ q6 q2121 q2146)
                                         have q2211 := Cash.Proof.right0 _ _ _ _ _ q2210 (@Cash.Proof.aj ℝ q6 q2209 q2185)
                                         let q2212 := Cash.Proof.node q2209 q2185
                                         have q2213 := Cash.Proof.left1 _ _ _ _ _ q2211 (@Cash.Proof.aj ℝ q6 q2076 q2212)
                                         have q2214 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2076 q2212) (Cash.Proof.node q2013 q2176)
                                         have q2215 := Cash.Proof.both _ _ _ _ _ _ _ q2213 (@Cash.Proof.aj ℝ q6 q2013 q2176) q2214
                                         have q2216 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q2195 q2204 q2206) q2215 (@Cash.Proof.aj ℝ _ _ _)
                                         let q2218 := Cash.Proof.pre (Cash.L.Lg q451) 1 Cash.Proof.eps
                                         have q2219 := @Cash.Proof.aLeaf ℝ q6 q2218 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2220 := @Cash.Proof.cLeaf ℝ q6 q2218 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2221 := @Cash.Proof.left1 ℝ _ q441 (Cash.Proof.leaf ⟨0, 2, 0⟩ q2218) (Cash.Proof.leaf ⟨2, 0, 0⟩ q2218) Cash.Proof.z q441 q2220 (@Cash.Proof.azr ℝ q6 q441)
                                         have q2222 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q451) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q436) q625 q2219 q2221
                                         have q2223 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨127998399984, 0, 0⟩) (⟨127998399984, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q437) rfl
                                         have q2224 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨127998399984, 0, 0⟩) (⟨0, 255996799968, 0⟩) (@Cash.Proof.epsR ℝ q6 q2218) (@Eq.refl Bool true)
                                         let q2225 := Cash.Proof.leaf ⟨127998399984, 0, 0⟩ q437
                                         let q2226 := Cash.Proof.leaf ⟨0, 255996799968, 0⟩ q2218
                                         have q2227 := Cash.Proof.mulL _ _ _ _ _ _ q2223 q2224 (@Cash.Proof.aj ℝ q6 q2225 q2226)
                                         have q2228 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q2222)) q2227
                                         have q2229 := @Cash.Proof.aLeaf ℝ q6 q128 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2230 := @Cash.Proof.cLeaf ℝ q6 q128 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2231 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1208)
                                         have q2232 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q88) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q85) q154 q2229 (Cash.Proof.left0 _ _ _ _ _ q2230 q2231)
                                         have q2233 := @Cash.Proof.cLeaf ℝ q6 q1208 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2234 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q128) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1208) (Cash.Proof.leaf ⟨2, 0, 0⟩ q128) (Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ q1208) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2230 q2233 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2235 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q128) rfl
                                         have q2236 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1208) rfl
                                         let q2237 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1208
                                         have q2238 := Cash.Proof.mulL _ _ _ _ _ _ q2235 q2236 (@Cash.Proof.aj ℝ q6 q130 q2237)
                                         have q2239 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2238 (Cash.L.negD _ _ 4 q2234 (Cash.L.packD _ _ q2232))
                                         have q2240 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q130 q2237) Cash.Proof.Kind.eq q2239
                                         have q2241 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 25599679996800000000, 0⟩) (⟨0, 25599679996800000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q128) rfl
                                         have q2242 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 25599679996800000000, 0⟩) (⟨12799839998400000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1208) rfl
                                         let q2243 := Cash.Proof.leaf ⟨0, 25599679996800000000, 0⟩ q128
                                         let q2244 := Cash.Proof.leaf ⟨12799839998400000000, 0, 0⟩ q1208
                                         have q2245 := Cash.Proof.mulL _ _ _ _ _ _ q2241 q2242 (@Cash.Proof.aj ℝ q6 q2243 q2244)
                                         have q2246 := Cash.Proof.hadd _ _ _ _ _ q2228 (Cash.Proof.heqMul _ _ _ q2240 q2245) (@Cash.Proof.left0 ℝ _ q2225 q2226 _ _ _ (@Cash.Proof.right1 ℝ _ q2243 q2244 q2225 _ _
                                           (@Cash.Proof.aj ℝ _ q2225 q2244) (@Cash.Proof.aj ℝ _ q2243 _)) (@Cash.Proof.aj ℝ _ _ q2226))
                                         let q2247 := Cash.Proof.pre (Cash.L.Lg q499) 1 Cash.Proof.eps
                                         have q2248 := @Cash.Proof.aLeaf ℝ q6 q2247 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2249 := @Cash.Proof.cLeaf ℝ q6 q2247 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q2250 := Cash.Proof.pre (Cash.L.Lg q497) 1 Cash.Proof.eps
                                         let q2251 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2250
                                         have q2252 := Cash.Proof.left1 _ _ _ _ _ q2249 (@Cash.Proof.azr ℝ q6 q2251)
                                         have q2253 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q499) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q497) q505 q2248 q2252
                                         have q2254 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40959487994880000, 0, 0⟩) (⟨40959487994880000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2250) (@Eq.refl Bool true)
                                         have q2255 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨40959487994880000, 0, 0⟩) (⟨0, 81918975989760000, 0⟩) (@Cash.Proof.epsR ℝ q6 q2247) (@Eq.refl Bool true)
                                         let q2256 := Cash.Proof.leaf ⟨40959487994880000, 0, 0⟩ q2250
                                         let q2257 := Cash.Proof.leaf ⟨0, 81918975989760000, 0⟩ q2247
                                         have q2258 := Cash.Proof.mulL _ _ _ _ _ _ q2254 q2255 (@Cash.Proof.aj ℝ q6 q2256 q2257)
                                         have q2259 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q2253)) q2258
                                         have q2260 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q2246 q2259 (@Cash.Proof.both ℝ _ _ q2226 q2256 q2257 _ _ _ (@Cash.Proof.left1 ℝ _ q2243 _ q2256 _ _ (@Cash.Proof.aj ℝ _ _ q2256)
                                           (@Cash.Proof.aj ℝ _ q2243 _)) (@Cash.Proof.ajs ℝ _ q2226 q2257) (@Cash.Proof.aj ℝ _ _ _))
                                         have q2261 := @Cash.Proof.aLeaf ℝ q6 q431 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2262 := @Cash.Proof.cLeaf ℝ q6 q431 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2263 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1471)
                                         have q2264 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q430) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q938) q940 q2261 (Cash.Proof.left0 _ _ _ _ _ q2262 q2263)
                                         have q2265 := @Cash.Proof.cLeaf ℝ q6 q1471 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2266 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q431) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1471) (Cash.Proof.leaf ⟨2, 0, 0⟩ q431) (Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ q1471) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2262 q2265 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2267 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q431) rfl
                                         have q2268 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1471) rfl
                                         let q2269 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1471
                                         have q2270 := Cash.Proof.mulL _ _ _ _ _ _ q2267 q2268 (@Cash.Proof.aj ℝ q6 q432 q2269)
                                         have q2271 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2270 (Cash.L.negD _ _ 4 q2266 (Cash.L.packD _ _ q2264))
                                         have q2272 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q432 q2269) Cash.Proof.Kind.eq q2271
                                         have q2273 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 127998399984, 0⟩) (⟨0, 127998399984, 0⟩) (@Cash.Proof.epsR ℝ q6 q431) rfl
                                         have q2274 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 127998399984, 0⟩) (⟨63999199992, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1471) rfl
                                         let q2275 := Cash.Proof.leaf ⟨0, 127998399984, 0⟩ q431
                                         let q2276 := Cash.Proof.leaf ⟨63999199992, 0, 0⟩ q1471
                                         have q2277 := Cash.Proof.mulL _ _ _ _ _ _ q2273 q2274 (@Cash.Proof.aj ℝ q6 q2275 q2276)
                                         let q2278 := Cash.Proof.pre (Cash.L.Lg q49) 1 Cash.Proof.eps
                                         have q2279 := @Cash.Proof.aLeaf ℝ q6 q2278 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2280 := @Cash.Proof.cLeaf ℝ q6 q2278 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2281 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q642)
                                         have q2282 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q49) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q47) q286 q2279 (Cash.Proof.left1 _ _ _ _ _ q2280 q2281)
                                         have q2283 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q642) rfl
                                         have q2284 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4096, 0, 0⟩) (⟨0, 8192, 0⟩) (@Cash.Proof.epsR ℝ q6 q2278) (@Eq.refl Bool true)
                                         let q2285 := Cash.Proof.leaf ⟨4096, 0, 0⟩ q642
                                         let q2286 := Cash.Proof.leaf ⟨0, 8192, 0⟩ q2278
                                         have q2287 := Cash.Proof.mulL _ _ _ _ _ _ q2283 q2284 (@Cash.Proof.aj ℝ q6 q2285 q2286)
                                         have q2288 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q2282)) q2287
                                         have q2289 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2272 q2277) q2288 (@Cash.Proof.left1 ℝ _ q2275 q2276 _ _ _ (@Cash.Proof.right0 ℝ _ q2285 q2286 q2276 _ _
                                           (@Cash.Proof.aj ℝ _ q2276 q2285) (@Cash.Proof.aj ℝ _ _ q2286)) (@Cash.Proof.aj ℝ _ q2275 _))
                                         have q2290 := @Cash.Proof.aLeaf ℝ q6 q435 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2291 := @Cash.Proof.cLeaf ℝ q6 q435 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2292 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q892)
                                         have q2293 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q434) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q471) q581 q2290 (Cash.Proof.left0 _ _ _ _ _ q2291 q2292)
                                         have q2294 := @Cash.Proof.cLeaf ℝ q6 q892 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2295 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q435) (Cash.Proof.leaf ⟨1, 0, 0⟩ q892) (Cash.Proof.leaf ⟨2, 0, 0⟩ q435) (Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ q892) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2291 q2294 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2296 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q435) rfl
                                         have q2297 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q892) rfl
                                         let q2298 := Cash.Proof.leaf ⟨0, 1, 1⟩ q892
                                         have q2299 := Cash.Proof.mulL _ _ _ _ _ _ q2296 q2297 (@Cash.Proof.aj ℝ q6 q442 q2298)
                                         have q2300 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2299 (Cash.L.negD _ _ 4 q2295 (Cash.L.packD _ _ q2293))
                                         have q2301 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q442 q2298) Cash.Proof.Kind.eq q2300
                                         have q2302 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 65535180791808, 0⟩) (⟨0, 65535180791808, 0⟩) (@Cash.Proof.epsR ℝ q6 q435) rfl
                                         have q2303 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 65535180791808, 0⟩) (⟨32767590395904, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q892) rfl
                                         let q2304 := Cash.Proof.leaf ⟨0, 65535180791808, 0⟩ q435
                                         let q2305 := Cash.Proof.leaf ⟨32767590395904, 0, 0⟩ q892
                                         have q2306 := Cash.Proof.mulL _ _ _ _ _ _ q2302 q2303 (@Cash.Proof.aj ℝ q6 q2304 q2305)
                                         have q2307 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q2289 (Cash.Proof.heqMul _ _ _ q2301 q2306) (@Cash.Proof.both ℝ _ q2275 _ q2304 q2305 _ _ _ (@Cash.Proof.aj ℝ _ q2275 q2304)
                                           (@Cash.Proof.left0 ℝ _ _ q2286 q2305 _ _ (@Cash.Proof.aj ℝ _ _ q2305) (@Cash.Proof.aj ℝ _ _ q2286)) (@Cash.Proof.aj ℝ _ _ _))
                                         let q2308 := Cash.Proof.pre (Cash.L.Lg q31) 1 Cash.Proof.eps
                                         have q2309 := @Cash.Proof.aLeaf ℝ q6 q2308 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2310 := @Cash.Proof.cLeaf ℝ q6 q2308 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q2311 := Cash.Proof.pre (Cash.L.Lg q29) 1 Cash.Proof.eps
                                         let q2312 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2311
                                         have q2313 := Cash.Proof.left1 _ _ _ _ _ q2310 (@Cash.Proof.azr ℝ q6 q2312)
                                         have q2314 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q31) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q29) q309 q2309 q2313
                                         have q2315 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2311) (@Eq.refl Bool true)
                                         have q2316 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ q6 q2308) (@Eq.refl Bool true)
                                         let q2317 := Cash.Proof.leaf ⟨64, 0, 0⟩ q2311
                                         let q2318 := Cash.Proof.leaf ⟨0, 128, 0⟩ q2308
                                         have q2319 := Cash.Proof.mulL _ _ _ _ _ _ q2315 q2316 (@Cash.Proof.aj ℝ q6 q2317 q2318)
                                         have q2320 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q2314)) q2319
                                         let q2321 := Cash.Proof.pre (Cash.L.Lg q461) 1 Cash.Proof.eps
                                         have q2322 := @Cash.Proof.aLeaf ℝ q6 q2321 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2323 := @Cash.Proof.cLeaf ℝ q6 q2321 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q2324 := Cash.Proof.pre (Cash.L.Lg q459) 1 Cash.Proof.eps
                                         let q2325 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2324
                                         have q2326 := Cash.Proof.left1 _ _ _ _ _ q2323 (@Cash.Proof.azr ℝ q6 q2325)
                                         have q2327 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q461) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q459) q605 q2322 q2326
                                         have q2328 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2047974399744, 0, 0⟩) (⟨2047974399744, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2324) (@Eq.refl Bool true)
                                         have q2329 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2047974399744, 0, 0⟩) (⟨0, 4095948799488, 0⟩) (@Cash.Proof.epsR ℝ q6 q2321) (@Eq.refl Bool true)
                                         let q2330 := Cash.Proof.leaf ⟨2047974399744, 0, 0⟩ q2324
                                         let q2331 := Cash.Proof.leaf ⟨0, 4095948799488, 0⟩ q2321
                                         have q2332 := Cash.Proof.mulL _ _ _ _ _ _ q2328 q2329 (@Cash.Proof.aj ℝ q6 q2330 q2331)
                                         have q2333 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q2327)) q2332
                                         have q2334 := Cash.Proof.hadd _ _ _ _ _ q2320 q2333 (@Cash.Proof.both ℝ _ q2317 q2318 q2330 q2331 _ _ _ (@Cash.Proof.aj ℝ _ q2317 q2330) (@Cash.Proof.aj ℝ _ q2318 q2331) (@Cash.Proof.aj ℝ _ _ _))
                                         let q2335 := Cash.Proof.node (Cash.Proof.node q2276 q2285) q2305
                                         let q2336 := Cash.Proof.node q2317 q2330
                                         let q2337 := Cash.Proof.node q2286 q2331
                                         have q2338 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2286 q2331) (@Cash.Proof.aj ℝ q6 q2318 q2337)
                                         let q2339 := Cash.Proof.node q2335 q2336
                                         let q2340 := Cash.Proof.node q2318 q2337
                                         have q2341 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2335 q2336) q2338 (@Cash.Proof.aj ℝ q6 q2339 q2340)
                                         let q2342 := Cash.Proof.node q2275 q2304
                                         have q2343 := @Cash.Proof.aj ℝ q6 q2342 (Cash.Proof.node q2339 q2340)
                                         have q2344 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2307 q2334 (Cash.Proof.left1 _ _ _ _ _ q2341 q2343)
                                         have q2345 := @Cash.Proof.aLeaf ℝ q6 q2017 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2346 := @Cash.Proof.cLeaf ℝ q6 q2017 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q2347 := Cash.Proof.pre (Cash.L.Lg q51) 1 Cash.Proof.eps
                                         let q2348 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2347
                                         have q2349 := Cash.Proof.left0 _ _ _ _ _ q2346 (@Cash.Proof.azl ℝ q6 q2348)
                                         have q2350 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q53) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q51) q281 q2345 q2349
                                         have q2351 := @Cash.Proof.cLeaf ℝ q6 q2347 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2352 := Cash.Proof.both _ _ _ _ _ _ _ q2346 q2351 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2353 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2017) rfl
                                         have q2354 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q2347) rfl
                                         have q2355 := Cash.Proof.mulL _ _ _ _ _ _ q2353 q2354 (@Cash.Proof.aj ℝ _ q2021 _)
                                         have q2356 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2355 (Cash.L.negD _ _ 4 q2352 (Cash.L.packD _ _ q2350))
                                         have q2357 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q2021 (Cash.Proof.leaf ⟨0, 1, 1⟩ q2347)) Cash.Proof.Kind.eq q2356
                                         have q2358 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32768, 0⟩) (⟨0, 32768, 0⟩) (@Cash.Proof.epsR ℝ q6 q2017) rfl
                                         have q2359 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32768, 0⟩) (⟨16384, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2347) rfl
                                         have q2360 := Cash.Proof.mulL _ _ _ _ _ _ q2358 q2359 (@Cash.Proof.aj ℝ _ _ _)
                                         let q2361 := Cash.Proof.leaf ⟨16384, 0, 0⟩ q2347
                                         let q2362 := Cash.Proof.leaf ⟨0, 32768, 0⟩ q2017
                                         let q2363 := Cash.Proof.node q2339 q2361
                                         have q2364 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2339 q2361) (@Cash.Proof.aj ℝ q6 q2362 q2363)
                                         let q2365 := Cash.Proof.node q2362 q2363
                                         have q2366 := Cash.Proof.left0 _ _ _ _ _ q2364 (@Cash.Proof.aj ℝ q6 q2365 q2340)
                                         have q2367 := @Cash.Proof.aj ℝ q6 q2342 (Cash.Proof.node q2365 q2340)
                                         have q2368 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q2344 (Cash.Proof.heqMul _ _ _ q2357 q2360) (Cash.Proof.left1 _ _ _ _ _ q2366 q2367)
                                         let q2369 := Cash.Proof.node q2225 q2244
                                         let q2370 := Cash.Proof.node q2369 q2256
                                         let q2371 := Cash.Proof.node q2362 q2243
                                         let q2372 := Cash.Proof.node q2370 q2363
                                         have q2373 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2243 q2362) (@Cash.Proof.aj ℝ q6 q2370 q2363) (@Cash.Proof.aj ℝ q6 q2371 q2372)
                                         let q2374 := Cash.Proof.node q2257 q2340
                                         have q2375 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2257 q2340) (@Cash.Proof.aj ℝ q6 q2374 q2226)
                                         let q2376 := Cash.Proof.node q2371 q2372
                                         let q2377 := Cash.Proof.node q2374 q2226
                                         have q2378 := Cash.Proof.both _ _ _ _ _ _ _ q2373 q2375 (@Cash.Proof.aj ℝ q6 q2376 q2377)
                                         have q2379 := @Cash.Proof.aj ℝ q6 q2342 (Cash.Proof.node q2376 q2377)
                                         have q2380 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2260 q2368 (Cash.Proof.right1 _ _ _ _ _ q2378 q2379)
                                         have q2381 := @Cash.Proof.aLeaf ℝ q6 q435 (⟨0, 8191897598976, 0⟩) (⟨0, 65535180791808, 0⟩) (⟨0, 73727078390784, 0⟩) rfl
                                         let q2382 := Cash.Proof.leaf ⟨0, 73727078390784, 0⟩ q435
                                         have q2383 := Cash.Proof.right1 _ _ _ _ _ q2381 (@Cash.Proof.aj ℝ q6 q2275 q2382)
                                         let q2384 := Cash.Proof.node q2275 q2382
                                         have q2385 := Cash.Proof.left0 _ _ _ _ _ q2383 (@Cash.Proof.aj ℝ q6 q2384 q2194)
                                         have q2386 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2384 q2194) q2205
                                         have q2387 := @Cash.Proof.cLeaf ℝ q6 q2017 (⟨32768, 0, 0⟩) (⟨0, 32768, 0⟩) rfl
                                         have q2388 := @Cash.Proof.left1 ℝ _ q2012 q2039 q2362 Cash.Proof.z q2012 q2387 (@Cash.Proof.azr ℝ q6 q2012)
                                         have q2389 := @Cash.Proof.cLeaf ℝ q6 q128 (⟨25599679996800000000, 0, 0⟩) (⟨0, 25599679996800000000, 0⟩) rfl
                                         have q2390 := @Cash.Proof.both ℝ _ (Cash.Proof.node q2012 q2039) q2057 q2362 q2243 q2012 Cash.Proof.z q2012 q2388 q2389 (@Cash.Proof.azr ℝ q6 q2012)
                                         have q2391 := Cash.Proof.left1 _ _ _ _ _ q2390 (@Cash.Proof.aj ℝ q6 q2074 q2012)
                                         let q2392 := Cash.Proof.node q2074 q2012
                                         have q2393 := Cash.Proof.left0 _ _ _ _ _ q2391 (@Cash.Proof.aj ℝ q6 q2392 q2212)
                                         have q2394 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2392 q2212) q2372
                                         let q2395 := Cash.Proof.node q2013 q2318
                                         have q2396 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2013 q2318) (@Cash.Proof.aj ℝ q6 q2395 q2337)
                                         let q2397 := Cash.Proof.node q2395 q2337
                                         have q2398 := Cash.Proof.right1 _ _ _ _ _ q2396 (@Cash.Proof.aj ℝ q6 q2257 q2397)
                                         have q2399 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2257 q2397) (Cash.Proof.node q2176 q2226)
                                         have q2400 := Cash.Proof.both _ _ _ _ _ _ _ q2398 (@Cash.Proof.aj ℝ q6 q2176 q2226) q2399
                                         have q2401 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q2393 q2394) q2400 (@Cash.Proof.aj ℝ _ _ _)
                                         have q2402 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q2385 q2386) q2401 (@Cash.Proof.aj ℝ _ _ _)
                                         let q2405 := Cash.Proof.node q1542 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q2247) q179)
                                         have q2406 := @Cash.Proof.cLeaf ℝ q6 q1541 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         let q2407 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2247
                                         have q2408 := Cash.Proof.left1 _ _ _ _ _ q182 (@Cash.Proof.azr ℝ q6 q2407)
                                         have q2409 := Cash.Proof.both _ _ _ _ _ _ _ q2406 q2408 (@Cash.Proof.azl ℝ q6 q2407)
                                         have q2410 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q66) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q73)
                                           (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q499) q501 (@Cash.Proof.aj ℝ q6 q1542 q179) q2409
                                         have q2411 := @Cash.L.weaken ℝ _ q499 1 3 rfl (Cash.L.refute _ _ q503)
                                         have q2412 := @Cash.Proof.cLeaf ℝ q6 q1541 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2413 := @Cash.Proof.cLeaf ℝ q6 q2247 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q2414 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q2247) q179 q2407 (Cash.Proof.leaf ⟨0, 1, 0⟩ q178) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2413 q1316 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2415 := Cash.Proof.both _ _ _ _ _ _ _ q2412 q2414 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2417 := fun (q2404 : Cash.L.D q2405 3) => Cash.L.orClash _ _ _ _ q2410 q2411 (Cash.L.negD _ _ _ q2415 q2404)
                                         have q2418 := @Cash.L.unpackD ℝ q6 q2405 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2417)
                                         have q2419 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 81918975989760000, 0⟩) (⟨0, 81918975989760000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1541) rfl
                                         have q2420 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 81918975989760000, 0⟩) (⟨81918975989760000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2247) rfl
                                         have q2421 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 81918975989760000, 0⟩) (⟨0, 81918975989760000, 0⟩) (@Cash.Proof.epsR ℝ q6 q178) rfl
                                         let q2422 := Cash.Proof.leaf ⟨81918975989760000, 0, 0⟩ q2247
                                         let q2423 := Cash.Proof.leaf ⟨0, 81918975989760000, 0⟩ q178
                                         have q2424 := Cash.Proof.mulL _ _ _ _ _ _ q2420 q2421 (@Cash.Proof.aj ℝ q6 q2422 q2423)
                                         let q2425 := Cash.Proof.leaf ⟨0, 81918975989760000, 0⟩ q1541
                                         have q2426 := @Cash.Proof.aj ℝ q6 q2425 (Cash.Proof.node q2422 q2423)
                                         have q2427 := Cash.Proof.heqMul _ _ _ q2418 (Cash.Proof.mulL _ _ _ _ _ _ q2419 q2424 q2426)
                                         have q2428 := @Cash.Proof.aLeaf ℝ q6 q2169 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2429 := @Cash.Proof.cLeaf ℝ q6 q2169 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q2430 := Cash.Proof.pre (Cash.L.Lg q19) 1 Cash.Proof.eps
                                         let q2431 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2430
                                         have q2432 := Cash.Proof.left0 _ _ _ _ _ q2429 (@Cash.Proof.azl ℝ q6 q2431)
                                         have q2433 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q21) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q19) q322 q2428 q2432
                                         have q2434 := @Cash.Proof.cLeaf ℝ q6 q2430 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2435 := Cash.Proof.both _ _ _ _ _ _ _ q2429 q2434 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2436 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2169) rfl
                                         have q2437 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q2430) rfl
                                         let q2438 := Cash.Proof.leaf ⟨0, 1, 1⟩ q2430
                                         have q2439 := Cash.Proof.mulL _ _ _ _ _ _ q2436 q2437 (@Cash.Proof.aj ℝ q6 q2170 q2438)
                                         have q2440 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2439 (Cash.L.negD _ _ 4 q2435 (Cash.L.packD _ _ q2433))
                                         have q2441 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q2170 q2438) Cash.Proof.Kind.eq q2440
                                         have q2442 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q6 q2169) rfl
                                         have q2443 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2430) rfl
                                         let q2444 := Cash.Proof.leaf ⟨0, 8, 0⟩ q2169
                                         let q2445 := Cash.Proof.leaf ⟨4, 0, 0⟩ q2430
                                         have q2446 := Cash.Proof.mulL _ _ _ _ _ _ q2442 q2443 (@Cash.Proof.aj ℝ q6 q2444 q2445)
                                         have q2447 := @Cash.Proof.aLeaf ℝ q6 q1699 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2448 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 (Real.log q3))
                                         have q2449 := @Cash.Proof.cLeaf ℝ q6 q1699 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q2450 := Cash.Proof.pre (Cash.L.Lg q1257) 1 Cash.Proof.eps
                                         let q2451 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2450
                                         have q2452 := Cash.Proof.left0 _ _ _ _ _ q2449 (@Cash.Proof.azl ℝ q6 q2451)
                                         have q2453 := Cash.L.sqLinked _ _ _ _ _ _ q2448 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1257) q995 q2447 q2452
                                         have q2454 := @Cash.Proof.cLeaf ℝ q6 q2450 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2455 := Cash.Proof.both _ _ _ _ _ _ _ q2449 q2454 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2456 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1699) rfl
                                         have q2457 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q2450) rfl
                                         let q2458 := Cash.Proof.leaf ⟨0, 1, 1⟩ q2450
                                         have q2459 := Cash.Proof.mulL _ _ _ _ _ _ q2456 q2457 (@Cash.Proof.aj ℝ q6 q1711 q2458)
                                         have q2460 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2459 (Cash.L.negD _ _ 4 q2455 (Cash.L.packD _ _ q2453))
                                         have q2461 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1711 q2458) Cash.Proof.Kind.eq q2460
                                         have q2462 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨800000, 0, 0⟩) (⟨800000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1699) rfl
                                         have q2463 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨800000, 0, 0⟩) (⟨0, 400000, 0⟩) (@Cash.Proof.epsR ℝ q6 q2450) rfl
                                         let q2464 := Cash.Proof.leaf ⟨800000, 0, 0⟩ q1699
                                         have q2465 := @Cash.Proof.aj ℝ q6 q2464 (Cash.Proof.leaf ⟨0, 400000, 0⟩ q2450)
                                         have q2466 := Cash.Proof.heqMul _ _ _ q2461 (Cash.Proof.mulL _ _ _ _ _ _ q2462 q2463 q2465)
                                         have q2467 := @Cash.Proof.aLeaf ℝ q6 q2450 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2468 := @Cash.Proof.cLeaf ℝ q6 q2450 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2469 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1686)
                                         have q2470 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1257) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1255) q997 q2467 (Cash.Proof.left0 _ _ _ _ _ q2468 q2469)
                                         have q2471 := @Cash.Proof.cLeaf ℝ q6 q1686 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2472 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q2450) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1686) (Cash.Proof.leaf ⟨2, 0, 0⟩ q2450) (Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ q1686) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2468 q2471 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2473 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2450) rfl
                                         have q2474 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1686) rfl
                                         let q2475 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1686
                                         have q2476 := Cash.Proof.mulL _ _ _ _ _ _ q2473 q2474 (@Cash.Proof.aj ℝ q6 q2451 q2475)
                                         have q2477 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2476 (Cash.L.negD _ _ 4 q2472 (Cash.L.packD _ _ q2470))
                                         have q2478 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q2451 q2475) Cash.Proof.Kind.eq q2477
                                         have q2479 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨400000, 0, 0⟩) (⟨400000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2450) rfl
                                         have q2480 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨400000, 0, 0⟩) (⟨0, 200000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1686) rfl
                                         let q2481 := Cash.Proof.leaf ⟨0, 200000, 0⟩ q1686
                                         have q2482 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨400000, 0, 0⟩ q2450) q2481
                                         have q2483 := Cash.Proof.heqMul _ _ _ q2478 (Cash.Proof.mulL _ _ _ _ _ _ q2479 q2480 q2482)
                                         have q2484 := Cash.Proof.hadd _ _ _ _ _ q2466 q2483 (@Cash.Proof.left1 ℝ _ q2464 _ _ q2481 _ (@Cash.Proof.right0 ℝ _ _ q2481 _ _ q2481 (@Cash.Proof.cLeaf ℝ _ q2450 _ _ (@Eq.refl Bool true))
                                           (@Cash.Proof.azl ℝ _ q2481)) (@Cash.Proof.aj ℝ _ q2464 q2481))
                                         have q2485 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q2441 q2446) q2484 (@Cash.Proof.right1 ℝ _ q2464 q2481 _ _ _ (@Cash.Proof.left1 ℝ _ q2444 q2445 q2481 _ _
                                           (@Cash.Proof.aj ℝ _ q2445 q2481) (@Cash.Proof.aj ℝ _ q2444 _)) (@Cash.Proof.aj ℝ _ q2464 _))
                                         let q2486 := Cash.Proof.node q2445 q2481
                                         let q2487 := Cash.Proof.node q2422 q2486
                                         have q2488 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2422 q2486) (@Cash.Proof.aj ℝ q6 q2487 q2423)
                                         let q2489 := Cash.Proof.node q2487 q2423
                                         have q2490 := Cash.Proof.right1 _ _ _ _ _ q2488 (@Cash.Proof.aj ℝ q6 q2444 q2489)
                                         have q2491 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2425 q2464) (Cash.Proof.node q2444 q2489)
                                         have q2492 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2425 q2464) q2490 q2491
                                         have q2493 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q2427 q2485 q2492
                                         have q2494 := @Cash.Proof.aLeaf ℝ q6 q1156 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2495 := @Cash.Proof.cLeaf ℝ q6 q1156 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q2496 := Cash.Proof.pre (Cash.L.Lg q1735) 1 Cash.Proof.eps
                                         let q2497 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2496
                                         have q2498 := Cash.Proof.left0 _ _ _ _ _ q2495 (@Cash.Proof.azl ℝ q6 q2497)
                                         have q2499 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1150) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1735) q1740 q2494 q2498
                                         have q2500 := @Cash.Proof.cLeaf ℝ q6 q2496 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2501 := Cash.Proof.both _ _ _ _ _ _ _ q2495 q2500 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2502 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1156) rfl
                                         have q2503 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q2496) rfl
                                         let q2504 := Cash.Proof.leaf ⟨0, 1, 1⟩ q2496
                                         have q2505 := Cash.Proof.mulL _ _ _ _ _ _ q2502 q2503 (@Cash.Proof.aj ℝ q6 q1157 q2504)
                                         have q2506 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2505 (Cash.L.negD _ _ 4 q2501 (Cash.L.packD _ _ q2499))
                                         have q2507 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1157 q2504) Cash.Proof.Kind.eq q2506
                                         have q2508 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 102400000, 0⟩) (⟨0, 102400000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1156) rfl
                                         have q2509 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 102400000, 0⟩) (⟨51200000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2496) rfl
                                         let q2510 := Cash.Proof.leaf ⟨0, 102400000, 0⟩ q1156
                                         let q2511 := Cash.Proof.leaf ⟨51200000, 0, 0⟩ q2496
                                         have q2512 := Cash.Proof.mulL _ _ _ _ _ _ q2508 q2509 (@Cash.Proof.aj ℝ q6 q2510 q2511)
                                         let q2514 := Cash.Proof.node q342 (Cash.Proof.node q1993 (Cash.Proof.leaf ⟨0, 1, 0⟩ q730))
                                         have q2515 := @Cash.Proof.cLeaf ℝ q6 q1992 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q2516 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q730)
                                         have q2517 := Cash.Proof.both _ _ _ _ _ _ _ q340 (Cash.Proof.left0 _ _ _ _ _ q2515 q2516) q2516
                                         have q2518 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1417) q927 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q726) q1447 (@Cash.Proof.ajs ℝ q6 q1993 q342) q2517
                                         have q2519 := @Cash.L.weaken ℝ _ q726 1 3 rfl (Cash.L.refute _ _ q1449)
                                         have q2520 := @Cash.Proof.cLeaf ℝ q6 q1992 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2521 := @Cash.Proof.cLeaf ℝ q6 q730 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q2522 := @Cash.Proof.both ℝ _ q1993 (Cash.Proof.leaf ⟨0, 1, 0⟩ q730) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1992) (Cash.Proof.leaf ⟨1, 0, 0⟩ q730) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2520 q2521
                                           (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2523 := Cash.Proof.both _ _ _ _ _ _ _ q1027 q2522 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2525 := fun (q2513 : Cash.L.D q2514 3) => Cash.L.orClash _ _ _ _ q2518 q2519 (Cash.L.negD _ _ _ q2523 q2513)
                                         have q2526 := @Cash.L.unpackD ℝ q6 q2514 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2525)
                                         have q2527 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 409600000, 0⟩) (⟨0, 409600000, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
                                         have q2528 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 409600000, 0⟩) (⟨0, 409600000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1992) rfl
                                         have q2529 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 409600000, 0⟩) (⟨409600000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q730) rfl
                                         let q2530 := Cash.Proof.leaf ⟨0, 409600000, 0⟩ q1992
                                         let q2531 := Cash.Proof.leaf ⟨409600000, 0, 0⟩ q730
                                         have q2532 := Cash.Proof.mulL _ _ _ _ _ _ q2528 q2529 (@Cash.Proof.aj ℝ q6 q2530 q2531)
                                         let q2533 := Cash.Proof.leaf ⟨0, 409600000, 0⟩ q13
                                         have q2534 := @Cash.Proof.aj ℝ q6 q2533 (Cash.Proof.node q2530 q2531)
                                         have q2535 := Cash.Proof.heqMul _ _ _ q2526 (Cash.Proof.mulL _ _ _ _ _ _ q2527 q2532 q2534)
                                         have q2536 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2507 q2512) q2535 (@Cash.Proof.both ℝ _ q2510 q2511 q2533 _ _ _ _ (@Cash.Proof.aj ℝ _ q2510 q2533)
                                           (@Cash.Proof.right1 ℝ _ q2530 q2531 q2511 _ _ (@Cash.Proof.aj ℝ _ q2511 q2531) (@Cash.Proof.aj ℝ _ q2530 _)) (@Cash.Proof.aj ℝ _ _ _))
                                         let q2537 := Cash.Proof.pre (Cash.L.Lg q457) 1 Cash.Proof.eps
                                         have q2538 := @Cash.Proof.aLeaf ℝ q6 q2537 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2539 := @Cash.Proof.cLeaf ℝ q6 q2537 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2540 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q2003)
                                         have q2541 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q457) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q455) q613 q2538 (Cash.Proof.left1 _ _ _ _ _ q2539 q2540)
                                         have q2542 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1023987199872, 0, 0⟩) (⟨1023987199872, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2003) rfl
                                         have q2543 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1023987199872, 0, 0⟩) (⟨0, 2047974399744, 0⟩) (@Cash.Proof.epsR ℝ q6 q2537) (@Eq.refl Bool true)
                                         let q2544 := Cash.Proof.leaf ⟨1023987199872, 0, 0⟩ q2003
                                         let q2545 := Cash.Proof.leaf ⟨0, 2047974399744, 0⟩ q2537
                                         have q2546 := Cash.Proof.mulL _ _ _ _ _ _ q2542 q2543 (@Cash.Proof.aj ℝ q6 q2544 q2545)
                                         have q2547 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q2541)) q2546
                                         have q2548 := @Cash.Proof.aLeaf ℝ q6 q1967 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2549 := @Cash.Proof.cLeaf ℝ q6 q1967 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q2550 := Cash.Proof.pre (Cash.L.Lg q39) 1 Cash.Proof.eps
                                         let q2551 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2550
                                         have q2552 := Cash.Proof.left0 _ _ _ _ _ q2549 (@Cash.Proof.azl ℝ q6 q2551)
                                         have q2553 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q41) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q39) q296 q2548 q2552
                                         have q2554 := @Cash.Proof.cLeaf ℝ q6 q2550 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2555 := Cash.Proof.both _ _ _ _ _ _ _ q2549 q2554 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2556 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1967) rfl
                                         have q2557 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q2550) rfl
                                         have q2558 := Cash.Proof.mulL _ _ _ _ _ _ q2556 q2557 (@Cash.Proof.aj ℝ _ q1971 _)
                                         have q2559 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2558 (Cash.L.negD _ _ 4 q2555 (Cash.L.packD _ _ q2553))
                                         have q2560 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1971 (Cash.Proof.leaf ⟨0, 1, 1⟩ q2550)) Cash.Proof.Kind.eq q2559
                                         have q2561 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q6 q1967) rfl
                                         have q2562 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1024, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2550) rfl
                                         have q2563 := Cash.Proof.mulL _ _ _ _ _ _ q2561 q2562 (@Cash.Proof.aj ℝ _ _ _)
                                         have q2564 := Cash.Proof.hadd _ _ _ _ _ q2547 (Cash.Proof.heqMul _ _ _ q2560 q2563) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ q2544 q2545 _ _ _ (@Cash.Proof.aj ℝ _ q2544 _)
                                           (@Cash.Proof.aj ℝ _ _ q2545)) (@Cash.Proof.aj ℝ _ _ _))
                                         have q2565 := @Cash.Proof.aLeaf ℝ q6 q2430 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2566 := @Cash.Proof.cLeaf ℝ q6 q2430 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2567 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1052)
                                         have q2568 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q19) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q17) q324 q2565 (Cash.Proof.left0 _ _ _ _ _ q2566 q2567)
                                         have q2569 := @Cash.Proof.cLeaf ℝ q6 q1052 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2570 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q2430) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1052) (Cash.Proof.leaf ⟨2, 0, 0⟩ q2430) (Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ q1052) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2566 q2569 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2571 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2430) rfl
                                         have q2572 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1052) (@Eq.refl Bool true)
                                         let q2573 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1052
                                         have q2574 := Cash.Proof.mulL _ _ _ _ _ _ q2571 q2572 (@Cash.Proof.aj ℝ q6 q2431 q2573)
                                         have q2575 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2574 (Cash.L.negD _ _ 4 q2570 (Cash.L.packD _ _ q2568))
                                         have q2576 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q2431 q2573) Cash.Proof.Kind.eq q2575
                                         have q2577 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q6 q2430) rfl
                                         have q2578 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1052) rfl
                                         let q2579 := Cash.Proof.leaf ⟨0, 4, 0⟩ q2430
                                         have q2580 := Cash.Proof.mulL _ _ _ _ _ _ q2577 q2578 (@Cash.Proof.aj ℝ q6 q2579 q1056)
                                         let q2582 := Cash.Proof.node (Cash.Proof.node q411 q380) (Cash.Proof.leaf ⟨0, 1, 0⟩ q2308)
                                         have q2583 := @Cash.Proof.cLeaf ℝ q6 q410 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q2584 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q410) q229 q411 q380 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2583 q226 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2585 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q2308)
                                         have q2586 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q33) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q58) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q31) q306
                                           (@Cash.Proof.aj ℝ q6 q411 q380) (Cash.Proof.left0 _ _ _ _ _ q2584 q2585)
                                         have q2587 := @Cash.L.weaken ℝ _ q31 1 3 rfl (Cash.L.refute _ _ q257)
                                         have q2588 := @Cash.Proof.cLeaf ℝ q6 q2308 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q2589 := @Cash.Proof.cLeaf ℝ q6 q410 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2590 := @Cash.Proof.both ℝ _ q411 q380 (Cash.Proof.leaf ⟨0, 1, 0⟩ q410) q229 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2589 q2027 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2591 := Cash.Proof.both _ _ _ _ _ _ _ q2590 q2588 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2593 := fun (q2581 : Cash.L.D q2582 3) => Cash.L.orClash _ _ _ _ q2586 q2587 (Cash.L.negD _ _ _ q2591 q2581)
                                         have q2594 := @Cash.L.unpackD ℝ q6 q2582 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2593)
                                         have q2595 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2308) rfl
                                         have q2596 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ q6 q410) rfl
                                         have q2597 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ q6 q225) rfl
                                         let q2598 := Cash.Proof.leaf ⟨0, 128, 0⟩ q410
                                         let q2599 := Cash.Proof.leaf ⟨0, 128, 0⟩ q225
                                         have q2600 := Cash.Proof.mulL _ _ _ _ _ _ q2596 q2597 (@Cash.Proof.aj ℝ q6 q2598 q2599)
                                         let q2601 := Cash.Proof.node q2598 q2599
                                         let q2602 := Cash.Proof.leaf ⟨128, 0, 0⟩ q2308
                                         have q2603 := Cash.Proof.mulL _ _ _ _ _ _ q2600 q2595 (@Cash.Proof.aj ℝ q6 q2601 q2602)
                                         have q2604 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2576 q2580) (Cash.Proof.heqMul _ _ _ q2594 q2603) (@Cash.Proof.right1 ℝ _ q2601 q2602 _ _ _
                                           (@Cash.Proof.left1 ℝ _ q2579 q1056 q2602 _ _ (@Cash.Proof.aj ℝ _ q1056 q2602) (@Cash.Proof.aj ℝ _ q2579 _)) (@Cash.Proof.aj ℝ _ q2601 _))
                                         let q2605 := Cash.Proof.node q2544 (Cash.Proof.leaf ⟨512, 0, 0⟩ q2550)
                                         let q2606 := Cash.Proof.node q1056 q2602
                                         let q2607 := Cash.Proof.node q2605 q2606
                                         have q2608 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2605 q2606) (@Cash.Proof.aj ℝ q6 q2579 q2607)
                                         let q2609 := Cash.Proof.node q2579 q2607
                                         have q2610 := Cash.Proof.left0 _ _ _ _ _ q2608 (@Cash.Proof.aj ℝ q6 q2609 q2545)
                                         let q2611 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q1967
                                         let q2612 := Cash.Proof.node q2609 q2545
                                         have q2613 := Cash.Proof.left1 _ _ _ _ _ q2610 (@Cash.Proof.aj ℝ q6 q2611 q2612)
                                         have q2614 := @Cash.Proof.aj ℝ q6 q2601 (Cash.Proof.node q2611 q2612)
                                         have q2615 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2564 q2604 (Cash.Proof.right1 _ _ _ _ _ q2613 q2614)
                                         have q2616 := @Cash.Proof.aLeaf ℝ q6 q2347 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2617 := @Cash.Proof.cLeaf ℝ q6 q2347 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2618 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q2278)
                                         have q2619 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q51) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q49) q283 q2616 (Cash.Proof.left0 _ _ _ _ _ q2617 q2618)
                                         have q2620 := @Cash.Proof.cLeaf ℝ q6 q2278 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2621 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q2347) (Cash.Proof.leaf ⟨1, 0, 0⟩ q2278) (Cash.Proof.leaf ⟨2, 0, 0⟩ q2347) (Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ q2278) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2617 q2620 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2622 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2347) rfl
                                         have q2623 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q2278) rfl
                                         let q2624 := Cash.Proof.leaf ⟨0, 1, 1⟩ q2278
                                         have q2625 := Cash.Proof.mulL _ _ _ _ _ _ q2622 q2623 (@Cash.Proof.aj ℝ q6 q2348 q2624)
                                         have q2626 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2625 (Cash.L.negD _ _ 4 q2621 (Cash.L.packD _ _ q2619))
                                         have q2627 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q2348 q2624) Cash.Proof.Kind.eq q2626
                                         have q2628 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16384, 0⟩) (⟨0, 16384, 0⟩) (@Cash.Proof.epsR ℝ q6 q2347) rfl
                                         have q2629 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16384, 0⟩) (⟨8192, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2278) rfl
                                         let q2630 := Cash.Proof.leaf ⟨0, 16384, 0⟩ q2347
                                         let q2631 := Cash.Proof.leaf ⟨8192, 0, 0⟩ q2278
                                         have q2632 := Cash.Proof.mulL _ _ _ _ _ _ q2628 q2629 (@Cash.Proof.aj ℝ q6 q2630 q2631)
                                         let q2634 := Cash.Proof.node (Cash.Proof.node q442 q1793) (Cash.Proof.leaf ⟨0, 1, 0⟩ q2321)
                                         have q2635 := @Cash.Proof.cLeaf ℝ q6 q1792 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q2636 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q435) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1792) q442 q1793 Cash.Proof.z Cash.Proof.z Cash.Proof.z q444 q2635 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2637 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q2321)
                                         have q2638 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q463) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q434)
                                           (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q461) q601 (@Cash.Proof.ajs ℝ q6 q1793 q442) (Cash.Proof.left0 _ _ _ _ _ q2636 q2637)
                                         have q2639 := @Cash.L.weaken ℝ _ q461 1 3 rfl (Cash.L.refute _ _ q603)
                                         have q2640 := @Cash.Proof.cLeaf ℝ q6 q2321 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q2641 := @Cash.Proof.cLeaf ℝ q6 q1792 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2642 := @Cash.Proof.both ℝ _ q442 q1793 (Cash.Proof.leaf ⟨0, 1, 0⟩ q435) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1792) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2132 q2641 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2643 := Cash.Proof.both _ _ _ _ _ _ _ q2642 q2640 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2645 := fun (q2633 : Cash.L.D q2634 3) => Cash.L.orClash _ _ _ _ q2638 q2639 (Cash.L.negD _ _ _ q2643 q2633)
                                         have q2646 := @Cash.L.unpackD ℝ q6 q2634 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2645)
                                         have q2647 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4095948799488, 0⟩) (⟨4095948799488, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2321) rfl
                                         have q2648 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4095948799488, 0⟩) (⟨0, 4095948799488, 0⟩) (@Cash.Proof.epsR ℝ q6 q435) rfl
                                         have q2649 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4095948799488, 0⟩) (⟨0, 4095948799488, 0⟩) (@Cash.Proof.epsR ℝ q6 q1792) rfl
                                         let q2650 := Cash.Proof.leaf ⟨0, 4095948799488, 0⟩ q435
                                         let q2651 := Cash.Proof.leaf ⟨0, 4095948799488, 0⟩ q1792
                                         have q2652 := Cash.Proof.mulL _ _ _ _ _ _ q2648 q2649 (@Cash.Proof.aj ℝ q6 q2650 q2651)
                                         let q2653 := Cash.Proof.leaf ⟨4095948799488, 0, 0⟩ q2321
                                         have q2654 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2650 q2651) q2653
                                         have q2655 := Cash.Proof.heqMul _ _ _ q2646 (Cash.Proof.mulL _ _ _ _ _ _ q2652 q2647 q2654)
                                         have q2656 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2627 q2632) q2655 (@Cash.Proof.right1 ℝ _ _ q2653 _ _ _ (@Cash.Proof.left1 ℝ _ q2630 q2631 q2653 _ _ (@Cash.Proof.aj ℝ _ q2631 q2653)
                                           (@Cash.Proof.aj ℝ _ q2630 _)) (@Cash.Proof.aj ℝ _ _ _))
                                         let q2657 := Cash.Proof.node q2631 q2653
                                         let q2658 := Cash.Proof.node q2607 q2657
                                         have q2659 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2607 q2657) (@Cash.Proof.aj ℝ q6 q2579 q2658)
                                         let q2660 := Cash.Proof.node q2579 q2658
                                         have q2661 := Cash.Proof.left0 _ _ _ _ _ q2659 (@Cash.Proof.aj ℝ q6 q2660 q2545)
                                         let q2662 := Cash.Proof.node q2611 q2630
                                         let q2663 := Cash.Proof.node q2660 q2545
                                         have q2664 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2611 q2630) q2661 (@Cash.Proof.aj ℝ q6 q2662 q2663)
                                         let q2665 := Cash.Proof.node q2598 q2650
                                         let q2666 := Cash.Proof.node q2599 q2651
                                         have q2667 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2598 q2650) (@Cash.Proof.aj ℝ q6 q2599 q2651) (@Cash.Proof.aj ℝ q6 q2665 q2666)
                                         have q2668 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2665 q2666) (Cash.Proof.node q2662 q2663)
                                         have q2669 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2615 q2656 (Cash.Proof.both _ _ _ _ _ _ _ q2667 q2664 q2668)
                                         let q2670 := Cash.Proof.node q2611 q2530
                                         have q2671 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2530 q2611) (@Cash.Proof.aj ℝ q6 q2670 q2630)
                                         let q2672 := Cash.Proof.node q2511 q2531
                                         let q2673 := Cash.Proof.node q2672 q2658
                                         have q2674 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2672 q2658) (@Cash.Proof.aj ℝ q6 q2579 q2673)
                                         let q2675 := Cash.Proof.node q2579 q2673
                                         have q2676 := Cash.Proof.right0 _ _ _ _ _ q2674 (@Cash.Proof.aj ℝ q6 q2675 q2545)
                                         let q2677 := Cash.Proof.node q2670 q2630
                                         let q2678 := Cash.Proof.node q2675 q2545
                                         have q2679 := Cash.Proof.both _ _ _ _ _ _ _ q2671 q2676 (@Cash.Proof.aj ℝ q6 q2677 q2678)
                                         let q2680 := Cash.Proof.node q2510 q2599
                                         let q2681 := Cash.Proof.node q2533 q2651
                                         have q2682 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2510 q2599) (@Cash.Proof.aj ℝ q6 q2533 q2651) (@Cash.Proof.aj ℝ q6 q2680 q2681)
                                         let q2683 := Cash.Proof.node q2680 q2681
                                         have q2684 := Cash.Proof.right1 _ _ _ _ _ q2682 (@Cash.Proof.aj ℝ q6 q2665 q2683)
                                         have q2685 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2665 q2683) (Cash.Proof.node q2677 q2678)
                                         have q2686 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2536 q2669 (Cash.Proof.both _ _ _ _ _ _ _ q2684 q2679 q2685)
                                         have q2687 := @Cash.Proof.aLeaf ℝ q6 q2106 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2688 := Cash.Proof.preB q12 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                                         have q2689 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q2688 rfl
                                         have q2690 := @Cash.Proof.cLeaf ℝ q6 q2106 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2691 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1656)
                                         have q2692 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q2102) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1651) q2689 q2687 (Cash.Proof.left0 _ _ _ _ _ q2690 q2691)
                                         have q2693 := @Cash.Proof.cLeaf ℝ q6 q1656 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2694 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q2106) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1656) (Cash.Proof.leaf ⟨2, 0, 0⟩ q2106) (Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ q1656) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2690 q2693 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2695 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2106) rfl
                                         have q2696 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1656) rfl
                                         let q2697 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1656
                                         have q2698 := Cash.Proof.mulL _ _ _ _ _ _ q2695 q2696 (@Cash.Proof.aj ℝ q6 q2107 q2697)
                                         have q2699 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2698 (Cash.L.negD _ _ 4 q2694 (Cash.L.packD _ _ q2692))
                                         have q2700 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q2107 q2697) Cash.Proof.Kind.eq q2699
                                         have q2701 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3200000, 0⟩) (⟨0, 3200000, 0⟩) (@Cash.Proof.epsR ℝ q6 q2106) rfl
                                         have q2702 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 3200000, 0⟩) (⟨1600000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1656) rfl
                                         let q2703 := Cash.Proof.leaf ⟨0, 3200000, 0⟩ q2106
                                         let q2704 := Cash.Proof.leaf ⟨1600000, 0, 0⟩ q1656
                                         have q2705 := Cash.Proof.mulL _ _ _ _ _ _ q2701 q2702 (@Cash.Proof.aj ℝ q6 q2703 q2704)
                                         have q2706 := @Cash.Proof.aLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2707 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2708 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1482)
                                         have q2709 := Cash.L.sqLinked _ _ _ _ _ _ q927 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1425) q1427 q2706 (Cash.Proof.left0 _ _ _ _ _ q2707 q2708)
                                         have q2710 := @Cash.Proof.cLeaf ℝ q6 q1482 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2711 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q13) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1482) (Cash.Proof.leaf ⟨2, 0, 0⟩ q13) (Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ q1482) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2707 q2710 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2712 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
                                         have q2713 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1482) rfl
                                         let q2714 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1482
                                         have q2715 := Cash.Proof.mulL _ _ _ _ _ _ q2712 q2713 (@Cash.Proof.aj ℝ q6 q342 q2714)
                                         have q2716 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2715 (Cash.L.negD _ _ 4 q2711 (Cash.L.packD _ _ q2709))
                                         have q2717 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q342 q2714) Cash.Proof.Kind.eq q2716
                                         have q2718 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 6553600000, 0⟩) (⟨0, 6553600000, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
                                         have q2719 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 6553600000, 0⟩) (⟨3276800000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1482) rfl
                                         let q2720 := Cash.Proof.leaf ⟨3276800000, 0, 0⟩ q1482
                                         have q2721 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 6553600000, 0⟩ q13) q2720
                                         have q2722 := Cash.Proof.heqMul _ _ _ q2717 (Cash.Proof.mulL _ _ _ _ _ _ q2718 q2719 q2721)
                                         have q2723 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2700 q2705) q2722 (@Cash.Proof.right1 ℝ _ _ q2720 _ _ _ (@Cash.Proof.left1 ℝ _ q2703 q2704 q2720 _ _ (@Cash.Proof.aj ℝ _ q2704 q2720)
                                           (@Cash.Proof.aj ℝ _ q2703 _)) (@Cash.Proof.aj ℝ _ _ _))
                                         have q2724 := @Cash.Proof.aLeaf ℝ q6 q13 (⟨0, 409600000, 0⟩) (⟨0, 6553600000, 0⟩) (⟨0, 6963200000, 0⟩) rfl
                                         let q2725 := Cash.Proof.leaf ⟨0, 6963200000, 0⟩ q13
                                         have q2726 := Cash.Proof.left0 _ _ _ _ _ q2724 (@Cash.Proof.aj ℝ q6 q2725 q2651)
                                         let q2727 := Cash.Proof.node q2725 q2651
                                         have q2728 := Cash.Proof.left1 _ _ _ _ _ q2726 (@Cash.Proof.aj ℝ q6 q2680 q2727)
                                         have q2729 := @Cash.Proof.aj ℝ q6 q2665 (Cash.Proof.node q2680 q2727)
                                         let q2730 := Cash.Proof.node q2670 q2703
                                         have q2731 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2670 q2703) (@Cash.Proof.aj ℝ q6 q2730 q2630)
                                         let q2732 := Cash.Proof.node q2704 q2720
                                         let q2733 := Cash.Proof.node q2673 q2732
                                         have q2734 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2673 q2732) (@Cash.Proof.aj ℝ q6 q2579 q2733)
                                         let q2735 := Cash.Proof.node q2579 q2733
                                         have q2736 := Cash.Proof.left0 _ _ _ _ _ q2734 (@Cash.Proof.aj ℝ q6 q2735 q2545)
                                         have q2737 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2730 q2630) (Cash.Proof.node q2735 q2545)
                                         have q2738 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q2728 q2729) (Cash.Proof.both _ _ _ _ _ _ _ q2731 q2736 q2737) (@Cash.Proof.aj ℝ _ _ _)
                                         have q2739 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2686 q2723 q2738
                                         let q2740 := Cash.Proof.node q2464 q2727
                                         have q2741 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2464 q2727) (@Cash.Proof.aj ℝ q6 q2425 q2740)
                                         let q2742 := Cash.Proof.node q2425 q2740
                                         have q2743 := Cash.Proof.right1 _ _ _ _ _ q2741 (@Cash.Proof.aj ℝ q6 q2680 q2742)
                                         have q2744 := @Cash.Proof.aj ℝ q6 q2665 (Cash.Proof.node q2680 q2742)
                                         have q2745 := @Cash.Proof.cLeaf ℝ q6 q2430 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                         have q2746 := @Cash.Proof.left0 ℝ _ q2445 q2481 q2579 Cash.Proof.z q2481 q2745 (@Cash.Proof.azl ℝ q6 q2481)
                                         let q2747 := Cash.Proof.node q2422 q2481
                                         have q2748 := @Cash.Proof.left1 ℝ _ q2422 q2486 q2579 q2481 q2747 q2746 (@Cash.Proof.aj ℝ q6 q2422 q2481)
                                         have q2749 := Cash.Proof.right0 _ _ _ _ _ q2748 (@Cash.Proof.aj ℝ q6 q2747 q2733)
                                         let q2750 := Cash.Proof.node q2747 q2733
                                         let q2751 := Cash.Proof.node q2423 q2545
                                         have q2752 := Cash.Proof.both _ _ _ _ _ _ _ q2749 (@Cash.Proof.aj ℝ q6 q2423 q2545) (@Cash.Proof.aj ℝ q6 q2750 q2751)
                                         let q2753 := Cash.Proof.node q2703 q2444
                                         have q2754 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2444 q2703) (@Cash.Proof.aj ℝ q6 q2670 q2753)
                                         let q2755 := Cash.Proof.node q2670 q2753
                                         have q2756 := Cash.Proof.right0 _ _ _ _ _ q2754 (@Cash.Proof.aj ℝ q6 q2755 q2630)
                                         have q2757 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2755 q2630) (Cash.Proof.node q2750 q2751)
                                         have q2758 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q2743 q2744) (Cash.Proof.both _ _ _ _ _ _ _ q2756 q2752 q2757) (@Cash.Proof.aj ℝ _ _ _)
                                         have q2759 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2493 q2739 q2758
                                         have q2760 := @Cash.Proof.aLeaf ℝ q6 q2496 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2761 := @Cash.Proof.cLeaf ℝ q6 q2496 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2762 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1371)
                                         have q2763 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1735) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1367) q1744 q2760 (Cash.Proof.left0 _ _ _ _ _ q2761 q2762)
                                         have q2764 := @Cash.Proof.cLeaf ℝ q6 q1371 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2765 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q2496) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1371) (Cash.Proof.leaf ⟨2, 0, 0⟩ q2496) (Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ q1371) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2761 q2764 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2766 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2496) rfl
                                         have q2767 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1371) rfl
                                         let q2768 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1371
                                         have q2769 := Cash.Proof.mulL _ _ _ _ _ _ q2766 q2767 (@Cash.Proof.aj ℝ q6 q2497 q2768)
                                         have q2770 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2769 (Cash.L.negD _ _ 4 q2765 (Cash.L.packD _ _ q2763))
                                         have q2771 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q2497 q2768) Cash.Proof.Kind.eq q2770
                                         have q2772 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 51200000, 0⟩) (⟨0, 51200000, 0⟩) (@Cash.Proof.epsR ℝ q6 q2496) rfl
                                         have q2773 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 51200000, 0⟩) (⟨25600000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1371) rfl
                                         let q2774 := Cash.Proof.leaf ⟨0, 51200000, 0⟩ q2496
                                         let q2775 := Cash.Proof.leaf ⟨25600000, 0, 0⟩ q1371
                                         have q2776 := Cash.Proof.mulL _ _ _ _ _ _ q2772 q2773 (@Cash.Proof.aj ℝ q6 q2774 q2775)
                                         have q2777 := @Cash.Proof.aLeaf ℝ q6 q375 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2778 := @Cash.Proof.cLeaf ℝ q6 q375 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2779 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q2166)
                                         have q2780 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q25) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q23) q317 q2777 (Cash.Proof.left0 _ _ _ _ _ q2778 q2779)
                                         have q2781 := @Cash.Proof.cLeaf ℝ q6 q2166 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2782 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q375) (Cash.Proof.leaf ⟨1, 0, 0⟩ q2166) (Cash.Proof.leaf ⟨2, 0, 0⟩ q375) (Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ q2166) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2778 q2781 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2783 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q375) rfl
                                         have q2784 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q2166) rfl
                                         let q2785 := Cash.Proof.leaf ⟨0, 1, 1⟩ q2166
                                         have q2786 := Cash.Proof.mulL _ _ _ _ _ _ q2783 q2784 (@Cash.Proof.aj ℝ q6 q376 q2785)
                                         have q2787 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2786 (Cash.L.negD _ _ 4 q2782 (Cash.L.packD _ _ q2780))
                                         have q2788 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q376 q2785) Cash.Proof.Kind.eq q2787
                                         have q2789 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q6 q375) rfl
                                         have q2790 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2166) rfl
                                         let q2791 := Cash.Proof.leaf ⟨0, 32, 0⟩ q375
                                         let q2792 := Cash.Proof.leaf ⟨16, 0, 0⟩ q2166
                                         have q2793 := Cash.Proof.mulL _ _ _ _ _ _ q2789 q2790 (@Cash.Proof.aj ℝ q6 q2791 q2792)
                                         have q2794 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2771 q2776) (Cash.Proof.heqMul _ _ _ q2788 q2793) (@Cash.Proof.right1 ℝ _ q2791 q2792 _ _ _
                                           (@Cash.Proof.left1 ℝ _ q2774 q2775 q2792 _ _ (@Cash.Proof.aj ℝ _ q2775 q2792) (@Cash.Proof.aj ℝ _ q2774 _)) (@Cash.Proof.aj ℝ _ q2791 _))
                                         have q2797 := fun (q2795 : Cash.L.D q185 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q73) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q77) q175 q180 _ _ 5 2
                                           (@Cash.L.topD ℝ q6 q73) (Cash.L.refute _ _ q151) q174 (@Cash.L.negD ℝ _ q185 _ 1 q183 q2795) rfl
                                         have q2798 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q176) q179) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q183 (Cash.L.refute _ _ q2797))
                                         have q2799 := @Cash.Proof.hpos ℝ q6 (⟨799989999900000000, 0, 0⟩) rfl
                                         have q2800 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨799989999900000000, 0, 0⟩) (⟨0, 799989999900000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q176) rfl
                                         have q2801 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨799989999900000000, 0, 0⟩) (⟨799989999900000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q178) rfl
                                         have q2802 := Cash.Proof.mulL _ _ _ _ _ _ q2800 q2801 (@Cash.Proof.aj ℝ _ _ _)
                                         have q2803 := @Cash.Proof.aLeaf ℝ q6 q2006 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2804 := @Cash.Proof.cLeaf ℝ q6 q2006 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2805 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q2218)
                                         have q2806 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q453) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q451) q621 q2803 (Cash.Proof.left0 _ _ _ _ _ q2804 q2805)
                                         have q2807 := @Cash.Proof.cLeaf ℝ q6 q2218 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2808 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q2006) (Cash.Proof.leaf ⟨1, 0, 0⟩ q2218) (Cash.Proof.leaf ⟨2, 0, 0⟩ q2006) (Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ q2218) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2804 q2807 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2809 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2006) rfl
                                         have q2810 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q2218) rfl
                                         let q2811 := Cash.Proof.leaf ⟨0, 1, 1⟩ q2218
                                         have q2812 := Cash.Proof.mulL _ _ _ _ _ _ q2809 q2810 (@Cash.Proof.aj ℝ q6 q2007 q2811)
                                         have q2813 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2812 (Cash.L.negD _ _ 4 q2808 (Cash.L.packD _ _ q2806))
                                         have q2814 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q2007 q2811) Cash.Proof.Kind.eq q2813
                                         have q2815 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 511993599936, 0⟩) (⟨0, 511993599936, 0⟩) (@Cash.Proof.epsR ℝ q6 q2006) rfl
                                         have q2816 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 511993599936, 0⟩) (⟨255996799968, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2218) rfl
                                         let q2817 := Cash.Proof.leaf ⟨0, 511993599936, 0⟩ q2006
                                         let q2818 := Cash.Proof.leaf ⟨255996799968, 0, 0⟩ q2218
                                         have q2819 := Cash.Proof.mulL _ _ _ _ _ _ q2815 q2816 (@Cash.Proof.aj ℝ q6 q2817 q2818)
                                         have q2821 := Cash.Proof.left1 _ _ _ _ _ q1710 (@Cash.Proof.azr ℝ q6 q1660)
                                         have q2827 := fun (q2825 : Cash.L.D q1230 6) => Cash.L.Product.conflict _ _ _ q1232 _ _ _ (Cash.L.refute _ _ q1750) (Cash.L.refute _ _ q1750) q2825 rfl
                                         have q2829 := fun (q2824 : Cash.L.D q2102 6) => Cash.L.Product.conflict _ _ _ q2104 _ _ _ (Cash.L.refute _ _ q2827) (Cash.L.refute _ _ q2827) q2824 rfl
                                         have q2831 := fun (q2823 : Cash.L.D q1651 6) => Cash.L.Product.conflict _ _ _ q2689 _ _ _ (Cash.L.refute _ _ q2829) (Cash.L.refute _ _ q2829) q2823 rfl
                                         have q2833 := fun (q2822 : Cash.L.D q1653 6) => Cash.L.Product.conflict _ _ _ q1655 _ _ _ (Cash.L.refute _ _ q2831) (Cash.L.refute _ _ q2831) q2822 rfl
                                         have q2834 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q12)
                                         have q2835 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q2834 q1427) q1431
                                         have q2836 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q2835 q1435) (@Cash.Proof.normAtom ℝ q6 q12) q1439
                                         have q2837 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q2836 q1443) (@Cash.Proof.normAtom ℝ q6 q12) q1447
                                         have q2838 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q2837 q729) (@Cash.Proof.normAtom ℝ q6 q12) q1407
                                         have q2839 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q2838 q1152) q1740
                                         have q2840 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q2839 q1744) q1370
                                         have q2841 := Cash.Proof.powSucc _ _ _ _ _ q2840 (@Cash.Proof.normAtom ℝ q6 q12) q1725
                                         have q2842 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q2841 q1232) q2104
                                         have q2843 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q2842 q2689) q1655
                                         have q2844 := @Cash.Proof.cLeaf ℝ q6 q1652 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2845 := @Cash.Proof.normNeg ℝ _ (q12 ^ 10000 :) q1653 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1652) q2843 q2844
                                         have q2846 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q1702) q2845 (@Cash.Proof.ajs ℝ _ _ _)
                                         have q2847 := And.left (And.right (And.right (And.right q331)))
                                         have q2848 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q2846 q2847
                                         have q2849 := @Cash.Proof.cLeaf ℝ q6 q1652 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         let q2850 := Cash.Proof.pre q1702 1 Cash.Proof.eps
                                         have q2851 := @Cash.Proof.cLeaf ℝ q6 q2850 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2852 := Cash.Proof.both _ _ _ _ _ _ _ q2849 q2851 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2853 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q1702) (@Cash.Proof.normAtom ℝ q6 (Real.log q1702))
                                         have q2854 := @Cash.Proof.cLeaf ℝ q6 q2850 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q2855 := @Cash.Proof.left1 ℝ _ q1653 (Cash.Proof.leaf ⟨0, 1, 0⟩ q2850) (Cash.Proof.leaf ⟨1, 0, 0⟩ q2850) Cash.Proof.z q1653 q2854 (@Cash.Proof.azr ℝ q6 q1653)
                                         have q2856 := @Cash.L.topD ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q2850)
                                         have q2858 := fun (q2820 : Cash.L.D (Cash.Proof.node q1660 q1706) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1653) q2853 q2855 q2821 _ _ 6 _
                                           (Cash.L.refute _ _ q2833) q2856 (Cash.L.negD _ _ 5 q2852 (Cash.L.packD _ _ q2848)) q2820 (@Eq.refl Bool true)
                                         have q2859 := @Cash.Proof.cLeaf ℝ q6 q1659 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2860 := Cash.Proof.both _ _ _ _ _ _ _ q2859 q1710 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2861 := Cash.L.negD _ _ _ q2860 (Cash.L.refute _ _ q2858)
                                         have q2862 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q1659) q1712) Cash.Proof.Kind.ge q2861
                                         have q2863 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨800000, 0, 0⟩) (⟨0, 800000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1659) rfl
                                         have q2864 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨800000, 0, 0⟩) (⟨800000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1703) rfl
                                         have q2865 := Cash.Proof.mulL _ _ _ _ _ _ q2863 q2864 (@Cash.Proof.aj ℝ _ _ _)
                                         have q2866 := Cash.Proof.hmul _ _ _ _ _ q2862 (@Cash.Proof.hpos ℝ q6 (⟨800000, 0, 0⟩) rfl) q2865
                                         have q2867 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q2814 q2819) q2866 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q2817 q2818 _ _ _
                                           (@Cash.Proof.aj ℝ _ q2818 _) (@Cash.Proof.aj ℝ _ q2817 _)) (@Cash.Proof.aj ℝ _ _ _))
                                         have q2868 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q2798 q2799 q2802) q2867 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                           (@Cash.Proof.right1 ℝ _ q2817 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q2817 _)) (@Cash.Proof.aj ℝ _ _ _))
                                         let q2869 := Cash.Proof.leaf ⟨0, 799989999900000000, 0⟩ q176
                                         let q2870 := Cash.Proof.leaf ⟨0, 800000, 0⟩ q1659
                                         let q2871 := Cash.Proof.node q2869 q2870
                                         let q2872 := Cash.Proof.node q2775 q2792
                                         let q2873 := Cash.Proof.leaf ⟨800000, 0, 0⟩ q1703
                                         let q2874 := Cash.Proof.node q2818 q2873
                                         let q2875 := Cash.Proof.node (Cash.Proof.leaf ⟨799989999900000000, 0, 0⟩ q178) q2874
                                         let q2876 := Cash.Proof.node q2872 q2875
                                         have q2877 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2872 q2875) (@Cash.Proof.aj ℝ q6 q2774 q2876)
                                         let q2878 := Cash.Proof.node q2774 q2876
                                         have q2879 := Cash.Proof.right1 _ _ _ _ _ q2877 (@Cash.Proof.aj ℝ q6 q2817 q2878)
                                         have q2880 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2791 q2871) (Cash.Proof.node q2817 q2878)
                                         have q2881 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2791 q2871) q2879 q2880
                                         have q2882 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q2794 q2868 q2881
                                         let q2884 := Cash.Proof.node q380 (Cash.Proof.node q2551 (Cash.Proof.leaf ⟨0, 1, 0⟩ q867))
                                         have q2885 := @Cash.Proof.cLeaf ℝ q6 q2550 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q2886 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q867)
                                         have q2887 := Cash.Proof.both _ _ _ _ _ _ _ q226 (Cash.Proof.left0 _ _ _ _ _ q2885 q2886) q2886
                                         have q2888 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q39) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q58) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q37) q298
                                           (@Cash.Proof.ajs ℝ q6 q2551 q380) q2887
                                         have q2889 := @Cash.L.weaken ℝ _ q37 1 3 rfl (Cash.L.refute _ _ q251)
                                         have q2890 := @Cash.Proof.cLeaf ℝ q6 q867 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q2891 := @Cash.Proof.both ℝ _ q2551 (Cash.Proof.leaf ⟨0, 1, 0⟩ q867) (Cash.Proof.leaf ⟨0, 1, 0⟩ q2550) (Cash.Proof.leaf ⟨1, 0, 0⟩ q867) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2554 q2890
                                           (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2892 := Cash.Proof.both _ _ _ _ _ _ _ q2027 q2891 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2894 := fun (q2883 : Cash.L.D q2884 3) => Cash.L.orClash _ _ _ _ q2888 q2889 (Cash.L.negD _ _ _ q2892 q2883)
                                         have q2895 := @Cash.L.unpackD ℝ q6 q2884 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2894)
                                         have q2896 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q6 q225) rfl
                                         have q2897 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q6 q2550) rfl
                                         have q2898 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q867) rfl
                                         let q2899 := Cash.Proof.leaf ⟨0, 512, 0⟩ q2550
                                         let q2900 := Cash.Proof.leaf ⟨512, 0, 0⟩ q867
                                         have q2901 := Cash.Proof.mulL _ _ _ _ _ _ q2897 q2898 (@Cash.Proof.aj ℝ q6 q2899 q2900)
                                         let q2902 := Cash.Proof.leaf ⟨0, 512, 0⟩ q225
                                         have q2903 := @Cash.Proof.aj ℝ q6 q2902 (Cash.Proof.node q2899 q2900)
                                         have q2904 := Cash.Proof.heqMul _ _ _ q2895 (Cash.Proof.mulL _ _ _ _ _ _ q2896 q2901 q2903)
                                         let q2906 := Cash.Proof.node q442 (Cash.Proof.node q2325 (Cash.Proof.leaf ⟨0, 1, 0⟩ q2537))
                                         have q2907 := @Cash.Proof.cLeaf ℝ q6 q2324 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q2908 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q2537)
                                         have q2909 := Cash.Proof.both _ _ _ _ _ _ _ q444 (Cash.Proof.left0 _ _ _ _ _ q2907 q2908) q2908
                                         have q2910 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q459) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q434)
                                           (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q457) q609 (@Cash.Proof.ajs ℝ q6 q2325 q442) q2909
                                         have q2911 := @Cash.L.weaken ℝ _ q457 1 3 rfl (Cash.L.refute _ _ q611)
                                         have q2912 := @Cash.Proof.cLeaf ℝ q6 q2324 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2913 := @Cash.Proof.cLeaf ℝ q6 q2537 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q2914 := @Cash.Proof.both ℝ _ q2325 (Cash.Proof.leaf ⟨0, 1, 0⟩ q2537) (Cash.Proof.leaf ⟨0, 1, 0⟩ q2324) (Cash.Proof.leaf ⟨1, 0, 0⟩ q2537) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2912 q2913
                                           (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2915 := Cash.Proof.both _ _ _ _ _ _ _ q2132 q2914 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2917 := fun (q2905 : Cash.L.D q2906 3) => Cash.L.orClash _ _ _ _ q2910 q2911 (Cash.L.negD _ _ _ q2915 q2905)
                                         have q2918 := @Cash.L.unpackD ℝ q6 q2906 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2917)
                                         have q2919 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2047974399744, 0⟩) (⟨0, 2047974399744, 0⟩) (@Cash.Proof.epsR ℝ q6 q435) rfl
                                         have q2920 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2047974399744, 0⟩) (⟨0, 2047974399744, 0⟩) (@Cash.Proof.epsR ℝ q6 q2324) rfl
                                         have q2921 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2047974399744, 0⟩) (⟨2047974399744, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2537) rfl
                                         let q2922 := Cash.Proof.leaf ⟨0, 2047974399744, 0⟩ q2324
                                         let q2923 := Cash.Proof.leaf ⟨2047974399744, 0, 0⟩ q2537
                                         have q2924 := Cash.Proof.mulL _ _ _ _ _ _ q2920 q2921 (@Cash.Proof.aj ℝ q6 q2922 q2923)
                                         let q2925 := Cash.Proof.leaf ⟨0, 2047974399744, 0⟩ q435
                                         have q2926 := @Cash.Proof.aj ℝ q6 q2925 (Cash.Proof.node q2922 q2923)
                                         have q2927 := Cash.Proof.heqMul _ _ _ q2918 (Cash.Proof.mulL _ _ _ _ _ _ q2919 q2924 q2926)
                                         have q2928 := @Cash.Proof.aLeaf ℝ q6 q2311 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2929 := @Cash.Proof.cLeaf ℝ q6 q2311 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2930 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q2311) q379 (Cash.Proof.leaf ⟨2, 0, 0⟩ q2311) Cash.Proof.z q379 q2929 (@Cash.Proof.azl ℝ q6 q379)
                                         have q2931 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q29) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q27) q311 q2928 q2930
                                         have q2932 := @Cash.Proof.cLeaf ℝ q6 q377 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2933 := Cash.Proof.both _ _ _ _ _ _ _ q2929 q2932 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2934 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2311) rfl
                                         have q2935 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q377) rfl
                                         let q2936 := Cash.Proof.leaf ⟨0, 1, 1⟩ q377
                                         have q2937 := Cash.Proof.mulL _ _ _ _ _ _ q2934 q2935 (@Cash.Proof.aj ℝ q6 q2312 q2936)
                                         have q2938 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2937 (Cash.L.negD _ _ 4 q2933 (Cash.L.packD _ _ q2931))
                                         have q2939 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q2312 q2936) Cash.Proof.Kind.eq q2938
                                         have q2940 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q6 q2311) rfl
                                         have q2941 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q377) rfl
                                         let q2942 := Cash.Proof.leaf ⟨0, 64, 0⟩ q2311
                                         let q2943 := Cash.Proof.leaf ⟨32, 0, 0⟩ q377
                                         have q2944 := Cash.Proof.mulL _ _ _ _ _ _ q2940 q2941 (@Cash.Proof.aj ℝ q6 q2942 q2943)
                                         have q2945 := Cash.Proof.hadd _ _ _ _ _ q2927 (Cash.Proof.heqMul _ _ _ q2939 q2944) (@Cash.Proof.left1 ℝ _ q2925 _ _ _ _ (@Cash.Proof.both ℝ _ q2922 q2923 q2942 q2943 _ _ _
                                           (@Cash.Proof.ajs ℝ _ q2922 q2942) (@Cash.Proof.aj ℝ _ q2923 q2943) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q2925 _))
                                         let q2946 := Cash.Proof.node q2923 q2943
                                         let q2947 := Cash.Proof.node q2900 q2946
                                         have q2948 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2900 q2946) (@Cash.Proof.aj ℝ q6 q2899 q2947)
                                         let q2949 := Cash.Proof.node q2942 q2922
                                         let q2950 := Cash.Proof.node q2899 q2947
                                         have q2951 := Cash.Proof.right1 _ _ _ _ _ q2948 (@Cash.Proof.aj ℝ q6 q2949 q2950)
                                         have q2952 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2925 q2902) (Cash.Proof.node q2949 q2950)
                                         have q2953 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2902 q2925) q2951 q2952
                                         have q2954 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q2904 q2945 q2953
                                         have q2955 := @Cash.Proof.aLeaf ℝ q6 q775 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2956 := @Cash.Proof.cLeaf ℝ q6 q775 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2957 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q974)
                                         have q2958 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q769) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q934) q950 q2955 (Cash.Proof.left0 _ _ _ _ _ q2956 q2957)
                                         have q2959 := @Cash.Proof.cLeaf ℝ q6 q974 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2960 := Cash.Proof.both _ _ _ _ _ _ _ q2956 q2959 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2961 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q775) rfl
                                         have q2962 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q974) rfl
                                         let q2963 := Cash.Proof.leaf ⟨0, 1, 1⟩ q974
                                         have q2964 := Cash.Proof.mulL _ _ _ _ _ _ q2961 q2962 (@Cash.Proof.aj ℝ q6 q776 q2963)
                                         have q2965 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2964 (Cash.L.negD _ _ 4 q2960 (Cash.L.packD _ _ q2958))
                                         have q2966 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q776 q2963) Cash.Proof.Kind.eq q2965
                                         have q2967 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 15999799998, 0⟩) (⟨0, 15999799998, 0⟩) (@Cash.Proof.epsR ℝ q6 q775) rfl
                                         have q2968 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 15999799998, 0⟩) (⟨7999899999, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q974) rfl
                                         let q2969 := Cash.Proof.leaf ⟨0, 15999799998, 0⟩ q775
                                         let q2970 := Cash.Proof.leaf ⟨7999899999, 0, 0⟩ q974
                                         have q2971 := Cash.Proof.mulL _ _ _ _ _ _ q2967 q2968 (@Cash.Proof.aj ℝ q6 q2969 q2970)
                                         have q2972 := @Cash.Proof.aLeaf ℝ q6 q364 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2973 := @Cash.Proof.cLeaf ℝ q6 q364 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q2974 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1039)
                                         have q2975 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q358) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q489) q523 q2972 (Cash.Proof.left0 _ _ _ _ _ q2973 q2974)
                                         have q2976 := @Cash.Proof.cLeaf ℝ q6 q1039 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2977 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q364) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1039) (Cash.Proof.leaf ⟨2, 0, 0⟩ q364) (Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ q1039) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2973 q2976 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2978 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q364) rfl
                                         have q2979 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1039) rfl
                                         let q2980 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1039
                                         have q2981 := Cash.Proof.mulL _ _ _ _ _ _ q2978 q2979 (@Cash.Proof.aj ℝ q6 q365 q2980)
                                         have q2982 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2981 (Cash.L.negD _ _ 4 q2977 (Cash.L.packD _ _ q2975))
                                         have q2983 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q365 q2980) Cash.Proof.Kind.eq q2982
                                         have q2984 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10239871998720000, 0⟩) (⟨0, 10239871998720000, 0⟩) (@Cash.Proof.epsR ℝ q6 q364) rfl
                                         have q2985 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 10239871998720000, 0⟩) (⟨5119935999360000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1039) rfl
                                         let q2986 := Cash.Proof.leaf ⟨0, 10239871998720000, 0⟩ q364
                                         let q2987 := Cash.Proof.leaf ⟨5119935999360000, 0, 0⟩ q1039
                                         have q2988 := Cash.Proof.mulL _ _ _ _ _ _ q2984 q2985 (@Cash.Proof.aj ℝ q6 q2986 q2987)
                                         let q2990 := Cash.Proof.node q2251 (Cash.Proof.node q179 (Cash.Proof.leaf ⟨0, 1, 0⟩ q878))
                                         have q2991 := @Cash.Proof.cLeaf ℝ q6 q2250 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q2992 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q878)
                                         have q2993 := Cash.Proof.both _ _ _ _ _ _ _ q2991 (Cash.Proof.left0 _ _ _ _ _ q182 q2992) q2992
                                         have q2994 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q497) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q73)
                                           (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q495) q509 (@Cash.Proof.aj ℝ q6 q2251 q179) q2993
                                         have q2995 := @Cash.L.weaken ℝ _ q495 1 3 rfl (Cash.L.refute _ _ q511)
                                         have q2996 := @Cash.Proof.cLeaf ℝ q6 q2250 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q2997 := @Cash.Proof.cLeaf ℝ q6 q878 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q2998 := @Cash.Proof.both ℝ _ q179 (Cash.Proof.leaf ⟨0, 1, 0⟩ q878) (Cash.Proof.leaf ⟨0, 1, 0⟩ q178) (Cash.Proof.leaf ⟨1, 0, 0⟩ q878) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1316 q2997
                                           (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q2999 := Cash.Proof.both _ _ _ _ _ _ _ q2996 q2998 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3001 := fun (q2989 : Cash.L.D q2990 3) => Cash.L.orClash _ _ _ _ q2994 q2995 (Cash.L.negD _ _ _ q2999 q2989)
                                         have q3002 := @Cash.L.unpackD ℝ q6 q2990 Cash.Proof.Kind.eq (Cash.L.refute _ _ q3001)
                                         have q3003 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40959487994880000, 0⟩) (⟨0, 40959487994880000, 0⟩) (@Cash.Proof.epsR ℝ q6 q2250) rfl
                                         have q3004 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40959487994880000, 0⟩) (⟨0, 40959487994880000, 0⟩) (@Cash.Proof.epsR ℝ q6 q178) rfl
                                         have q3005 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 40959487994880000, 0⟩) (⟨40959487994880000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q878) rfl
                                         let q3006 := Cash.Proof.leaf ⟨0, 40959487994880000, 0⟩ q178
                                         let q3007 := Cash.Proof.leaf ⟨40959487994880000, 0, 0⟩ q878
                                         have q3008 := Cash.Proof.mulL _ _ _ _ _ _ q3004 q3005 (@Cash.Proof.aj ℝ q6 q3006 q3007)
                                         let q3009 := Cash.Proof.leaf ⟨0, 40959487994880000, 0⟩ q2250
                                         have q3010 := @Cash.Proof.aj ℝ q6 q3009 (Cash.Proof.node q3006 q3007)
                                         have q3011 := Cash.Proof.heqMul _ _ _ q3002 (Cash.Proof.mulL _ _ _ _ _ _ q3003 q3008 q3010)
                                         let q3012 := Cash.Proof.node q2987 q3007
                                         have q3013 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2987 q3007) (@Cash.Proof.aj ℝ q6 q3006 q3012)
                                         let q3014 := Cash.Proof.node q3006 q3012
                                         have q3015 := Cash.Proof.right1 _ _ _ _ _ q3013 (@Cash.Proof.aj ℝ q6 q3009 q3014)
                                         have q3016 := @Cash.Proof.aj ℝ q6 q2986 (Cash.Proof.node q3009 q3014)
                                         have q3017 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2983 q2988) q3011 (Cash.Proof.left1 _ _ _ _ _ q3015 q3016)
                                         let q3018 := Cash.Proof.node q2970 q3012
                                         have q3019 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2970 q3012) (@Cash.Proof.aj ℝ q6 q3006 q3018)
                                         let q3020 := Cash.Proof.node q3006 q3018
                                         have q3021 := Cash.Proof.right1 _ _ _ _ _ q3019 (@Cash.Proof.aj ℝ q6 q3009 q3020)
                                         have q3022 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2986 q2969) (Cash.Proof.node q3009 q3020)
                                         have q3023 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2969 q2986) q3021 q3022
                                         have q3024 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q2966 q2971) q3017 q3023
                                         let q3025 := Cash.Proof.node q2947 q3018
                                         have q3026 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2947 q3018) (@Cash.Proof.aj ℝ q6 q3006 q3025)
                                         let q3027 := Cash.Proof.node q3006 q3025
                                         have q3028 := Cash.Proof.left1 _ _ _ _ _ q3026 (@Cash.Proof.aj ℝ q6 q2899 q3027)
                                         let q3029 := Cash.Proof.node q3009 q2949
                                         let q3030 := Cash.Proof.node q2899 q3027
                                         have q3031 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2949 q3009) q3028 (@Cash.Proof.aj ℝ q6 q3029 q3030)
                                         let q3032 := Cash.Proof.node q2986 q2925
                                         have q3033 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2925 q2986) (@Cash.Proof.aj ℝ q6 q3032 q2969)
                                         let q3034 := Cash.Proof.node q3032 q2969
                                         have q3035 := Cash.Proof.left0 _ _ _ _ _ q3033 (@Cash.Proof.aj ℝ q6 q3034 q2902)
                                         have q3036 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q3034 q2902) (Cash.Proof.node q3029 q3030)
                                         have q3037 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2954 q3024 (Cash.Proof.both _ _ _ _ _ _ _ q3035 q3031 q3036)
                                         let q3038 := Cash.Proof.node q2986 q2791
                                         have q3039 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2791 q2986) (@Cash.Proof.aj ℝ q6 q3038 q2925)
                                         let q3040 := Cash.Proof.node q3038 q2925
                                         have q3041 := Cash.Proof.right0 _ _ _ _ _ q3039 (@Cash.Proof.aj ℝ q6 q3040 q2969)
                                         let q3042 := Cash.Proof.node q2869 q2902
                                         have q3043 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2869 q2902) (@Cash.Proof.aj ℝ q6 q3042 q2870)
                                         have q3044 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q3040 q2969) (Cash.Proof.node q3042 q2870)
                                         have q3045 := @Cash.Proof.aLeaf ℝ q6 q178 (⟨799989999900000000, 0, 0⟩) (⟨0, 40959487994880000, 0⟩) (⟨759030511905120000, 0, 0⟩) rfl
                                         let q3046 := Cash.Proof.leaf ⟨759030511905120000, 0, 0⟩ q178
                                         have q3047 := Cash.Proof.left0 _ _ _ _ _ q3045 (@Cash.Proof.aj ℝ q6 q3046 q2874)
                                         let q3048 := Cash.Proof.node q3046 q2874
                                         have q3049 := Cash.Proof.left1 _ _ _ _ _ q3047 (@Cash.Proof.aj ℝ q6 q2872 q3048)
                                         let q3050 := Cash.Proof.node q2872 q3048
                                         have q3051 := Cash.Proof.right0 _ _ _ _ _ q3049 (@Cash.Proof.aj ℝ q6 q3050 q3025)
                                         let q3052 := Cash.Proof.node q2774 q2899
                                         let q3053 := Cash.Proof.node q3050 q3025
                                         have q3054 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2774 q2899) q3051 (@Cash.Proof.aj ℝ q6 q3052 q3053)
                                         have q3055 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2817 q3029) (Cash.Proof.node q3052 q3053)
                                         have q3056 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2817 q3029) q3054 q3055
                                         have q3057 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q3041 q3043 q3044) q3056 (@Cash.Proof.aj ℝ _ _ _)
                                         have q3058 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q2882 q3037 q3057
                                         have q3059 := @Cash.Proof.aLeaf ℝ q6 q225 (⟨0, 128, 0⟩) (⟨0, 512, 0⟩) (⟨0, 640, 0⟩) rfl
                                         let q3060 := Cash.Proof.leaf ⟨0, 640, 0⟩ q225
                                         have q3061 := Cash.Proof.right1 _ _ _ _ _ q3059 (@Cash.Proof.aj ℝ q6 q2869 q3060)
                                         let q3062 := Cash.Proof.node q2869 q3060
                                         have q3063 := Cash.Proof.left1 _ _ _ _ _ q3061 (@Cash.Proof.aj ℝ q6 q2510 q3062)
                                         let q3064 := Cash.Proof.node q2870 q2464
                                         have q3065 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2464 q2870) (@Cash.Proof.aj ℝ q6 q3064 q2727)
                                         let q3066 := Cash.Proof.node q3064 q2727
                                         have q3067 := Cash.Proof.left1 _ _ _ _ _ q3065 (@Cash.Proof.aj ℝ q6 q2425 q3066)
                                         let q3068 := Cash.Proof.node q2510 q3062
                                         let q3069 := Cash.Proof.node q2425 q3066
                                         have q3070 := Cash.Proof.both _ _ _ _ _ _ _ q3063 q3067 (@Cash.Proof.aj ℝ q6 q3068 q3069)
                                         have q3071 := @Cash.Proof.aLeaf ℝ q6 q435 (⟨0, 4095948799488, 0⟩) (⟨0, 2047974399744, 0⟩) (⟨0, 6143923199232, 0⟩) rfl
                                         let q3072 := Cash.Proof.node q3038 q2598
                                         let q3073 := Cash.Proof.leaf ⟨0, 6143923199232, 0⟩ q435
                                         have q3074 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2598 q3038) q3071 (@Cash.Proof.aj ℝ q6 q3072 q3073)
                                         let q3075 := Cash.Proof.node q3072 q3073
                                         have q3076 := Cash.Proof.right0 _ _ _ _ _ q3074 (@Cash.Proof.aj ℝ q6 q3075 q2969)
                                         have q3077 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q3075 q2969) (Cash.Proof.node q3068 q3069)
                                         have q3078 := @Cash.Proof.cLeaf ℝ q6 q2496 (⟨51200000, 0, 0⟩) (⟨0, 51200000, 0⟩) rfl
                                         have q3079 := @Cash.Proof.left0 ℝ _ q2511 q2531 q2774 Cash.Proof.z q2531 q3078 (@Cash.Proof.azl ℝ q6 q2531)
                                         have q3080 := @Cash.Proof.cLeaf ℝ q6 q2550 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
                                         have q3081 := @Cash.Proof.left1 ℝ _ q2544 (Cash.Proof.leaf ⟨512, 0, 0⟩ q2550) q2899 Cash.Proof.z q2544 q3080 (@Cash.Proof.azr ℝ q6 q2544)
                                         have q3082 := Cash.Proof.left0 _ _ _ _ _ q3081 (@Cash.Proof.aj ℝ q6 q2544 q2606)
                                         let q3083 := Cash.Proof.node q2544 q2606
                                         have q3084 := Cash.Proof.left0 _ _ _ _ _ q3082 (@Cash.Proof.aj ℝ q6 q3083 q2657)
                                         let q3085 := Cash.Proof.node q3083 q2657
                                         have q3086 := Cash.Proof.both _ _ _ _ _ _ _ q3079 q3084 (@Cash.Proof.aj ℝ q6 q2531 q3085)
                                         let q3087 := Cash.Proof.node q2531 q3085
                                         have q3088 := Cash.Proof.left0 _ _ _ _ _ q3086 (@Cash.Proof.aj ℝ q6 q3087 q2732)
                                         let q3089 := Cash.Proof.node q3087 q2732
                                         have q3090 := Cash.Proof.left1 _ _ _ _ _ q3088 (@Cash.Proof.aj ℝ q6 q2747 q3089)
                                         have q3091 := @Cash.Proof.cLeaf ℝ q6 q2537 (⟨0, 2047974399744, 0⟩) (⟨2047974399744, 0, 0⟩) rfl
                                         have q3092 := @Cash.Proof.right0 ℝ _ q2923 q2943 q2545 Cash.Proof.z q2943 q3091 (@Cash.Proof.azl ℝ q6 q2943)
                                         let q3093 := Cash.Proof.node q2900 q2943
                                         have q3094 := @Cash.Proof.right1 ℝ _ q2900 q2946 q2545 q2943 q3093 q3092 (@Cash.Proof.aj ℝ q6 q2900 q2943)
                                         have q3095 := Cash.Proof.right0 _ _ _ _ _ q3094 (@Cash.Proof.aj ℝ q6 q3093 q3018)
                                         have q3096 := @Cash.Proof.aLeaf ℝ q6 q178 (⟨0, 81918975989760000, 0⟩) (⟨759030511905120000, 0, 0⟩) (⟨677111535915360000, 0, 0⟩) rfl
                                         let q3097 := Cash.Proof.leaf ⟨677111535915360000, 0, 0⟩ q178
                                         have q3098 := Cash.Proof.right0 _ _ _ _ _ q3096 (@Cash.Proof.aj ℝ q6 q3097 q2874)
                                         let q3099 := Cash.Proof.node q3097 q2874
                                         have q3100 := Cash.Proof.right1 _ _ _ _ _ q3098 (@Cash.Proof.aj ℝ q6 q2872 q3099)
                                         let q3101 := Cash.Proof.node q2872 q3099
                                         let q3102 := Cash.Proof.node q3093 q3018
                                         have q3103 := Cash.Proof.both _ _ _ _ _ _ _ q3100 q3095 (@Cash.Proof.aj ℝ q6 q3101 q3102)
                                         have q3104 := Cash.Proof.both _ _ _ _ _ _ _ q3090 q3103 (@Cash.Proof.aj ℝ _ _ _)
                                         let q3105 := Cash.Proof.node q2670 q2817
                                         have q3106 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2670 q2817) (@Cash.Proof.aj ℝ q6 q3105 q2753)
                                         let q3107 := Cash.Proof.node q2949 q2630
                                         have q3108 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2630 q2949) (@Cash.Proof.aj ℝ q6 q3009 q3107)
                                         let q3109 := Cash.Proof.node q3105 q2753
                                         let q3110 := Cash.Proof.node q3009 q3107
                                         have q3111 := Cash.Proof.both _ _ _ _ _ _ _ q3106 q3108 (@Cash.Proof.aj ℝ q6 q3109 q3110)
                                         have q3112 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q3109 q3110) (Cash.Proof.node (Cash.Proof.node q2747 q3089) (Cash.Proof.node q3101 q3102))
                                         have q3113 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q3076 q3070 q3077) (Cash.Proof.both _ _ _ _ _ _ _ q3111 q3104 q3112) (@Cash.Proof.aj ℝ _ _ _)
                                         have q3114 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q2759 q3058 q3113
                                         let q3115 := Cash.Proof.node q2143 q2969
                                         have q3116 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2143 q2969) (@Cash.Proof.aj ℝ q6 q3115 q2036)
                                         let q3117 := Cash.Proof.node q3115 q2036
                                         have q3118 := Cash.Proof.left1 _ _ _ _ _ q3116 (@Cash.Proof.aj ℝ q6 q2062 q3117)
                                         let q3119 := Cash.Proof.node q2062 q3117
                                         have q3120 := Cash.Proof.left0 _ _ _ _ _ q3118 (@Cash.Proof.aj ℝ q6 q3119 q1963)
                                         have q3121 := @Cash.Proof.aLeaf ℝ q6 q435 (⟨0, 73727078390784, 0⟩) (⟨0, 6143923199232, 0⟩) (⟨0, 79871001590016, 0⟩) rfl
                                         let q3122 := Cash.Proof.node q3072 q2275
                                         let q3123 := Cash.Proof.leaf ⟨0, 79871001590016, 0⟩ q435
                                         have q3124 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2275 q3072) q3121 (@Cash.Proof.aj ℝ q6 q3122 q3123)
                                         have q3125 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q3122 q3123) (Cash.Proof.node q3119 q1963)
                                         have q3126 := @Cash.Proof.aLeaf ℝ q6 q225 (⟨0, 33792, 0⟩) (⟨0, 640, 0⟩) (⟨0, 34432, 0⟩) rfl
                                         let q3127 := Cash.Proof.leaf ⟨0, 34432, 0⟩ q225
                                         have q3128 := Cash.Proof.left1 _ _ _ _ _ q3126 (@Cash.Proof.aj ℝ q6 q2120 q3127)
                                         let q3129 := Cash.Proof.node q2120 q3127
                                         have q3130 := Cash.Proof.right1 _ _ _ _ _ q3128 (@Cash.Proof.aj ℝ q6 q2869 q3129)
                                         have q3131 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2510 q2163) (Cash.Proof.node q2869 q3129)
                                         have q3132 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2163 q2510) q3130 q3131
                                         let q3133 := Cash.Proof.node q1964 q2464
                                         have q3134 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1964 q2464) (@Cash.Proof.aj ℝ q6 q2870 q3133)
                                         have q3135 := @Cash.Proof.aLeaf ℝ q6 q13 (⟨0, 819200000, 0⟩) (⟨0, 6963200000, 0⟩) (⟨0, 7782400000, 0⟩) rfl
                                         let q3136 := Cash.Proof.leaf ⟨0, 7782400000, 0⟩ q13
                                         have q3137 := Cash.Proof.right0 _ _ _ _ _ q3135 (@Cash.Proof.aj ℝ q6 q3136 q2651)
                                         let q3138 := Cash.Proof.node q2870 q3133
                                         let q3139 := Cash.Proof.node q3136 q2651
                                         have q3140 := Cash.Proof.both _ _ _ _ _ _ _ q3134 q3137 (@Cash.Proof.aj ℝ q6 q3138 q3139)
                                         have q3141 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2425 q2199) (Cash.Proof.node q3138 q3139)
                                         have q3142 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2199 q2425) q3140 q3141
                                         have q3143 := Cash.Proof.both _ _ _ _ _ _ _ q3132 q3142 (@Cash.Proof.aj ℝ _ _ _)
                                         have q3144 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q3124 q3120 q3125) q3143 (@Cash.Proof.aj ℝ _ _ _)
                                         have q3145 := @Cash.Proof.cLeaf ℝ q6 q1967 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
                                         have q3146 := @Cash.Proof.cLeaf ℝ q6 q1992 (⟨409600000, 0, 0⟩) (⟨0, 409600000, 0⟩) rfl
                                         have q3147 := @Cash.Proof.both ℝ _ q1985 q1998 q2611 q2530 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3145 q3146 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3148 := @Cash.Proof.cLeaf ℝ q6 q2006 (⟨511993599936, 0, 0⟩) (⟨0, 511993599936, 0⟩) rfl
                                         have q3149 := @Cash.Proof.both ℝ _ q2074 q2012 q2670 q2817 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3147 q3148 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3150 := @Cash.Proof.cLeaf ℝ q6 q2106 (⟨3200000, 0, 0⟩) (⟨0, 3200000, 0⟩) rfl
                                         have q3151 := @Cash.Proof.left0 ℝ _ q2121 q2146 q2703 Cash.Proof.z q2146 q3150 (@Cash.Proof.azl ℝ q6 q2146)
                                         have q3152 := @Cash.Proof.cLeaf ℝ q6 q2169 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                         have q3153 := @Cash.Proof.left1 ℝ _ q2164 q2175 q2444 Cash.Proof.z q2164 q3152 (@Cash.Proof.azr ℝ q6 q2164)
                                         have q3154 := @Cash.Proof.both ℝ _ q2209 q2185 q2703 q2444 q2146 q2164 (Cash.Proof.node q2146 q2164) q3151 q3153 (@Cash.Proof.aj ℝ q6 q2146 q2164)
                                         have q3155 := @Cash.Proof.azl ℝ q6 (Cash.Proof.node q2146 q2164)
                                         have q3156 := @Cash.Proof.cLeaf ℝ q6 q2250 (⟨40959487994880000, 0, 0⟩) (⟨0, 40959487994880000, 0⟩) rfl
                                         have q3157 := @Cash.Proof.left1 ℝ _ q2369 q2256 q3009 Cash.Proof.z q2369 q3156 (@Cash.Proof.azr ℝ q6 q2369)
                                         have q3158 := @Cash.Proof.cLeaf ℝ q6 q2311 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
                                         have q3159 := @Cash.Proof.cLeaf ℝ q6 q2324 (⟨2047974399744, 0, 0⟩) (⟨0, 2047974399744, 0⟩) rfl
                                         have q3160 := @Cash.Proof.both ℝ _ q2317 q2330 q2942 q2922 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3158 q3159 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3161 := @Cash.Proof.left1 ℝ _ q2335 q2336 q2949 Cash.Proof.z q2335 q3160 (@Cash.Proof.azr ℝ q6 q2335)
                                         have q3162 := @Cash.Proof.cLeaf ℝ q6 q2347 (⟨16384, 0, 0⟩) (⟨0, 16384, 0⟩) rfl
                                         have q3163 := @Cash.Proof.both ℝ _ q2339 q2361 q2949 q2630 q2335 Cash.Proof.z q2335 q3161 q3162 (@Cash.Proof.azr ℝ q6 q2335)
                                         have q3164 := @Cash.Proof.both ℝ _ q2370 q2363 q3009 q3107 q2369 q2335 (Cash.Proof.node q2369 q2335) q3157 q3163 (@Cash.Proof.aj ℝ q6 q2369 q2335)
                                         have q3165 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q3149 q3154 q3155) q3164 (@Cash.Proof.aj ℝ _ _ _)
                                         have q3166 := @Cash.Proof.cLeaf ℝ q6 q2247 (⟨0, 81918975989760000, 0⟩) (⟨81918975989760000, 0, 0⟩) rfl
                                         have q3167 := @Cash.Proof.right0 ℝ _ q2422 q2481 q2257 Cash.Proof.z q2481 q3166 (@Cash.Proof.azl ℝ q6 q2481)
                                         have q3168 := @Cash.Proof.cLeaf ℝ q6 q2003 (⟨0, 1023987199872, 0⟩) (⟨1023987199872, 0, 0⟩) rfl
                                         have q3169 := @Cash.Proof.cLeaf ℝ q6 q2308 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
                                         have q3170 := @Cash.Proof.right1 ℝ _ q1056 q2602 q2318 Cash.Proof.z q1056 q3169 (@Cash.Proof.azr ℝ q6 q1056)
                                         have q3171 := @Cash.Proof.both ℝ _ q2013 q2318 q2544 q2606 Cash.Proof.z q1056 q1056 q3168 q3170 (@Cash.Proof.azl ℝ q6 q1056)
                                         have q3172 := @Cash.Proof.cLeaf ℝ q6 q2278 (⟨0, 8192, 0⟩) (⟨8192, 0, 0⟩) rfl
                                         have q3173 := @Cash.Proof.cLeaf ℝ q6 q2321 (⟨0, 4095948799488, 0⟩) (⟨4095948799488, 0, 0⟩) rfl
                                         have q3174 := @Cash.Proof.both ℝ _ q2286 q2331 q2631 q2653 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3172 q3173 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3175 := @Cash.Proof.both ℝ _ q2395 q2337 q3083 q2657 q1056 Cash.Proof.z q1056 q3171 q3174 (@Cash.Proof.azr ℝ q6 q1056)
                                         let q3176 := Cash.Proof.node q2531 q1056
                                         have q3177 := @Cash.Proof.right1 ℝ _ q2531 q3085 q2397 q1056 q3176 q3175 (@Cash.Proof.aj ℝ q6 q2531 q1056)
                                         have q3178 := @Cash.Proof.right0 ℝ _ q3087 q2732 q2397 q3176 (Cash.Proof.node q3176 q2732) q3177 (@Cash.Proof.aj ℝ q6 q3176 q2732)
                                         have q3179 := @Cash.Proof.aj ℝ q6 q2481 (Cash.Proof.node q3176 q2732)
                                         have q3180 := @Cash.Proof.cLeaf ℝ q6 q2166 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                         have q3181 := @Cash.Proof.right1 ℝ _ q2775 q2792 q2176 Cash.Proof.z q2775 q3180 (@Cash.Proof.azr ℝ q6 q2775)
                                         have q3182 := @Cash.Proof.cLeaf ℝ q6 q2218 (⟨0, 255996799968, 0⟩) (⟨255996799968, 0, 0⟩) rfl
                                         have q3183 := @Cash.Proof.right0 ℝ _ q2818 q2873 q2226 Cash.Proof.z q2873 q3182 (@Cash.Proof.azl ℝ q6 q2873)
                                         let q3184 := Cash.Proof.node q3097 q2873
                                         have q3185 := @Cash.Proof.right1 ℝ _ q3097 q2874 q2226 q2873 q3184 q3183 (@Cash.Proof.aj ℝ q6 q3097 q2873)
                                         have q3186 := Cash.Proof.both _ _ _ _ _ _ _ q3181 q3185 (@Cash.Proof.aj ℝ q6 q2775 q3184)
                                         have q3187 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2775 q3184) q3102
                                         have q3188 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q3167 q3178 q3179) (Cash.Proof.right0 _ _ _ _ _ q3186 q3187) (@Cash.Proof.aj ℝ _ _ _)
                                         have q3189 := Cash.Proof.both _ _ _ _ _ _ _ q3165 q3188 (@Cash.Proof.aj ℝ _ _ _)
                                         have q3190 := Cash.Proof.both _ _ _ _ _ _ _ q3144 q3189 (@Cash.Proof.aj ℝ _ _ _)
                                         have q3192 := @Cash.Proof.cLeaf ℝ q6 q364 (⟨10239871998720000, 0, 0⟩) (⟨0, 10239871998720000, 0⟩) rfl
                                         have q3193 := @Cash.Proof.cLeaf ℝ q6 q375 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                         have q3194 := @Cash.Proof.both ℝ _ q370 q391 q2986 q2791 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3192 q3193 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3195 := @Cash.Proof.cLeaf ℝ q6 q410 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
                                         have q3196 := @Cash.Proof.both ℝ _ q398 q416 q3038 q2598 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3194 q3195 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3197 := @Cash.Proof.cLeaf ℝ q6 q431 (⟨127998399984, 0, 0⟩) (⟨0, 127998399984, 0⟩) rfl
                                         have q3198 := @Cash.Proof.both ℝ _ q1102 q636 q3072 q2275 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3196 q3197 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3199 := @Cash.Proof.cLeaf ℝ q6 q435 (⟨79871001590016, 0, 0⟩) (⟨0, 79871001590016, 0⟩) rfl
                                         have q3200 := Cash.Proof.both _ _ _ _ _ _ _ q3198 q3199 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3201 := @Cash.Proof.cLeaf ℝ q6 q757 (⟨8191897598976, 0, 0⟩) (⟨0, 8191897598976, 0⟩) rfl
                                         have q3202 := @Cash.Proof.cLeaf ℝ q6 q775 (⟨15999799998, 0, 0⟩) (⟨0, 15999799998, 0⟩) rfl
                                         have q3203 := @Cash.Proof.both ℝ _ q763 q781 q2143 q2969 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3201 q3202 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3204 := @Cash.Proof.cLeaf ℝ q6 q833 (⟨32768, 0, 0⟩) (⟨0, 32768, 0⟩) rfl
                                         have q3205 := @Cash.Proof.both ℝ _ q1108 q839 q3115 q2036 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3203 q3204 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3206 := @Cash.Proof.cLeaf ℝ q6 q693 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
                                         have q3207 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨153598079980800000000, 0, 0⟩) (⟨0, 153598079980800000000, 0⟩) rfl
                                         have q3208 := Cash.Proof.both _ _ _ _ _ _ _ q3206 q3207 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3209 := Cash.Proof.both _ _ _ _ _ _ _ q3208 q3205 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3210 := @Cash.Proof.cLeaf ℝ q6 q907 (⟨100000, 0, 0⟩) (⟨0, 100000, 0⟩) rfl
                                         have q3211 := @Cash.Proof.cLeaf ℝ q6 q1248 (⟨0, 100000, 0⟩) (⟨100000, 0, 0⟩) rfl
                                         have q3212 := @Cash.Proof.both ℝ _ q1023 q1333 q1960 q1961 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3210 q3211 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3213 := @Cash.Proof.left0 ℝ _ q1901 q11 q1963 Cash.Proof.z q11 q3212 (@Cash.Proof.azl ℝ q6 q11)
                                         have q3214 := @Cash.Proof.both ℝ _ (Cash.Proof.node q1896 q1892) q1903 q3119 q1963 Cash.Proof.z q11 q11 q3209 q3213 (@Cash.Proof.azl ℝ q6 q11)
                                         have q3215 := Cash.Proof.both _ _ _ _ _ _ _ q3200 q3214 (@Cash.Proof.azl ℝ q6 q11)
                                         have q3216 := @Cash.Proof.cLeaf ℝ q6 q1156 (⟨102400000, 0, 0⟩) (⟨0, 102400000, 0⟩) rfl
                                         have q3217 := @Cash.Proof.cLeaf ℝ q6 q1168 (⟨327675903959040000, 0, 0⟩) (⟨0, 327675903959040000, 0⟩) rfl
                                         have q3218 := @Cash.Proof.both ℝ _ q1162 q1174 q2510 q2163 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3216 q3217 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3219 := @Cash.Proof.cLeaf ℝ q6 q176 (⟨799989999900000000, 0, 0⟩) (⟨0, 799989999900000000, 0⟩) rfl
                                         have q3220 := @Cash.Proof.cLeaf ℝ q6 q1236 (⟨6400000, 0, 0⟩) (⟨0, 6400000, 0⟩) rfl
                                         have q3221 := @Cash.Proof.cLeaf ℝ q6 q225 (⟨34432, 0, 0⟩) (⟨0, 34432, 0⟩) rfl
                                         have q3222 := @Cash.Proof.both ℝ _ q1242 q1909 q2120 q3127 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3220 q3221 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3223 := @Cash.Proof.both ℝ _ q1193 q1911 q2869 q3129 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3219 q3222 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3224 := @Cash.Proof.both ℝ _ q1351 q1914 (Cash.Proof.node q2510 q2163) (Cash.Proof.node q2869 q3129) Cash.Proof.z Cash.Proof.z Cash.Proof.z q3218 q3223 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3225 := @Cash.Proof.cLeaf ℝ q6 q1659 (⟨800000, 0, 0⟩) (⟨0, 800000, 0⟩) rfl
                                         have q3226 := @Cash.Proof.cLeaf ℝ q6 q1689 (⟨0, 100000, 0⟩) (⟨100000, 0, 0⟩) rfl
                                         have q3227 := @Cash.Proof.cLeaf ℝ q6 q1699 (⟨0, 800000, 0⟩) (⟨800000, 0, 0⟩) rfl
                                         have q3228 := @Cash.Proof.both ℝ _ q1694 q1717 q1964 q2464 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3226 q3227 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3229 := @Cash.Proof.both ℝ _ q1665 q1925 q2870 q3133 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3225 q3228 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3230 := @Cash.Proof.aLeaf ℝ q6 q13 (⟨7782399999, 0, 0⟩) (⟨0, 7782400000, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q3231 := @Cash.Proof.cLeaf ℝ q6 q1792 (⟨4095948799488, 0, 0⟩) (⟨0, 4095948799488, 0⟩) rfl
                                         have q3232 := @Cash.Proof.both ℝ _ q1929 q1798 q3136 q2651 q14 Cash.Proof.z q14 q3230 q3231 (@Cash.Proof.azr ℝ q6 q14)
                                         have q3233 := @Cash.Proof.both ℝ _ (Cash.Proof.node q1665 q1925) (Cash.Proof.node q1929 q1798) q3138 q3139 Cash.Proof.z q14 q14 q3229 q3232 (@Cash.Proof.azl ℝ q6 q14)
                                         have q3234 := @Cash.Proof.cLeaf ℝ q6 q1541 (⟨81918975989760000, 0, 0⟩) (⟨0, 81918975989760000, 0⟩) rfl
                                         have q3235 := @Cash.Proof.cLeaf ℝ q6 q1553 (⟨819200000, 0, 0⟩) (⟨0, 819200000, 0⟩) rfl
                                         have q3236 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨25599679996800000000, 0, 0⟩) (⟨0, 25599679996800000000, 0⟩) rfl
                                         have q3237 := Cash.Proof.both _ _ _ _ _ _ _ q3235 q3236 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3238 := Cash.Proof.both _ _ _ _ _ _ _ q3234 q3237 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3239 := Cash.Proof.both _ _ _ _ _ _ _ q3238 q3233 (@Cash.Proof.azl ℝ q6 q14)
                                         have q3240 := Cash.Proof.both _ _ _ _ _ _ _ q3224 q3239 (@Cash.Proof.azl ℝ q6 q14)
                                         have q3241 := Cash.Proof.both _ _ _ _ _ _ _ q3215 q3240 (@Cash.Proof.aj ℝ q6 q11 q14)
                                         have q3242 := @Cash.Proof.cLeaf ℝ q6 q1789 (⟨0, 8191897598976, 0⟩) (⟨8191897598976, 0, 0⟩) rfl
                                         have q3243 := @Cash.Proof.cLeaf ℝ q6 q1538 (⟨0, 163837951979520000, 0⟩) (⟨163837951979520000, 0, 0⟩) rfl
                                         have q3244 := @Cash.Proof.both ℝ _ q1799 q1548 q2146 q2164 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3242 q3243 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3245 := @Cash.Proof.cLeaf ℝ q6 q437 (⟨0, 127998399984, 0⟩) (⟨127998399984, 0, 0⟩) rfl
                                         have q3246 := @Cash.Proof.cLeaf ℝ q6 q1208 (⟨0, 12799839998400000000, 0⟩) (⟨12799839998400000000, 0, 0⟩) rfl
                                         have q3247 := @Cash.Proof.both ℝ _ q639 q1218 q2225 q2244 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3245 q3246 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3248 := @Cash.Proof.cLeaf ℝ q6 q1471 (⟨0, 63999199992, 0⟩) (⟨63999199992, 0, 0⟩) rfl
                                         have q3249 := @Cash.Proof.cLeaf ℝ q6 q642 (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) rfl
                                         have q3250 := @Cash.Proof.both ℝ _ q1479 q652 q2276 q2285 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3248 q3249 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3251 := @Cash.Proof.cLeaf ℝ q6 q892 (⟨0, 32767590395904, 0⟩) (⟨32767590395904, 0, 0⟩) rfl
                                         have q3252 := @Cash.Proof.both ℝ _ q1935 q900 (Cash.Proof.node q2276 q2285) q2305 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3250 q3251 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3253 := Cash.Proof.both _ _ _ _ _ _ _ q3247 q3252 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3254 := @Cash.Proof.both ℝ _ q1831 (Cash.Proof.node q1937 q1938) (Cash.Proof.node q2146 q2164) (Cash.Proof.node q2369 q2335) Cash.Proof.z Cash.Proof.z Cash.Proof.z q3244 q3253
                                           (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3255 := @Cash.Proof.cLeaf ℝ q6 q1686 (⟨200000, 0, 0⟩) (⟨0, 200000, 0⟩) rfl
                                         have q3256 := @Cash.Proof.cLeaf ℝ q6 q730 (⟨0, 409600000, 0⟩) (⟨409600000, 0, 0⟩) rfl
                                         have q3257 := @Cash.Proof.both ℝ _ q740 q1055 q2531 q1056 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3256 q1054 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3258 := @Cash.Proof.cLeaf ℝ q6 q1656 (⟨0, 1600000, 0⟩) (⟨1600000, 0, 0⟩) rfl
                                         have q3259 := @Cash.Proof.cLeaf ℝ q6 q1482 (⟨0, 3276800000, 0⟩) (⟨3276800000, 0, 0⟩) rfl
                                         have q3260 := @Cash.Proof.both ℝ _ q1666 q1492 q2704 q2720 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3258 q3259 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3261 := @Cash.Proof.both ℝ _ q1091 q1879 q3176 q2732 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3257 q3260 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3262 := @Cash.Proof.both ℝ _ q1695 q1941 q2481 (Cash.Proof.node q3176 q2732) Cash.Proof.z Cash.Proof.z Cash.Proof.z q3255 q3261 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3263 := @Cash.Proof.cLeaf ℝ q6 q1371 (⟨0, 25600000, 0⟩) (⟨25600000, 0, 0⟩) rfl
                                         have q3264 := @Cash.Proof.cLeaf ℝ q6 q178 (⟨0, 677111535915360000, 0⟩) (⟨677111535915360000, 0, 0⟩) rfl
                                         have q3265 := @Cash.Proof.cLeaf ℝ q6 q1703 (⟨0, 800000, 0⟩) (⟨800000, 0, 0⟩) rfl
                                         have q3266 := Cash.Proof.both _ _ _ _ _ _ _ q3264 q3265 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3267 := @Cash.Proof.both ℝ _ q1381 q1875 q2775 q3184 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3263 q3266 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3268 := @Cash.Proof.cLeaf ℝ q6 q867 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
                                         have q3269 := @Cash.Proof.cLeaf ℝ q6 q377 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                         have q3270 := @Cash.Proof.both ℝ _ q875 q394 q2900 q2943 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3268 q3269 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3271 := @Cash.Proof.cLeaf ℝ q6 q974 (⟨0, 7999899999, 0⟩) (⟨7999899999, 0, 0⟩) rfl
                                         have q3272 := @Cash.Proof.cLeaf ℝ q6 q1039 (⟨0, 5119935999360000, 0⟩) (⟨5119935999360000, 0, 0⟩) rfl
                                         have q3273 := @Cash.Proof.cLeaf ℝ q6 q878 (⟨0, 40959487994880000, 0⟩) (⟨40959487994880000, 0, 0⟩) rfl
                                         have q3274 := @Cash.Proof.both ℝ _ q1049 q888 q2987 q3007 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3272 q3273 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3275 := @Cash.Proof.both ℝ _ q1361 q1061 q2970 q3012 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3271 q3274 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3276 := @Cash.Proof.both ℝ _ q1134 q1943 q3093 q3018 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3270 q3275 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3277 := @Cash.Proof.both ℝ _ q1877 q1945 (Cash.Proof.node q2775 q3184) q3102 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3267 q3276 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3278 := Cash.Proof.both _ _ _ _ _ _ _ q3262 q3277 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3279 := Cash.Proof.both _ _ _ _ _ _ _ q3254 q3278 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q3280 := Cash.Proof.both _ _ _ _ _ _ _ q3241 q3279 (@Cash.Proof.azr ℝ _ _)
                                         have q3283 := fun (q1 : (¬q3 ^ 8 * Shape.vol a ≤ Inv.Scale.dust q4 :)) => have q1007 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q1003 q1005 q1006)
                                           (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q1013 := (Cash.L.negD _ _ 2 q1012 (Cash.L.negD _ _ 1 q1010 (Cash.L.packD _ _ q1007)) :); have q1019 := (fun (q903 : Cash.L.D q912 6) =>
                                           Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q906) q1014 q1015 q1017 _ _ 1 _ (@Cash.L.topD ℝ q6 q906) (Cash.L.refute _ _ q992) q1013 q903
                                           (@Eq.refl Bool true) :); have q1020 := (@Cash.L.unpackD ℝ q6 q912 Cash.Proof.Kind.gt (Cash.L.refute _ _ q1019) :); have q1025 := (Cash.Proof.hmul _ _ _ _ _ q1020 (@Cash.Proof.hpos ℝ q6
                                           (⟨100000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q1021 q1022 q1024) :); have q1026 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q902 q1025 (@Cash.Proof.both ℝ _ q899 q900 q1023 _ _ _ _
                                           (@Cash.Proof.aj ℝ _ q899 q1023) (@Cash.Proof.ajs ℝ _ q900 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q1038 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q1026 (Cash.Proof.heqMul _ _ _ q1034 q1037)
                                           (@Cash.Proof.both ℝ _ _ _ _ _ _ q900 _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left0 ℝ _ _ q900 _ _ q900 (@Cash.Proof.cLeaf ℝ _ q910 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q900))
                                           (@Cash.Proof.aj ℝ _ _ q900)) :); have q1060 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q1038 q1059 (@Cash.Proof.both ℝ _ _ q900 _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                           (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q900 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q1074 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q891 q1060
                                           (Cash.Proof.both _ _ _ _ _ _ _ q1072 q1066 q1073) :); have q1096 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q866 q1074 (Cash.Proof.both _ _ _ _ _ _ _ q1090 q1094 q1095) :);
                                           have q1140 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q690 q1096 q1139 :); have q1284 := (fun (q1266 : Cash.L.D q906 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                           (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q906) q1014 q1015 q1017 _ _ 1 _ q1266 (Cash.L.refute _ _ q1282) q1013 (@Cash.L.topD ℝ q6 q912) rfl :); have q1286 := (fun (q1251 : Cash.L.D q1247 6) =>
                                           Cash.L.Product.conflict _ _ _ q1002 _ _ _ (Cash.L.refute _ _ q1265) q1251 (Cash.L.refute _ _ q1284) rfl :); have q1299 := (fun (q1246 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf
                                           ⟨1, 0, 0⟩ q1248) q229) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q58) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1247) q1250 q1295 _ _ 5 2
                                           (@Cash.L.topD ℝ q6 q58) (Cash.L.refute _ _ q1286) (Cash.L.negD _ _ 6 q1293 q1292) (Cash.L.negD _ _ _ q1297 q1246) (@Eq.refl Bool true) :); have q1300 := (Cash.L.negD _ _ _ q1297
                                           (Cash.L.refute _ _ q1299) :); have q1302 := (@Cash.L.unpackD ℝ q6 (Cash.Proof.node q1301 q380) Cash.Proof.Kind.ge q1300 :); have q1306 := (Cash.Proof.hmul _ _ _ _ _ q1302 (@Cash.Proof.hpos ℝ q6
                                           (⟨100000, 0, 0⟩) rfl) q1305 :); have q1307 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q1245 q1306 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ q1242 q1243 _ _ _
                                           (@Cash.Proof.aj ℝ _ q1242 _) (@Cash.Proof.aj ℝ _ _ q1243)) (@Cash.Proof.aj ℝ _ _ _)) :); have q1341 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q1307 q1332
                                           (Cash.Proof.right0 _ _ _ _ _ q1339 q1340) :); have q1350 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q1228 q1341 q1349 :);
                                           have q1366 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q1178 q1350 (Cash.Proof.both _ _ _ _ _ _ _ q1358 q1364 q1365) :);
                                           have q1537 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q1366 q1512 q1536 :); have q1887 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q1537 q1836 q1886 :);
                                           have q1950 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q1140 q1887 q1949 :); have q1953 := (@Cash.L.weaken ℝ _ q906 1 3 rfl (Cash.L.refute _ _ q1284) :); have q1955 := (fun
                                           (q1951 : Cash.L.D q1952 3) => Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked ℝ _ _ q1253 q1247 q906 _ _ q908 _ q1952 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1253)
                                           (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1247) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q906) q1002 (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.both ℝ _ _ _ _ _ q908 _ q908
                                           (@Cash.Proof.left1 ℝ _ q908 q1301 _ _ q908 q1294 (@Cash.Proof.azr ℝ q6 q908)) (@Cash.Proof.cLeaf ℝ _ q1689 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ q6 q908))) q1953 q1951 :);
                                           have q1956 := (@Cash.L.unpackD ℝ q6 q1952 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1955) :); have q1988 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1956 q1965) q1987
                                           (@Cash.Proof.right0 ℝ _ _ q1985 _ _ _ (@Cash.Proof.both ℝ _ q1963 q1964 q1984 _ _ _ _ (@Cash.Proof.ajs ℝ _ q1963 q1984) (@Cash.Proof.ajs ℝ _ q1964 _) (@Cash.Proof.aj ℝ _ _ _))
                                           (@Cash.Proof.aj ℝ _ _ q1985)) :); have q2002 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1988 q2001 (@Cash.Proof.left1 ℝ _ _ q1985 _ _ _ (@Cash.Proof.right0 ℝ _ q1998 q1999 q1985 _ _
                                           (@Cash.Proof.aj ℝ _ q1985 q1998) (@Cash.Proof.aj ℝ _ _ q1999)) (@Cash.Proof.aj ℝ _ _ _)) :); have q2081 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q2002 q2060
                                           (Cash.Proof.both _ _ _ _ _ _ _ q2073 q2079 q2080) :); have q2217 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q2081 q2189 q2216 :);
                                           have q2403 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q2217 q2380 q2402 :); have q3191 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q2403 q3114 q3190 :);
                                           have q3281 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q1950 q3191 q3280 :); have q3282 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q343 q3281
                                           (@Cash.Proof.both ℝ _ _ q342 q11 q14 _ _ _ (@Cash.Proof.cLeaf ℝ _ q10 _ _ (@Eq.refl Bool true)) q1027 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q3282 :)
                                         exact Classical.byContradiction q3283)
  exact sub_le_iff_le_add'.mpr ((Track.pair_bound (x := h.y) (y := h.push)
    (fun _ _ => congrArg₂ (· + ·))).trans (add_le_add h.base.le
      (e.trans (by rw [u,zero_add]; exact j))))

variable [WAPI]

namespace Theater.House
variable (h : t.House)
include h

lemma rolling : t.Rolling := ⟨h.estate.traffic,Pile.cap⟩

variable [PrismAPI]

lemma origin {a : Shape (t.g r)} {x : Pile t r a} (m : x.Origin) :
    x.Steady (t.I.dust^64) := by
  cases m with
  | full x e => exact (Pile.Steady.full e).mono (by positivity)
  | tag p init top => exact p.steady h.estate h.rolling init top

lemma winner {R} {q : Bill t r R} (s : q.Scope (t.I.H^2))
    {p} (n : q.receipt.Near p) : p.Steady (t.I.dust^8) :=
  Bill.winner_steady h.rolling (fun i => h.origin (s.origin i)) s.len s.dst n

lemma social : t.Social :=
  fun _ s _ n => (h.winner s n).flat (h.atSpace _) s.src

end Theater.House

namespace Script.Play

variable {t : Script} (q : Play t r) (h : t.toTheater.House)

include h

set_option maxHeartbeats 4000000 in
/-- Steadiness on plain keys, for Trip. -/
lemma steady [PrismAPI] {k} (hp : t.plain r (.key k)) :
    (q.supplier k).Steady t.I.dust := by
  match k with
  | .nil a => exact nil_steady a.property
  | .win j => exact (h.winner ((q.m.scope j).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                       let qq2 := t.toDial
                                                       let qq3 := qq2.I
                                                       let qq4 : ℝ := Nat.cast qq3.M
                                                       let qq5 := Inv.Scale.H qq3
                                                       let qq7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                       let qq8 := Cash.Proof.pre qq4 100000 Cash.Proof.eps
                                                       let qq9 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq8
                                                       let qq10 := Cash.Proof.pre (Cash.L.Lg qq9) 1 Cash.Proof.eps
                                                       let qq11 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq10
                                                       let qq12 := Cash.Proof.pre qq5 1 Cash.Proof.eps
                                                       let qq13 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq12
                                                       let qq14 := Cash.Proof.pre (Cash.L.Lg qq13) 1 Cash.Proof.eps
                                                       let qq15 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq14
                                                       let qq18 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 50000 Cash.Proof.eps)
                                                       let qq20 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 25000 Cash.Proof.eps)
                                                       let qq22 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 12500 Cash.Proof.eps)
                                                       let qq24 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 6250 Cash.Proof.eps)
                                                       let qq26 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 3125 Cash.Proof.eps)
                                                       let qq28 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 3124 Cash.Proof.eps)
                                                       let qq30 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 1562 Cash.Proof.eps)
                                                       let qq32 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 781 Cash.Proof.eps)
                                                       let qq34 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 780 Cash.Proof.eps)
                                                       let qq36 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 390 Cash.Proof.eps)
                                                       let qq38 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 195 Cash.Proof.eps)
                                                       let qq40 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 194 Cash.Proof.eps)
                                                       let qq42 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 97 Cash.Proof.eps)
                                                       let qq44 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 96 Cash.Proof.eps)
                                                       let qq46 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 48 Cash.Proof.eps)
                                                       let qq48 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 24 Cash.Proof.eps)
                                                       let qq50 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 12 Cash.Proof.eps)
                                                       let qq52 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 6 Cash.Proof.eps)
                                                       let qq54 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 3 Cash.Proof.eps)
                                                       let qq56 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 2 Cash.Proof.eps)
                                                       let qq58 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 1 Cash.Proof.eps)
                                                       have qq59 := Cash.Proof.preB qq5 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq59 rfl
                                                       have qq61 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq7 qq5)
                                                       let qq62 := Cash.Proof.pre qq5 2 Cash.Proof.eps
                                                       have qq63 := @Cash.Proof.cLeaf ℝ qq7 qq62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq64 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ qq61 qq60) qq63
                                                       have qq65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq4) qq64 (@Cash.Proof.aj ℝ _ qq58 _)
                                                       let qq67 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq62
                                                       have qq68 := @Cash.Proof.cLeaf ℝ qq7 qq62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq69 := @Cash.Proof.left1 ℝ _ qq58 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq62) qq67 Cash.Proof.z qq58 qq68 (@Cash.Proof.azr ℝ qq7 qq58)
                                                       let qq70 := Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps
                                                       have qq71 := @Cash.Proof.cLeaf ℝ qq7 qq70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       let qq72 := Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps
                                                       let qq73 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq72
                                                       have qq74 := Cash.Proof.left1 _ _ _ _ _ qq71 (@Cash.Proof.azr ℝ qq7 qq73)
                                                       let qq75 := Cash.Proof.node qq73 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq70)
                                                       have qq120 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq7 qq4)
                                                       have qq121 := Cash.Proof.preB qq4 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq121 rfl
                                                       have qq123 := Cash.Proof.preB qq4 _ _ _ 2 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq123 rfl
                                                       have qq125 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq120 qq122) (@Cash.Proof.normAtom ℝ qq7 qq4) qq124
                                                       have qq126 := Cash.Proof.preB qq4 _ _ _ 3 3 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq126 rfl
                                                       have qq128 := Cash.Proof.preB qq4 _ _ _ 6 6 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq128 rfl
                                                       have qq130 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq125 qq127) qq129
                                                       have qq131 := Cash.Proof.preB qq4 _ _ _ 12 12 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq131 rfl
                                                       have qq133 := Cash.Proof.preB qq4 _ _ _ 24 24 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq133 rfl
                                                       have qq135 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq130 qq132) qq134
                                                       have qq136 := Cash.Proof.preB qq4 _ _ _ 48 48 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq136 rfl
                                                       have qq138 := Cash.Proof.preB qq4 _ _ _ 96 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq138 rfl
                                                       have qq140 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq135 qq137) (@Cash.Proof.normAtom ℝ qq7 qq4) qq139
                                                       have qq141 := Cash.Proof.preB qq4 _ _ _ 97 97 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq141 rfl
                                                       have qq143 := Cash.Proof.preB qq4 _ _ _ 194 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq143 rfl
                                                       have qq145 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq140 qq142) (@Cash.Proof.normAtom ℝ qq7 qq4) qq144
                                                       have qq146 := Cash.Proof.preB qq4 _ _ _ 195 195 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq146 rfl
                                                       have qq148 := Cash.Proof.preB qq4 _ _ _ 390 390 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq148 rfl
                                                       have qq150 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq145 qq147) qq149
                                                       have qq151 := Cash.Proof.preB qq4 _ _ _ 780 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq151 rfl
                                                       have qq153 := Cash.Proof.powSucc _ _ _ _ _ qq150 (@Cash.Proof.normAtom ℝ qq7 qq4) qq152
                                                       have qq154 := Cash.Proof.preB qq4 _ _ _ 781 781 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq154 rfl
                                                       have qq156 := Cash.Proof.preB qq4 _ _ _ 1562 1562 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq156 rfl
                                                       have qq158 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq153 qq155) qq157
                                                       have qq159 := Cash.Proof.preB qq4 _ _ _ 3124 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq159 rfl
                                                       have qq161 := Cash.Proof.powSucc _ _ _ _ _ qq158 (@Cash.Proof.normAtom ℝ qq7 qq4) qq160
                                                       have qq162 := Cash.Proof.preB qq4 _ _ _ 3125 3125 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq162 rfl
                                                       have qq164 := Cash.Proof.preB qq4 _ _ _ 6250 6250 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq164 rfl
                                                       have qq166 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq161 qq163) qq165
                                                       have qq167 := Cash.Proof.preB qq4 _ _ _ 12500 12500 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq168 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq167 rfl
                                                       have qq169 := Cash.Proof.preB qq4 _ _ _ 25000 25000 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq169 rfl
                                                       have qq171 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq166 qq168) qq170
                                                       have qq172 := Cash.Proof.preB qq4 _ _ _ 50000 50000 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq173 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq172 rfl
                                                       have qq174 := @Cash.Proof.cLeaf ℝ qq7 qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq175 := @Cash.Proof.normNeg ℝ _ (qq4 ^ 100000 :) qq9 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8) (Cash.Proof.powDouble _ _ _ _ qq171 qq173) qq174
                                                       have qq176 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq5) qq175 (@Cash.Proof.ajs ℝ _ qq13 _)
                                                       have qq177 := And.right (And.right (And.right (And.right (Dial.pay qq2))))
                                                       have qq178 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq176 (And.left (And.right (And.right qq177)))
                                                       have qq179 := @Cash.Proof.cLeaf ℝ qq7 qq8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq180 := @Cash.Proof.cLeaf ℝ qq7 qq12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq181 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8) qq13 qq9 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq179 qq180
                                                         (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq184 := @Cash.Proof.cLeaf ℝ qq7 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq185 := @Cash.Proof.cLeaf ℝ qq7 qq14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq186 := Cash.Proof.both _ _ _ _ _ _ _ qq184 qq185 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       let qq188 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq14
                                                       have qq190 := @Cash.Proof.hpos ℝ qq7 (⟨100000000, 0, 69314718⟩) rfl
                                                       have qq191 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                       have qq192 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq193 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                       have qq194 := Cash.L.log2Upper _ _ qq191 (Cash.Proof.left1 _ _ _ _ _ qq192 qq193)
                                                       have qq195 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                                       have qq196 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                       have qq197 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq196 rfl
                                                       have qq198 := Cash.Proof.mulL _ _ _ _ _ _ qq195 qq197 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq199 := Cash.L.posScaleD _ _ _ 1 qq190 qq198 (Cash.L.packD _ _ qq194)
                                                       have qq200 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq199
                                                       have qq201 := @Cash.Proof.hpos ℝ qq7 (⟨10944065471302592124840187008, 0, 17856⟩) rfl
                                                       have qq202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10944065471302592124840187008, 0, 17856⟩) (⟨10944065471302592124840187008, 0, 17856⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                                       have qq203 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨10944065471302592124840187008, 0, 17856⟩) (⟨0, 15788948767580796403200000000, 17856⟩) qq196 rfl
                                                       have qq204 := Cash.Proof.mulL _ _ _ _ _ _ qq202 qq203 (@Cash.Proof.aj ℝ _ _ _)
                                                       let qq205 : ℝ := Nat.cast qq3.G
                                                       let qq206 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq205 2500 Cash.Proof.eps)
                                                       have qq207 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq206
                                                       let qq208 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq205 5000 Cash.Proof.eps)
                                                       have qq209 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq208
                                                       have qq210 := Cash.Proof.preB qq205 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq211 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq210 rfl
                                                       let qq212 := Cash.Proof.pre (Cash.L.Lg qq206) 1 Cash.Proof.eps
                                                       have qq213 := @Cash.Proof.aLeaf ℝ qq7 qq212 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq214 := @Cash.Proof.cLeaf ℝ qq7 qq212 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let qq215 := Cash.Proof.pre (Cash.L.Lg qq208) 1 Cash.Proof.eps
                                                       let qq216 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq215
                                                       have qq217 := Cash.Proof.left1 _ _ _ _ _ qq214 (@Cash.Proof.azr ℝ qq7 qq216)
                                                       have qq218 := Cash.L.sqLinked _ _ _ _ _ _ qq207 qq209 qq211 qq213 qq217
                                                       have qq219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3999980000, 0, 0⟩) (⟨3999980000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq215) (@Eq.refl Bool true)
                                                       have qq220 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨3999980000, 0, 0⟩) (⟨0, 7999960000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq212) (@Eq.refl Bool true)
                                                       let qq221 := Cash.Proof.leaf ⟨3999980000, 0, 0⟩ qq215
                                                       let qq222 := Cash.Proof.leaf ⟨0, 7999960000, 0⟩ qq212
                                                       have qq223 := Cash.Proof.mulL _ _ _ _ _ _ qq219 qq220 (@Cash.Proof.aj ℝ qq7 qq221 qq222)
                                                       have qq224 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq218)) qq223
                                                       have qq225 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq200 qq201 qq204) qq224 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ qq221 qq222 _ _ _
                                                         (@Cash.Proof.aj ℝ _ _ qq221) (@Cash.Proof.aj ℝ _ _ qq222)) (@Cash.Proof.aj ℝ _ _ _))
                                                       let qq226 := Cash.Proof.pre (Cash.L.Lg qq22) 1 Cash.Proof.eps
                                                       have qq227 := @Cash.Proof.aLeaf ℝ qq7 qq226 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq228 := @Cash.Proof.cLeaf ℝ qq7 qq226 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let qq229 := Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps
                                                       let qq230 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq229
                                                       have qq231 := Cash.Proof.left1 _ _ _ _ _ qq228 (@Cash.Proof.azr ℝ qq7 qq230)
                                                       have qq232 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq22) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq20) qq168 qq227 qq231
                                                       have qq233 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq229) (@Eq.refl Bool true)
                                                       have qq234 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq226) (@Eq.refl Bool true)
                                                       let qq235 := Cash.Proof.leaf ⟨4, 0, 0⟩ qq229
                                                       let qq236 := Cash.Proof.leaf ⟨0, 8, 0⟩ qq226
                                                       have qq237 := Cash.Proof.mulL _ _ _ _ _ _ qq233 qq234 (@Cash.Proof.aj ℝ qq7 qq235 qq236)
                                                       have qq238 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq232)) qq237
                                                       let qq239 := Cash.Proof.node (Cash.Proof.leaf ⟨10944065471302592124840187008, 0, 17856⟩ Cash.Proof.eps) qq221
                                                       let qq240 := Cash.Proof.node qq239 qq235
                                                       have qq241 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq239 qq235) (@Cash.Proof.aj ℝ qq7 qq240 qq236)
                                                       let qq242 := Cash.Proof.node qq240 qq236
                                                       have qq243 := Cash.Proof.left0 _ _ _ _ _ qq241 (@Cash.Proof.aj ℝ qq7 qq242 qq222)
                                                       have qq244 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq242 qq222) (Cash.Proof.leaf ⟨0, 15788948767580796403200000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                       have qq245 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq225 qq238 (Cash.Proof.left0 _ _ _ _ _ qq243 qq244)
                                                       let qq247 := Cash.Proof.pre (Cash.L.Lg qq54) 1 Cash.Proof.eps
                                                       let qq248 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq247
                                                       let qq249 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq72
                                                       let qq250 := Cash.Proof.pre (Cash.L.Lg qq56) 1 Cash.Proof.eps
                                                       let qq251 := Cash.Proof.node (Cash.Proof.node qq248 qq249) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq250)
                                                       let qq252 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq250
                                                       have qq253 := @Cash.Proof.cLeaf ℝ qq7 qq72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq254 := Cash.Proof.left1 _ _ _ _ _ qq253 (@Cash.Proof.azr ℝ qq7 qq248)
                                                       have qq255 := @Cash.Proof.cLeaf ℝ qq7 qq250 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq256 := Cash.Proof.both _ _ _ _ _ _ _ qq254 qq255 (@Cash.Proof.azr ℝ qq7 qq248)
                                                       have qq257 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq56) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq58)
                                                         (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq54) qq124 (@Cash.Proof.ajs ℝ qq7 qq252 qq73) qq256
                                                       have qq261 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32768, 0, 0⟩) (⟨0, 32768, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq250) rfl
                                                       have qq262 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32768, 0, 0⟩) (⟨32768, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq247) (@Eq.refl Bool true)
                                                       have qq263 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32768, 0, 0⟩) (⟨0, 32768, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq72) rfl
                                                       let qq264 := Cash.Proof.leaf ⟨32768, 0, 0⟩ qq247
                                                       let qq265 := Cash.Proof.leaf ⟨0, 32768, 0⟩ qq72
                                                       have qq266 := Cash.Proof.mulL _ _ _ _ _ _ qq262 qq263 (@Cash.Proof.aj ℝ qq7 qq264 qq265)
                                                       let qq267 := Cash.Proof.leaf ⟨0, 32768, 0⟩ qq250
                                                       have qq268 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq264 qq265) qq267
                                                       let qq271 := Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps
                                                       let qq272 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq271
                                                       let qq273 := Cash.Proof.pre (Cash.L.Lg qq34) 1 Cash.Proof.eps
                                                       let qq274 := Cash.Proof.node (Cash.Proof.node qq272 qq249) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq273)
                                                       let qq275 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq273
                                                       have qq276 := Cash.Proof.left1 _ _ _ _ _ qq253 (@Cash.Proof.azr ℝ qq7 qq272)
                                                       have qq277 := @Cash.Proof.cLeaf ℝ qq7 qq273 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq278 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq272 qq249) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq273) qq73 qq275 qq272 Cash.Proof.z qq272 qq276 qq277 (@Cash.Proof.azr ℝ qq7 qq272)
                                                       have qq279 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq34) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq58)
                                                         (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq32) qq152 (@Cash.Proof.ajs ℝ qq7 qq275 qq73) qq278
                                                       have qq283 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq273) (@Eq.refl Bool true)
                                                       have qq284 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq271) (@Eq.refl Bool true)
                                                       have qq285 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq72) rfl
                                                       let qq286 := Cash.Proof.leaf ⟨128, 0, 0⟩ qq271
                                                       let qq287 := Cash.Proof.leaf ⟨0, 128, 0⟩ qq72
                                                       have qq288 := Cash.Proof.mulL _ _ _ _ _ _ qq284 qq285 (@Cash.Proof.aj ℝ qq7 qq286 qq287)
                                                       let qq289 := Cash.Proof.leaf ⟨0, 128, 0⟩ qq273
                                                       have qq290 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq286 qq287) qq289
                                                       have qq292 := @Cash.Proof.aLeaf ℝ qq7 qq72 (⟨0, 32768, 0⟩) (⟨0, 128, 0⟩) (⟨0, 32896, 0⟩) rfl
                                                       let qq293 := Cash.Proof.node qq264 qq286
                                                       let qq294 := Cash.Proof.leaf ⟨0, 32896, 0⟩ qq72
                                                       have qq295 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq264 qq286) qq292 (@Cash.Proof.aj ℝ qq7 qq293 qq294)
                                                       let qq296 := Cash.Proof.node qq267 qq289
                                                       have qq297 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq293 qq294) qq296
                                                       have qq298 := Cash.Proof.both _ _ _ _ _ _ _ qq295 (@Cash.Proof.aj ℝ qq7 qq267 qq289) qq297
                                                       let qq299 := Cash.Proof.node qq240 qq293
                                                       let qq300 := Cash.Proof.node qq294 qq236
                                                       have qq301 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq240 qq293) (@Cash.Proof.ajs ℝ qq7 qq236 qq294) (@Cash.Proof.aj ℝ qq7 qq299 qq300)
                                                       let qq302 := Cash.Proof.node qq299 qq300
                                                       have qq303 := Cash.Proof.left0 _ _ _ _ _ qq301 (@Cash.Proof.aj ℝ qq7 qq302 qq222)
                                                       have qq304 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 15788948767580796403200000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq296
                                                       let qq305 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 15788948767580796403200000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq296
                                                       have qq306 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq302 qq222) qq305
                                                       let qq308 : ℝ := Nat.cast qq2.N
                                                       let qq309 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq308 19 Cash.Proof.eps)
                                                       have qq310 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq309
                                                       let qq311 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq308 38 Cash.Proof.eps)
                                                       have qq312 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq311
                                                       have qq313 := Cash.Proof.preB qq308 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq314 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq313 rfl
                                                       let qq315 := Cash.Proof.pre (Cash.L.Lg qq309) 1 Cash.Proof.eps
                                                       have qq316 := @Cash.Proof.aLeaf ℝ qq7 qq315 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq317 := @Cash.Proof.cLeaf ℝ qq7 qq315 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let qq318 := Cash.Proof.pre (Cash.L.Lg qq311) 1 Cash.Proof.eps
                                                       let qq319 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq318
                                                       have qq320 := Cash.Proof.left1 _ _ _ _ _ qq317 (@Cash.Proof.azr ℝ qq7 qq319)
                                                       have qq321 := Cash.L.sqLinked _ _ _ _ _ _ qq310 qq312 qq314 qq316 qq320
                                                       have qq322 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨51199744, 0, 0⟩) (⟨51199744, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq318) (@Eq.refl Bool true)
                                                       have qq323 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨51199744, 0, 0⟩) (⟨0, 102399488, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq315) (@Eq.refl Bool true)
                                                       let qq324 := Cash.Proof.leaf ⟨51199744, 0, 0⟩ qq318
                                                       let qq325 := Cash.Proof.leaf ⟨0, 102399488, 0⟩ qq315
                                                       have qq326 := Cash.Proof.mulL _ _ _ _ _ _ qq322 qq323 (@Cash.Proof.aj ℝ qq7 qq324 qq325)
                                                       have qq327 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq321)) qq326
                                                       let qq328 := Cash.Proof.node qq294 qq325
                                                       have qq329 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq294 qq325) (@Cash.Proof.aj ℝ qq7 qq328 qq236)
                                                       let qq330 := Cash.Proof.node qq299 qq324
                                                       let qq331 := Cash.Proof.node qq328 qq236
                                                       have qq332 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq299 qq324) qq329 (@Cash.Proof.aj ℝ qq7 qq330 qq331)
                                                       let qq333 := Cash.Proof.node qq330 qq331
                                                       have qq334 := Cash.Proof.left0 _ _ _ _ _ qq332 (@Cash.Proof.aj ℝ qq7 qq333 qq222)
                                                       have qq335 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq333 qq222) qq305
                                                       have qq337 := @Cash.Proof.aLeaf ℝ qq7 qq271 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq338 := @Cash.Proof.cLeaf ℝ qq7 qq271 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let qq339 := Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps
                                                       let qq340 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq339
                                                       have qq341 := Cash.Proof.left0 _ _ _ _ _ qq338 (@Cash.Proof.azl ℝ qq7 qq340)
                                                       have qq342 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq32) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq30) qq155 qq337 qq341
                                                       have qq343 := @Cash.Proof.cLeaf ℝ qq7 qq339 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq344 := Cash.Proof.both _ _ _ _ _ _ _ qq338 qq343 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq345 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq271) rfl
                                                       have qq346 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq339) rfl
                                                       let qq347 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq339
                                                       have qq348 := Cash.Proof.mulL _ _ _ _ _ _ qq345 qq346 (@Cash.Proof.aj ℝ qq7 qq272 qq347)
                                                       have qq349 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq348 (Cash.L.negD _ _ 4 qq344 (Cash.L.packD _ _ qq342))
                                                       have qq350 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq272 qq347) Cash.Proof.Kind.eq qq349
                                                       have qq351 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq271) rfl
                                                       have qq352 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 128, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq339) rfl
                                                       let qq353 := Cash.Proof.leaf ⟨0, 128, 0⟩ qq271
                                                       let qq354 := Cash.Proof.leaf ⟨64, 0, 0⟩ qq339
                                                       have qq355 := Cash.Proof.mulL _ _ _ _ _ _ qq351 qq352 (@Cash.Proof.aj ℝ qq7 qq353 qq354)
                                                       let qq356 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq205 78 Cash.Proof.eps)
                                                       have qq357 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq356
                                                       let qq358 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq205 156 Cash.Proof.eps)
                                                       have qq359 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq358
                                                       have qq360 := Cash.Proof.preB qq205 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq361 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq360 rfl
                                                       let qq362 := Cash.Proof.pre (Cash.L.Lg qq356) 1 Cash.Proof.eps
                                                       have qq363 := @Cash.Proof.aLeaf ℝ qq7 qq362 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq364 := @Cash.Proof.cLeaf ℝ qq7 qq362 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let qq365 := Cash.Proof.pre (Cash.L.Lg qq358) 1 Cash.Proof.eps
                                                       let qq366 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq365
                                                       have qq367 := Cash.Proof.left1 _ _ _ _ _ qq364 (@Cash.Proof.azr ℝ qq7 qq366)
                                                       have qq368 := Cash.L.sqLinked _ _ _ _ _ _ qq357 qq359 qq361 qq363 qq367
                                                       have qq369 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨127999360000, 0, 0⟩) (⟨127999360000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq365) (@Eq.refl Bool true)
                                                       have qq370 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨127999360000, 0, 0⟩) (⟨0, 255998720000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq362) (@Eq.refl Bool true)
                                                       let qq371 := Cash.Proof.leaf ⟨127999360000, 0, 0⟩ qq365
                                                       let qq372 := Cash.Proof.leaf ⟨0, 255998720000, 0⟩ qq362
                                                       have qq373 := Cash.Proof.mulL _ _ _ _ _ _ qq369 qq370 (@Cash.Proof.aj ℝ qq7 qq371 qq372)
                                                       have qq374 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq368)) qq373
                                                       let qq379 : ℝ := Cash.Proof.pre (Nat.cast qq2.n) 1 Cash.Proof.eps
                                                       let qq380 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq379
                                                       have qq381 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq380
                                                       let qq383 := Cash.Proof.pre qq308 10000 Cash.Proof.eps
                                                       let qq384 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq383
                                                       let qq386 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq308 5000 Cash.Proof.eps)
                                                       let qq388 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq308 2500 Cash.Proof.eps)
                                                       let qq390 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq308 1250 Cash.Proof.eps)
                                                       let qq392 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq308 625 Cash.Proof.eps)
                                                       let qq394 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq308 624 Cash.Proof.eps)
                                                       let qq396 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq308 312 Cash.Proof.eps)
                                                       let qq398 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq308 156 Cash.Proof.eps)
                                                       let qq400 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq308 78 Cash.Proof.eps)
                                                       let qq402 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq308 39 Cash.Proof.eps)
                                                       let qq406 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq308 18 Cash.Proof.eps)
                                                       let qq408 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq308 9 Cash.Proof.eps)
                                                       let qq410 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq308 8 Cash.Proof.eps)
                                                       let qq412 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq308 4 Cash.Proof.eps)
                                                       let qq414 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq308 2 Cash.Proof.eps)
                                                       let qq416 := Cash.Proof.pre qq308 1 Cash.Proof.eps
                                                       let qq417 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq416
                                                       have qq418 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq417
                                                       let qq420 := Cash.Proof.pre qq205 10000 Cash.Proof.eps
                                                       let qq421 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq420
                                                       let qq425 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq205 1250 Cash.Proof.eps)
                                                       let qq427 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq205 625 Cash.Proof.eps)
                                                       let qq429 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq205 624 Cash.Proof.eps)
                                                       let qq431 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq205 312 Cash.Proof.eps)
                                                       let qq435 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq205 39 Cash.Proof.eps)
                                                       let qq437 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq205 38 Cash.Proof.eps)
                                                       let qq439 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq205 19 Cash.Proof.eps)
                                                       let qq441 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq205 18 Cash.Proof.eps)
                                                       let qq443 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq205 9 Cash.Proof.eps)
                                                       let qq445 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq205 8 Cash.Proof.eps)
                                                       let qq447 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq205 4 Cash.Proof.eps)
                                                       let qq449 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq205 2 Cash.Proof.eps)
                                                       let qq451 := Cash.Proof.pre qq205 1 Cash.Proof.eps
                                                       let qq452 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq451
                                                       have qq453 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq452
                                                       let qq455 := qq3.L
                                                       let qq456 := Cash.Proof.pre qq455 32 Cash.Proof.eps
                                                       let qq457 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq456
                                                       let qq459 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq455 16 Cash.Proof.eps)
                                                       let qq461 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq455 8 Cash.Proof.eps)
                                                       let qq463 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq455 4 Cash.Proof.eps)
                                                       let qq465 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq455 2 Cash.Proof.eps)
                                                       let qq467 := Cash.Proof.pre qq455 1 Cash.Proof.eps
                                                       let qq468 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq467
                                                       have qq469 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq468
                                                       have qq470 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                                       have qq471 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                                       have qq472 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                                       have qq473 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                       have qq474 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                                       have qq475 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq476 := Cash.L.assemble _ _ _ _ _ _ qq191 qq191 (@Cash.Proof.hpos ℝ qq7 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq7 (⟨2, 0, 0⟩) rfl) qq474 qq475
                                                       have qq477 := Cash.L.assemble _ _ _ _ _ _ qq476 qq191 (@Cash.Proof.hpos ℝ qq7 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq7 (⟨2, 0, 0⟩) rfl) qq472 qq473
                                                       have qq478 := Cash.L.assemble _ _ _ _ _ _ qq477 qq477 (@Cash.Proof.hpos ℝ qq7 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq7 (⟨8, 0, 0⟩) rfl) qq470 qq471
                                                       have qq479 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                                       have qq480 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                                       have qq481 := Cash.L.assemble _ _ _ _ _ _ qq478 qq479 (@Cash.Proof.hpos ℝ qq7 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq7 (⟨15625, 0, 0⟩) rfl) qq480 (@Cash.Proof.ajs ℝ _ _ _)
                                                       have qq482 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                                       have qq483 := Cash.Proof.left0 _ _ _ _ _ qq482 (@Cash.Proof.azl ℝ qq7 qq468)
                                                       have qq484 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                                       have qq485 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 0⟩) rfl)
                                                       have qq486 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq7 (⟨1000000, 0, 0⟩) rfl) qq484 qq485
                                                       have qq487 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                                       have qq488 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq7 1000000) qq487
                                                       have qq489 := @Cash.Proof.ajs ℝ qq7 qq468 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
                                                       have qq490 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq455) qq488 qq489
                                                       have qq491 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq490 (And.left (Dial.pay qq2))
                                                       have qq492 := @Cash.Proof.cLeaf ℝ qq7 qq467 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq493 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq468 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                         ⟨0, 1, 0⟩ qq467) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq482 qq492 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq494 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                                       have qq495 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ qq7 qq467) (@Eq.refl Bool true)
                                                       have qq496 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ qq467)
                                                       have qq497 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq494 qq495 qq496) (Cash.L.negD _ _ 5 qq493 (Cash.L.packD _ _ qq491))
                                                       have qq498 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq499 := @Cash.Proof.cLeaf ℝ qq7 qq467 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                                       have qq500 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ qq467) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                         ⟨1, 0, 999999⟩ qq467) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq498 qq499 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq501 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                                       have qq502 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq467) rfl
                                                       have qq503 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq468
                                                       have qq504 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ qq467) (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                         ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq468 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq468) qq501 qq502 qq503
                                                       have qq505 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq7 (⟨1000000, 0, 0⟩) rfl) qq504 (Cash.L.negD _ _ _ qq500 qq497)
                                                       have qq506 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                                       have qq507 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       let qq508 := Cash.Proof.pre (Cash.L.Lg qq468) 1 Cash.Proof.eps
                                                       let qq509 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq508
                                                       have qq510 := Cash.Proof.left1 _ _ _ _ _ qq507 (@Cash.Proof.azr ℝ qq7 qq509)
                                                       have qq511 := Cash.Proof.both _ _ _ _ _ _ _ qq510 qq506 (@Cash.Proof.azr ℝ qq7 qq509)
                                                       let qq512 := Cash.Proof.node (Cash.Proof.node qq509 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                         (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                       have qq514 := fun (qq466 : Cash.L.D qq468 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq469 qq481 qq483 qq511 _ _ _ _ qq466 qq486 qq505 (@Cash.L.topD ℝ qq7 qq512) (@Eq.refl Bool true)
                                                       have qq515 := Cash.Proof.preB qq455 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq516 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq515 rfl
                                                       have qq518 := fun (qq464 : Cash.L.D qq465 6) => Cash.L.Product.conflict _ _ _ qq516 _ _ _ (Cash.L.refute _ _ qq514) (Cash.L.refute _ _ qq514) qq464 (@Eq.refl Bool true)
                                                       have qq519 := Cash.Proof.preB qq455 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq520 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq519 rfl
                                                       have qq522 := fun (qq462 : Cash.L.D qq463 6) => Cash.L.Product.conflict _ _ _ qq520 _ _ _ (Cash.L.refute _ _ qq518) (Cash.L.refute _ _ qq518) qq462 (@Eq.refl Bool true)
                                                       have qq523 := Cash.Proof.preB qq455 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq524 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq523 rfl
                                                       have qq526 := fun (qq460 : Cash.L.D qq461 6) => Cash.L.Product.conflict _ _ _ qq524 _ _ _ (Cash.L.refute _ _ qq522) (Cash.L.refute _ _ qq522) qq460 (@Eq.refl Bool true)
                                                       have qq527 := Cash.Proof.preB qq455 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq528 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq527 rfl
                                                       have qq530 := fun (qq458 : Cash.L.D qq459 6) => Cash.L.Product.conflict _ _ _ qq528 _ _ _ (Cash.L.refute _ _ qq526) (Cash.L.refute _ _ qq526) qq458 (@Eq.refl Bool true)
                                                       have qq531 := Cash.Proof.preB qq455 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq532 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq531 rfl
                                                       have qq534 := fun (qq454 : Cash.L.D qq457 6) => Cash.L.Product.conflict _ _ _ qq532 _ _ _ (Cash.L.refute _ _ qq530) (Cash.L.refute _ _ qq530) qq454 (@Eq.refl Bool true)
                                                       have qq535 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq7 qq455)
                                                       have qq536 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq535 qq516) qq520
                                                       have qq537 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq536 qq524) qq528
                                                       have qq538 := @Cash.Proof.cLeaf ℝ qq7 qq456 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq539 := @Cash.Proof.normNeg ℝ _ (qq455 ^ 32 :) qq457 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq456) (Cash.Proof.powDouble _ _ _ _ qq537 qq532) qq538
                                                       have qq540 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq205) qq539 (@Cash.Proof.ajs ℝ _ qq452 _)
                                                       have qq541 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq540 (And.left (And.right (Dial.pay qq2)))
                                                       have qq542 := @Cash.Proof.cLeaf ℝ qq7 qq456 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq543 := @Cash.Proof.cLeaf ℝ qq7 qq451 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq544 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq456) qq452 qq457 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq451) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq542 qq543
                                                         (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq545 := @Cash.Proof.cLeaf ℝ qq7 qq451 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq546 := @Cash.Proof.both ℝ _ qq457 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq451) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq456) qq452 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq538 qq545
                                                         (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq547 := Cash.L.negD _ _ 6 qq546 (Cash.L.negD _ _ 5 qq544 (Cash.L.packD _ _ qq541))
                                                       have qq548 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq457
                                                       have qq549 := Cash.Proof.left0 _ _ _ _ _ qq542 (@Cash.Proof.azl ℝ qq7 qq452)
                                                       let qq550 := Cash.Proof.pre (Cash.L.Lg qq457) 1 Cash.Proof.eps
                                                       have qq551 := @Cash.Proof.cLeaf ℝ qq7 qq550 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       let qq552 := Cash.Proof.pre (Cash.L.Lg qq452) 1 Cash.Proof.eps
                                                       let qq553 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq552
                                                       have qq554 := Cash.Proof.left0 _ _ _ _ _ qq551 (@Cash.Proof.azl ℝ qq7 qq553)
                                                       have qq555 := @Cash.Proof.cLeaf ℝ qq7 qq550 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq556 := @Cash.Proof.cLeaf ℝ qq7 qq552 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq557 := Cash.Proof.both _ _ _ _ _ _ _ qq555 qq556 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       let qq558 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq550
                                                       let qq559 := Cash.Proof.node qq558 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq552)
                                                       have qq560 := Cash.L.negD _ _ _ qq557 (@Cash.L.topD ℝ qq7 qq559)
                                                       have qq562 := fun (qq450 : Cash.L.D qq452 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq453 qq548 qq549 qq554 _ _ 5 7 qq450 (Cash.L.refute _ _ qq534) qq547 qq560 (@Eq.refl Bool true)
                                                       have qq563 := Cash.Proof.preB qq205 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq564 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq563 rfl
                                                       have qq566 := fun (qq448 : Cash.L.D qq449 6) => Cash.L.Product.conflict _ _ _ qq564 _ _ _ (Cash.L.refute _ _ qq562) (Cash.L.refute _ _ qq562) qq448 (@Eq.refl Bool true)
                                                       have qq567 := Cash.Proof.preB qq205 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq568 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq567 rfl
                                                       have qq570 := fun (qq446 : Cash.L.D qq447 6) => Cash.L.Product.conflict _ _ _ qq568 _ _ _ (Cash.L.refute _ _ qq566) (Cash.L.refute _ _ qq566) qq446 (@Eq.refl Bool true)
                                                       have qq571 := Cash.Proof.preB qq205 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq572 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq571 rfl
                                                       have qq574 := fun (qq444 : Cash.L.D qq445 6) => Cash.L.Product.conflict _ _ _ qq572 _ _ _ (Cash.L.refute _ _ qq570) (Cash.L.refute _ _ qq570) qq444 (@Eq.refl Bool true)
                                                       have qq575 := Cash.Proof.preB qq205 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq576 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq575 rfl
                                                       have qq578 := fun (qq442 : Cash.L.D qq443 6) => Cash.L.Product.conflict _ _ _ qq576 _ _ _ (Cash.L.refute _ _ qq574) (Cash.L.refute _ _ qq562) qq442 (@Eq.refl Bool true)
                                                       have qq579 := Cash.Proof.preB qq205 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq580 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq579 rfl
                                                       have qq582 := fun (qq440 : Cash.L.D qq441 6) => Cash.L.Product.conflict _ _ _ qq580 _ _ _ (Cash.L.refute _ _ qq578) (Cash.L.refute _ _ qq578) qq440 (@Eq.refl Bool true)
                                                       have qq583 := Cash.Proof.preB qq205 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq584 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq583 rfl
                                                       have qq586 := fun (qq438 : Cash.L.D qq439 6) => Cash.L.Product.conflict _ _ _ qq584 _ _ _ (Cash.L.refute _ _ qq582) (Cash.L.refute _ _ qq562) qq438 (@Eq.refl Bool true)
                                                       have qq587 := Cash.Proof.preB qq205 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq588 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq587 rfl
                                                       have qq590 := fun (qq436 : Cash.L.D qq437 6) => Cash.L.Product.conflict _ _ _ qq588 _ _ _ (Cash.L.refute _ _ qq586) (Cash.L.refute _ _ qq586) qq436 (@Eq.refl Bool true)
                                                       have qq591 := Cash.Proof.preB qq205 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq592 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq591 rfl
                                                       have qq594 := fun (qq434 : Cash.L.D qq435 6) => Cash.L.Product.conflict _ _ _ qq592 _ _ _ (Cash.L.refute _ _ qq590) (Cash.L.refute _ _ qq562) qq434 (@Eq.refl Bool true)
                                                       have qq595 := Cash.Proof.preB qq205 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq596 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq595 rfl
                                                       have qq598 := fun (qq433 : Cash.L.D qq356 6) => Cash.L.Product.conflict _ _ _ qq596 _ _ _ (Cash.L.refute _ _ qq594) (Cash.L.refute _ _ qq594) qq433 (@Eq.refl Bool true)
                                                       have qq600 := fun (qq432 : Cash.L.D qq358 6) => Cash.L.Product.conflict _ _ _ qq361 _ _ _ (Cash.L.refute _ _ qq598) (Cash.L.refute _ _ qq598) qq432 rfl
                                                       have qq601 := Cash.Proof.preB qq205 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq602 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq601 rfl
                                                       have qq604 := fun (qq430 : Cash.L.D qq431 6) => Cash.L.Product.conflict _ _ _ qq602 _ _ _ (Cash.L.refute _ _ qq600) (Cash.L.refute _ _ qq600) qq430 (@Eq.refl Bool true)
                                                       have qq605 := Cash.Proof.preB qq205 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq606 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq605 rfl
                                                       have qq608 := fun (qq428 : Cash.L.D qq429 6) => Cash.L.Product.conflict _ _ _ qq606 _ _ _ (Cash.L.refute _ _ qq604) (Cash.L.refute _ _ qq604) qq428 (@Eq.refl Bool true)
                                                       have qq609 := Cash.Proof.preB qq205 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq610 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq609 rfl
                                                       have qq612 := fun (qq426 : Cash.L.D qq427 6) => Cash.L.Product.conflict _ _ _ qq610 _ _ _ (Cash.L.refute _ _ qq608) (Cash.L.refute _ _ qq562) qq426 (@Eq.refl Bool true)
                                                       have qq613 := Cash.Proof.preB qq205 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq614 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq613 rfl
                                                       have qq616 := fun (qq424 : Cash.L.D qq425 6) => Cash.L.Product.conflict _ _ _ qq614 _ _ _ (Cash.L.refute _ _ qq612) (Cash.L.refute _ _ qq612) qq424 (@Eq.refl Bool true)
                                                       have qq617 := Cash.Proof.preB qq205 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq618 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq617 rfl
                                                       have qq620 := fun (qq423 : Cash.L.D qq206 6) => Cash.L.Product.conflict _ _ _ qq618 _ _ _ (Cash.L.refute _ _ qq616) (Cash.L.refute _ _ qq616) qq423 (@Eq.refl Bool true)
                                                       have qq622 := fun (qq422 : Cash.L.D qq208 6) => Cash.L.Product.conflict _ _ _ qq211 _ _ _ (Cash.L.refute _ _ qq620) (Cash.L.refute _ _ qq620) qq422 rfl
                                                       have qq623 := Cash.Proof.preB qq205 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq624 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq623 rfl
                                                       have qq626 := fun (qq419 : Cash.L.D qq421 6) => Cash.L.Product.conflict _ _ _ qq624 _ _ _ (Cash.L.refute _ _ qq622) (Cash.L.refute _ _ qq622) qq419 (@Eq.refl Bool true)
                                                       have qq627 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq7 qq205)
                                                       have qq628 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq627 qq564) qq568
                                                       have qq629 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq628 qq572) (@Cash.Proof.normAtom ℝ qq7 qq205) qq576
                                                       have qq630 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq629 qq580) (@Cash.Proof.normAtom ℝ qq7 qq205) qq584
                                                       have qq631 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq630 qq588) (@Cash.Proof.normAtom ℝ qq7 qq205) qq592
                                                       have qq632 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq631 qq596) qq361
                                                       have qq633 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq632 qq602) qq606
                                                       have qq634 := Cash.Proof.powSucc _ _ _ _ _ qq633 (@Cash.Proof.normAtom ℝ qq7 qq205) qq610
                                                       have qq635 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq634 qq614) qq618
                                                       have qq636 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq635 qq211) qq624
                                                       have qq637 := @Cash.Proof.cLeaf ℝ qq7 qq420 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq638 := @Cash.Proof.normNeg ℝ _ (qq205 ^ 10000 :) qq421 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq420) qq636 qq637
                                                       have qq639 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq308) qq638 (@Cash.Proof.ajs ℝ _ qq417 _)
                                                       have qq640 := And.left (And.right (And.right (And.right (Dial.pay qq2))))
                                                       have qq641 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq639 qq640
                                                       have qq642 := @Cash.Proof.cLeaf ℝ qq7 qq420 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq643 := @Cash.Proof.cLeaf ℝ qq7 qq416 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq644 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq420) qq417 qq421 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq416) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq642 qq643
                                                         (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq645 := @Cash.Proof.cLeaf ℝ qq7 qq416 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq646 := @Cash.Proof.both ℝ _ qq421 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq416) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq420) qq417 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq637 qq645
                                                         (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq647 := Cash.L.negD _ _ 6 qq646 (Cash.L.negD _ _ 5 qq644 (Cash.L.packD _ _ qq641))
                                                       have qq648 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq421
                                                       have qq649 := Cash.Proof.left0 _ _ _ _ _ qq642 (@Cash.Proof.azl ℝ qq7 qq417)
                                                       let qq650 := Cash.Proof.pre (Cash.L.Lg qq421) 1 Cash.Proof.eps
                                                       have qq651 := @Cash.Proof.cLeaf ℝ qq7 qq650 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       let qq652 := Cash.Proof.pre (Cash.L.Lg qq417) 1 Cash.Proof.eps
                                                       let qq653 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq652
                                                       have qq654 := Cash.Proof.left1 _ _ _ _ _ qq651 (@Cash.Proof.azr ℝ qq7 qq653)
                                                       let qq655 := Cash.Proof.node qq653 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq650)
                                                       have qq657 := fun (qq415 : Cash.L.D qq417 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq418 qq648 qq649 qq654 _ _ 5 _ qq415 (Cash.L.refute _ _ qq626) qq647 (@Cash.L.topD ℝ qq7 qq655)
                                                         (@Eq.refl Bool true)
                                                       have qq658 := Cash.Proof.preB qq308 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq659 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq658 rfl
                                                       have qq661 := fun (qq413 : Cash.L.D qq414 6) => Cash.L.Product.conflict _ _ _ qq659 _ _ _ (Cash.L.refute _ _ qq657) (Cash.L.refute _ _ qq657) qq413 (@Eq.refl Bool true)
                                                       have qq662 := Cash.Proof.preB qq308 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq663 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq662 rfl
                                                       have qq665 := fun (qq411 : Cash.L.D qq412 6) => Cash.L.Product.conflict _ _ _ qq663 _ _ _ (Cash.L.refute _ _ qq661) (Cash.L.refute _ _ qq661) qq411 (@Eq.refl Bool true)
                                                       have qq666 := Cash.Proof.preB qq308 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq667 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq666 rfl
                                                       have qq669 := fun (qq409 : Cash.L.D qq410 6) => Cash.L.Product.conflict _ _ _ qq667 _ _ _ (Cash.L.refute _ _ qq665) (Cash.L.refute _ _ qq665) qq409 (@Eq.refl Bool true)
                                                       have qq670 := Cash.Proof.preB qq308 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq671 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq670 rfl
                                                       have qq673 := fun (qq407 : Cash.L.D qq408 6) => Cash.L.Product.conflict _ _ _ qq671 _ _ _ (Cash.L.refute _ _ qq669) (Cash.L.refute _ _ qq657) qq407 (@Eq.refl Bool true)
                                                       have qq674 := Cash.Proof.preB qq308 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq675 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq674 rfl
                                                       have qq677 := fun (qq405 : Cash.L.D qq406 6) => Cash.L.Product.conflict _ _ _ qq675 _ _ _ (Cash.L.refute _ _ qq673) (Cash.L.refute _ _ qq673) qq405 (@Eq.refl Bool true)
                                                       have qq678 := Cash.Proof.preB qq308 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq679 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq678 rfl
                                                       have qq681 := fun (qq404 : Cash.L.D qq309 6) => Cash.L.Product.conflict _ _ _ qq679 _ _ _ (Cash.L.refute _ _ qq677) (Cash.L.refute _ _ qq657) qq404 (@Eq.refl Bool true)
                                                       have qq683 := fun (qq403 : Cash.L.D qq311 6) => Cash.L.Product.conflict _ _ _ qq314 _ _ _ (Cash.L.refute _ _ qq681) (Cash.L.refute _ _ qq681) qq403 rfl
                                                       have qq684 := Cash.Proof.preB qq308 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq685 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq684 rfl
                                                       have qq687 := fun (qq401 : Cash.L.D qq402 6) => Cash.L.Product.conflict _ _ _ qq685 _ _ _ (Cash.L.refute _ _ qq683) (Cash.L.refute _ _ qq657) qq401 (@Eq.refl Bool true)
                                                       have qq688 := Cash.Proof.preB qq308 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq689 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq688 rfl
                                                       have qq691 := fun (qq399 : Cash.L.D qq400 6) => Cash.L.Product.conflict _ _ _ qq689 _ _ _ (Cash.L.refute _ _ qq687) (Cash.L.refute _ _ qq687) qq399 (@Eq.refl Bool true)
                                                       have qq692 := Cash.Proof.preB qq308 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq693 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq692 rfl
                                                       have qq695 := fun (qq397 : Cash.L.D qq398 6) => Cash.L.Product.conflict _ _ _ qq693 _ _ _ (Cash.L.refute _ _ qq691) (Cash.L.refute _ _ qq691) qq397 (@Eq.refl Bool true)
                                                       have qq696 := Cash.Proof.preB qq308 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq697 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq696 rfl
                                                       have qq699 := fun (qq395 : Cash.L.D qq396 6) => Cash.L.Product.conflict _ _ _ qq697 _ _ _ (Cash.L.refute _ _ qq695) (Cash.L.refute _ _ qq695) qq395 (@Eq.refl Bool true)
                                                       have qq700 := Cash.Proof.preB qq308 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq701 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq700 rfl
                                                       have qq703 := fun (qq393 : Cash.L.D qq394 6) => Cash.L.Product.conflict _ _ _ qq701 _ _ _ (Cash.L.refute _ _ qq699) (Cash.L.refute _ _ qq699) qq393 (@Eq.refl Bool true)
                                                       have qq704 := Cash.Proof.preB qq308 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq705 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq704 rfl
                                                       have qq707 := fun (qq391 : Cash.L.D qq392 6) => Cash.L.Product.conflict _ _ _ qq705 _ _ _ (Cash.L.refute _ _ qq703) (Cash.L.refute _ _ qq657) qq391 (@Eq.refl Bool true)
                                                       have qq708 := Cash.Proof.preB qq308 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq709 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq708 rfl
                                                       have qq711 := fun (qq389 : Cash.L.D qq390 6) => Cash.L.Product.conflict _ _ _ qq709 _ _ _ (Cash.L.refute _ _ qq707) (Cash.L.refute _ _ qq707) qq389 (@Eq.refl Bool true)
                                                       have qq712 := Cash.Proof.preB qq308 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq713 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq712 rfl
                                                       have qq715 := fun (qq387 : Cash.L.D qq388 6) => Cash.L.Product.conflict _ _ _ qq713 _ _ _ (Cash.L.refute _ _ qq711) (Cash.L.refute _ _ qq711) qq387 (@Eq.refl Bool true)
                                                       have qq716 := Cash.Proof.preB qq308 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq717 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq716 rfl
                                                       have qq719 := fun (qq385 : Cash.L.D qq386 6) => Cash.L.Product.conflict _ _ _ qq717 _ _ _ (Cash.L.refute _ _ qq715) (Cash.L.refute _ _ qq715) qq385 (@Eq.refl Bool true)
                                                       have qq720 := Cash.Proof.preB qq308 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                       have qq721 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq720 rfl
                                                       have qq723 := fun (qq382 : Cash.L.D qq384 6) => Cash.L.Product.conflict _ _ _ qq721 _ _ _ (Cash.L.refute _ _ qq719) (Cash.L.refute _ _ qq719) qq382 (@Eq.refl Bool true)
                                                       have qq724 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq7 qq308)
                                                       have qq725 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq724 qq659) qq663
                                                       have qq726 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq725 qq667) (@Cash.Proof.normAtom ℝ qq7 qq308) qq671
                                                       have qq727 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq726 qq675) (@Cash.Proof.normAtom ℝ qq7 qq308) qq679
                                                       have qq728 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq727 qq314) (@Cash.Proof.normAtom ℝ qq7 qq308) qq685
                                                       have qq729 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq728 qq689) qq693
                                                       have qq730 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq729 qq697) qq701
                                                       have qq731 := Cash.Proof.powSucc _ _ _ _ _ qq730 (@Cash.Proof.normAtom ℝ qq7 qq308) qq705
                                                       have qq732 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq731 qq709) qq713
                                                       have qq733 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq732 qq717) qq721
                                                       have qq734 := @Cash.Proof.cLeaf ℝ qq7 qq383 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq735 := @Cash.Proof.normNeg ℝ _ (qq308 ^ 10000 :) qq384 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq383) qq733 qq734
                                                       have qq736 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq735 (@Cash.Proof.ajs ℝ _ qq380 _)
                                                       have qq737 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq736 (And.left qq177)
                                                       have qq738 := @Cash.Proof.cLeaf ℝ qq7 qq383 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq739 := @Cash.Proof.cLeaf ℝ qq7 qq379 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq740 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq383) qq380 qq384 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq379) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq738 qq739
                                                         (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq741 := @Cash.Proof.cLeaf ℝ qq7 qq379 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq742 := @Cash.Proof.both ℝ _ qq384 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq379) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq383) qq380 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq734 qq741
                                                         (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq743 := Cash.L.negD _ _ 6 qq742 (Cash.L.negD _ _ 5 qq740 (Cash.L.packD _ _ qq737))
                                                       have qq744 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq384
                                                       have qq745 := Cash.Proof.left0 _ _ _ _ _ qq738 (@Cash.Proof.azl ℝ qq7 qq380)
                                                       let qq746 := Cash.Proof.pre (Cash.L.Lg qq384) 1 Cash.Proof.eps
                                                       have qq747 := @Cash.Proof.cLeaf ℝ qq7 qq746 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       let qq748 := Cash.Proof.pre (Cash.L.Lg qq380) 1 Cash.Proof.eps
                                                       let qq749 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq748
                                                       have qq750 := Cash.Proof.left0 _ _ _ _ _ qq747 (@Cash.Proof.azl ℝ qq7 qq749)
                                                       have qq751 := @Cash.Proof.cLeaf ℝ qq7 qq746 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq752 := @Cash.Proof.cLeaf ℝ qq7 qq748 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq753 := Cash.Proof.both _ _ _ _ _ _ _ qq751 qq752 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       let qq754 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq746
                                                       let qq755 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq748
                                                       let qq756 := Cash.Proof.node qq754 qq755
                                                       have qq757 := Cash.L.negD _ _ _ qq753 (@Cash.L.topD ℝ qq7 qq756)
                                                       have qq759 := fun (qq378 : Cash.L.D qq380 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq381 qq744 qq745 qq750 _ _ 5 7 qq378 (Cash.L.refute _ _ qq723) qq743 qq757 (@Eq.refl Bool true)
                                                       have qq760 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq5 _ qq13 _ _ (@Cash.Proof.normAtom ℝ qq7 qq5) (@Cash.Proof.normNeg ℝ _ _ qq380 _
                                                         (@Cash.Proof.normAtom ℝ _ _) qq739) (@Cash.Proof.ajs ℝ _ qq13 _)) (And.left (And.right qq177))
                                                       have qq761 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ qq13 qq380 _ _ _ _ qq741 qq180 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) (Cash.L.packD _ _ qq760)
                                                       have qq762 := @Cash.Proof.cLeaf ℝ qq7 qq12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq763 := @Cash.Proof.left1 ℝ _ qq380 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12) qq13 Cash.Proof.z qq380 qq762 (@Cash.Proof.azr ℝ qq7 qq380)
                                                       have qq764 := Cash.Proof.left1 _ _ _ _ _ qq185 (@Cash.Proof.azr ℝ qq7 qq749)
                                                       let qq765 := Cash.Proof.node qq749 qq15
                                                       have qq767 := fun (qq377 : Cash.L.D qq13 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq381 (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq13) qq763 qq764 _ _ 6 _
                                                         (Cash.L.refute _ _ qq759) qq377 qq761 (@Cash.L.topD ℝ qq7 qq765) (@Eq.refl Bool true)
                                                       have qq769 := fun (qq376 : Cash.L.D qq67 6) => Cash.L.Product.conflict _ _ _ qq60 _ _ _ (Cash.L.refute _ _ qq767) (Cash.L.refute _ _ qq767) qq376 rfl
                                                       have qq773 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq72) rfl
                                                       have qq774 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000, 0, 0⟩) (⟨0, 100000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq70) (@Eq.refl Bool true)
                                                       let qq775 := Cash.Proof.leaf ⟨100000, 0, 0⟩ qq72
                                                       let qq776 := Cash.Proof.leaf ⟨0, 100000, 0⟩ qq70
                                                       have qq777 := Cash.Proof.mulL _ _ _ _ _ _ qq773 qq774 (@Cash.Proof.aj ℝ qq7 qq775 qq776)
                                                       let qq780 := Cash.Proof.node qq371 qq775
                                                       let qq781 := Cash.Proof.node qq354 qq780
                                                       have qq782 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq354 qq780) (@Cash.Proof.aj ℝ qq7 qq353 qq781)
                                                       let qq783 := Cash.Proof.node qq353 qq781
                                                       have qq784 := Cash.Proof.right0 _ _ _ _ _ qq782 (@Cash.Proof.aj ℝ qq7 qq783 qq776)
                                                       have qq785 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq783 qq776) qq372
                                                       let qq788 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq315
                                                       let qq789 := Cash.Proof.pre (Cash.L.Lg qq406) 1 Cash.Proof.eps
                                                       let qq790 := Cash.Proof.node (Cash.Proof.node qq788 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq789)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq652)
                                                       have qq791 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq406
                                                       let qq792 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq789
                                                       have qq793 := @Cash.Proof.cLeaf ℝ qq7 qq652 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq794 := @Cash.Proof.cLeaf ℝ qq7 qq789 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq795 := @Cash.Proof.left1 ℝ _ qq788 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq789) qq792 Cash.Proof.z qq788 qq794 (@Cash.Proof.azr ℝ qq7 qq788)
                                                       have qq796 := Cash.Proof.both _ _ _ _ _ _ _ qq795 qq793 (@Cash.Proof.azr ℝ qq7 qq788)
                                                       have qq797 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq791 qq418 qq310 qq679 (@Cash.Proof.aj ℝ qq7 qq792 qq653) qq796
                                                       have qq798 := @Cash.L.weaken ℝ _ qq309 1 3 rfl (Cash.L.refute _ _ qq681)
                                                       have qq799 := fun (qq787 : Cash.L.D qq790 3) => Cash.L.orClash _ _ _ _ qq797 qq798 qq787
                                                       have qq800 := @Cash.L.unpackD ℝ qq7 qq790 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq799)
                                                       have qq801 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨102399488, 0, 0⟩) (⟨0, 102399488, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq652) rfl
                                                       have qq802 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨102399488, 0, 0⟩) (⟨102399488, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq315) rfl
                                                       have qq803 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨102399488, 0, 0⟩) (⟨0, 102399488, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq789) (@Eq.refl Bool true)
                                                       let qq804 := Cash.Proof.leaf ⟨102399488, 0, 0⟩ qq315
                                                       let qq805 := Cash.Proof.leaf ⟨0, 102399488, 0⟩ qq789
                                                       have qq806 := Cash.Proof.mulL _ _ _ _ _ _ qq802 qq803 (@Cash.Proof.aj ℝ qq7 qq804 qq805)
                                                       let qq807 := Cash.Proof.leaf ⟨0, 102399488, 0⟩ qq652
                                                       have qq808 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq804 qq805) qq807
                                                       have qq809 := Cash.Proof.heqMul _ _ _ qq800 (Cash.Proof.mulL _ _ _ _ _ _ qq806 qq801 qq808)
                                                       have qq810 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq400
                                                       have qq811 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq398
                                                       let qq812 := Cash.Proof.pre (Cash.L.Lg qq400) 1 Cash.Proof.eps
                                                       have qq813 := @Cash.Proof.aLeaf ℝ qq7 qq812 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq814 := @Cash.Proof.cLeaf ℝ qq7 qq812 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let qq815 := Cash.Proof.pre (Cash.L.Lg qq398) 1 Cash.Proof.eps
                                                       let qq816 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq815
                                                       have qq817 := Cash.Proof.left1 _ _ _ _ _ qq814 (@Cash.Proof.azr ℝ qq7 qq816)
                                                       have qq818 := Cash.L.sqLinked _ _ _ _ _ _ qq810 qq811 qq693 qq813 qq817
                                                       have qq819 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12799936, 0, 0⟩) (⟨12799936, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq815) (@Eq.refl Bool true)
                                                       have qq820 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨12799936, 0, 0⟩) (⟨0, 25599872, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq812) (@Eq.refl Bool true)
                                                       let qq821 := Cash.Proof.leaf ⟨12799936, 0, 0⟩ qq815
                                                       let qq822 := Cash.Proof.leaf ⟨0, 25599872, 0⟩ qq812
                                                       have qq823 := Cash.Proof.mulL _ _ _ _ _ _ qq819 qq820 (@Cash.Proof.aj ℝ qq7 qq821 qq822)
                                                       have qq824 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq818)) qq823
                                                       have qq825 := Cash.Proof.hadd _ _ _ _ _ qq809 qq824 (@Cash.Proof.both ℝ _ _ qq807 qq821 qq822 _ _ _ (@Cash.Proof.left0 ℝ _ qq804 qq805 qq821 _ _ (@Cash.Proof.aj ℝ _ qq804 qq821)
                                                         (@Cash.Proof.aj ℝ _ _ qq805)) (@Cash.Proof.ajs ℝ _ qq807 qq822) (@Cash.Proof.aj ℝ _ _ _))
                                                       let qq826 := Cash.Proof.pre (Cash.L.Lg qq50) 1 Cash.Proof.eps
                                                       have qq827 := @Cash.Proof.aLeaf ℝ qq7 qq826 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq828 := @Cash.Proof.cLeaf ℝ qq7 qq826 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let qq829 := Cash.Proof.pre (Cash.L.Lg qq48) 1 Cash.Proof.eps
                                                       let qq830 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq829
                                                       have qq831 := Cash.Proof.left1 _ _ _ _ _ qq828 (@Cash.Proof.azr ℝ qq7 qq830)
                                                       have qq832 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq50) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq48) qq132 qq827 qq831
                                                       have qq833 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq829) (@Eq.refl Bool true)
                                                       have qq834 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4096, 0, 0⟩) (⟨0, 8192, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq826) (@Eq.refl Bool true)
                                                       let qq835 := Cash.Proof.leaf ⟨4096, 0, 0⟩ qq829
                                                       let qq836 := Cash.Proof.leaf ⟨0, 8192, 0⟩ qq826
                                                       have qq837 := Cash.Proof.mulL _ _ _ _ _ _ qq833 qq834 (@Cash.Proof.aj ℝ qq7 qq835 qq836)
                                                       have qq838 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq832)) qq837
                                                       let qq839 := Cash.Proof.node qq804 qq821
                                                       let qq840 := Cash.Proof.node qq839 qq835
                                                       have qq841 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq839 qq835) (@Cash.Proof.aj ℝ qq7 qq840 qq805)
                                                       let qq842 := Cash.Proof.node qq840 qq805
                                                       let qq843 := Cash.Proof.node qq822 qq807
                                                       have qq844 := Cash.Proof.left0 _ _ _ _ _ qq841 (@Cash.Proof.aj ℝ qq7 qq842 qq843)
                                                       have qq845 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq842 qq843) qq836
                                                       have qq846 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq825 qq838 (Cash.Proof.right0 _ _ _ _ _ qq844 qq845)
                                                       have qq847 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq408
                                                       let qq848 := Cash.Proof.pre (Cash.L.Lg qq408) 1 Cash.Proof.eps
                                                       have qq849 := @Cash.Proof.aLeaf ℝ qq7 qq848 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq850 := @Cash.Proof.cLeaf ℝ qq7 qq848 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq851 := @Cash.Proof.left1 ℝ _ qq792 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq848) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq848) Cash.Proof.z qq792 qq850 (@Cash.Proof.azr ℝ qq7 qq792)
                                                       have qq852 := Cash.L.sqLinked _ _ _ _ _ _ qq847 qq791 qq675 qq849 qq851
                                                       have qq853 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨102399488, 0, 0⟩) (⟨102399488, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq789) rfl
                                                       have qq854 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨102399488, 0, 0⟩) (⟨0, 204798976, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq848) (@Eq.refl Bool true)
                                                       let qq855 := Cash.Proof.leaf ⟨0, 204798976, 0⟩ qq848
                                                       have qq856 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨102399488, 0, 0⟩ qq789) qq855
                                                       have qq857 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq852)) (Cash.Proof.mulL _ _ _ _ _ _ qq853 qq854 qq856)
                                                       let qq859 := Cash.Proof.pre (Cash.L.Lg qq42) 1 Cash.Proof.eps
                                                       let qq860 := Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps
                                                       let qq861 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq860
                                                       let qq862 := Cash.Proof.node (Cash.Proof.node qq73 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq859)) qq861
                                                       have qq863 := @Cash.Proof.cLeaf ℝ qq7 qq860 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       let qq864 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq859
                                                       have qq865 := Cash.Proof.left0 _ _ _ _ _ qq253 (@Cash.Proof.azl ℝ qq7 qq864)
                                                       have qq866 := Cash.Proof.both _ _ _ _ _ _ _ qq865 qq863 (@Cash.Proof.azr ℝ qq7 qq864)
                                                       have qq867 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq44) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq58)
                                                         (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq42) qq139 (@Cash.Proof.ajs ℝ qq7 qq861 qq73) qq866
                                                       have qq869 := @Cash.Proof.cLeaf ℝ qq7 qq860 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq870 := @Cash.Proof.cLeaf ℝ qq7 qq72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq871 := @Cash.Proof.cLeaf ℝ qq7 qq859 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq872 := Cash.Proof.both _ _ _ _ _ _ _ qq870 qq871 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq873 := Cash.Proof.both _ _ _ _ _ _ _ qq872 qq869 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq877 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq860) (@Eq.refl Bool true)
                                                       have qq878 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq72) rfl
                                                       have qq879 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq859) rfl
                                                       have qq880 := Cash.Proof.mulL _ _ _ _ _ _ qq878 qq879 (@Cash.Proof.aj ℝ _ _ _)
                                                       let qq881 := Cash.Proof.leaf ⟨0, 1024, 0⟩ qq72
                                                       let qq882 := Cash.Proof.leaf ⟨1024, 0, 0⟩ qq859
                                                       let qq883 := Cash.Proof.leaf ⟨0, 1024, 0⟩ qq860
                                                       have qq884 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq881 qq882) qq883
                                                       have qq887 := @Cash.Proof.cLeaf ℝ qq7 qq789 (⟨0, 102399488, 0⟩) (⟨102399488, 0, 0⟩) rfl
                                                       have qq888 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨102399488, 0, 0⟩ qq789) qq882 qq805 Cash.Proof.z qq882 qq887 (@Cash.Proof.azl ℝ qq7 qq882)
                                                       have qq889 := Cash.Proof.left1 _ _ _ _ _ qq888 (@Cash.Proof.aj ℝ qq7 qq840 qq882)
                                                       let qq890 := Cash.Proof.node qq840 qq882
                                                       have qq891 := Cash.Proof.right1 _ _ _ _ _ qq889 (@Cash.Proof.aj ℝ qq7 qq881 qq890)
                                                       let qq892 := Cash.Proof.node qq881 qq890
                                                       have qq893 := Cash.Proof.left0 _ _ _ _ _ qq891 (@Cash.Proof.aj ℝ qq7 qq892 qq843)
                                                       let qq894 := Cash.Proof.node qq883 qq836
                                                       have qq895 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq836 qq883) (@Cash.Proof.aj ℝ qq7 qq894 qq855)
                                                       have qq896 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq892 qq843) (Cash.Proof.node qq894 qq855)
                                                       have qq898 := @Cash.Proof.aLeaf ℝ qq7 qq72 (⟨100000, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨98976, 0, 0⟩) rfl
                                                       let qq899 := Cash.Proof.leaf ⟨98976, 0, 0⟩ qq72
                                                       have qq900 := Cash.Proof.left1 _ _ _ _ _ qq898 (@Cash.Proof.aj ℝ qq7 qq371 qq899)
                                                       let qq901 := Cash.Proof.node qq371 qq899
                                                       have qq902 := Cash.Proof.left1 _ _ _ _ _ qq900 (@Cash.Proof.aj ℝ qq7 qq354 qq901)
                                                       let qq903 := Cash.Proof.node qq354 qq901
                                                       have qq904 := Cash.Proof.right0 _ _ _ _ _ qq902 (@Cash.Proof.aj ℝ qq7 qq903 qq890)
                                                       let qq905 := Cash.Proof.node qq903 qq890
                                                       have qq906 := Cash.Proof.right0 _ _ _ _ _ qq904 (@Cash.Proof.aj ℝ qq7 qq905 qq843)
                                                       let qq907 := Cash.Proof.node qq905 qq843
                                                       have qq908 := Cash.Proof.left1 _ _ _ _ _ qq906 (@Cash.Proof.aj ℝ qq7 qq353 qq907)
                                                       let qq909 := Cash.Proof.node qq855 qq776
                                                       have qq910 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq776 qq855) (@Cash.Proof.aj ℝ qq7 qq894 qq909)
                                                       let qq911 := Cash.Proof.node qq353 qq907
                                                       let qq912 := Cash.Proof.node qq894 qq909
                                                       have qq913 := Cash.Proof.both _ _ _ _ _ _ _ qq908 qq910 (@Cash.Proof.aj ℝ qq7 qq911 qq912)
                                                       have qq914 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq911 qq912) qq372
                                                       let qq916 := Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps
                                                       have qq917 := @Cash.Proof.aLeaf ℝ qq7 qq916 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq918 := @Cash.Proof.cLeaf ℝ qq7 qq916 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq919 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq226)
                                                       have qq920 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq24) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq22) qq165 qq917
                                                         (Cash.Proof.left1 _ _ _ _ _ qq918 qq919)
                                                       have qq921 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq226) rfl
                                                       have qq922 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq916) (@Eq.refl Bool true)
                                                       let qq923 := Cash.Proof.leaf ⟨8, 0, 0⟩ qq226
                                                       let qq924 := Cash.Proof.leaf ⟨0, 16, 0⟩ qq916
                                                       have qq925 := Cash.Proof.mulL _ _ _ _ _ _ qq921 qq922 (@Cash.Proof.aj ℝ qq7 qq923 qq924)
                                                       have qq926 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq920)) qq925
                                                       have qq927 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq427
                                                       have qq928 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq425
                                                       let qq929 := Cash.Proof.pre (Cash.L.Lg qq427) 1 Cash.Proof.eps
                                                       have qq930 := @Cash.Proof.aLeaf ℝ qq7 qq929 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq931 := @Cash.Proof.cLeaf ℝ qq7 qq929 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let qq932 := Cash.Proof.pre (Cash.L.Lg qq425) 1 Cash.Proof.eps
                                                       let qq933 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq932
                                                       have qq934 := Cash.Proof.left1 _ _ _ _ _ qq931 (@Cash.Proof.azr ℝ qq7 qq933)
                                                       have qq935 := Cash.L.sqLinked _ _ _ _ _ _ qq927 qq928 qq614 qq930 qq934
                                                       have qq936 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨15999920000, 0, 0⟩) (⟨15999920000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq932) (@Eq.refl Bool true)
                                                       have qq937 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨15999920000, 0, 0⟩) (⟨0, 31999840000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq929) (@Eq.refl Bool true)
                                                       let qq938 := Cash.Proof.leaf ⟨15999920000, 0, 0⟩ qq932
                                                       let qq939 := Cash.Proof.leaf ⟨0, 31999840000, 0⟩ qq929
                                                       have qq940 := Cash.Proof.mulL _ _ _ _ _ _ qq936 qq937 (@Cash.Proof.aj ℝ qq7 qq938 qq939)
                                                       have qq941 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq935)) qq940
                                                       have qq942 := Cash.Proof.hadd _ _ _ _ _ qq926 qq941 (@Cash.Proof.both ℝ _ qq923 qq924 qq938 qq939 _ _ _ (@Cash.Proof.aj ℝ _ qq923 qq938) (@Cash.Proof.aj ℝ _ qq924 qq939)
                                                         (@Cash.Proof.aj ℝ _ _ _))
                                                       have qq943 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq402
                                                       let qq944 := Cash.Proof.pre (Cash.L.Lg qq402) 1 Cash.Proof.eps
                                                       have qq945 := @Cash.Proof.aLeaf ℝ qq7 qq944 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq946 := @Cash.Proof.cLeaf ℝ qq7 qq944 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq947 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq812)
                                                       have qq948 := Cash.L.sqLinked _ _ _ _ _ _ qq943 qq810 qq689 qq945 (Cash.Proof.left1 _ _ _ _ _ qq946 qq947)
                                                       have qq949 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨25599872, 0, 0⟩) (⟨25599872, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq812) rfl
                                                       have qq950 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨25599872, 0, 0⟩) (⟨0, 51199744, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq944) (@Eq.refl Bool true)
                                                       let qq951 := Cash.Proof.leaf ⟨25599872, 0, 0⟩ qq812
                                                       let qq952 := Cash.Proof.leaf ⟨0, 51199744, 0⟩ qq944
                                                       have qq953 := Cash.Proof.mulL _ _ _ _ _ _ qq949 qq950 (@Cash.Proof.aj ℝ qq7 qq951 qq952)
                                                       have qq954 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq948)) qq953
                                                       have qq955 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq459
                                                       let qq956 := Cash.Proof.pre (Cash.L.Lg qq459) 1 Cash.Proof.eps
                                                       have qq957 := @Cash.Proof.aLeaf ℝ qq7 qq956 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq958 := @Cash.Proof.cLeaf ℝ qq7 qq956 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq959 := @Cash.Proof.left1 ℝ _ qq558 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq956) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq956) Cash.Proof.z qq558 qq958 (@Cash.Proof.azr ℝ qq7 qq558)
                                                       have qq960 := Cash.L.sqLinked _ _ _ _ _ _ qq955 qq548 qq532 qq957 qq959
                                                       have qq961 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨19999900000000, 0, 0⟩) (⟨19999900000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq550) rfl
                                                       have qq962 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨19999900000000, 0, 0⟩) (⟨0, 39999800000000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq956) (@Eq.refl Bool true)
                                                       let qq963 := Cash.Proof.leaf ⟨19999900000000, 0, 0⟩ qq550
                                                       have qq964 := @Cash.Proof.aj ℝ qq7 qq963 (Cash.Proof.leaf ⟨0, 39999800000000, 0⟩ qq956)
                                                       have qq965 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq960)) (Cash.Proof.mulL _ _ _ _ _ _ qq961 qq962 qq964)
                                                       have qq966 := Cash.Proof.hadd _ _ _ _ _ qq954 qq965 (@Cash.Proof.left0 ℝ _ qq951 qq952 _ _ _ (@Cash.Proof.right0 ℝ _ qq963 _ qq951 _ _ (@Cash.Proof.aj ℝ _ qq951 qq963)
                                                         (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ qq952))
                                                       have qq967 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq461
                                                       let qq968 := Cash.Proof.pre (Cash.L.Lg qq461) 1 Cash.Proof.eps
                                                       have qq969 := @Cash.Proof.aLeaf ℝ qq7 qq968 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq970 := @Cash.Proof.cLeaf ℝ qq7 qq968 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq971 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq956)
                                                       have qq972 := Cash.L.sqLinked _ _ _ _ _ _ qq967 qq955 qq528 qq969 (Cash.Proof.left1 _ _ _ _ _ qq970 qq971)
                                                       have qq973 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨39999800000000, 0, 0⟩) (⟨39999800000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq956) rfl
                                                       have qq974 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨39999800000000, 0, 0⟩) (⟨0, 79999600000000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq968) (@Eq.refl Bool true)
                                                       let qq975 := Cash.Proof.leaf ⟨0, 79999600000000, 0⟩ qq968
                                                       have qq976 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨39999800000000, 0, 0⟩ qq956) qq975
                                                       have qq977 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq972)) (Cash.Proof.mulL _ _ _ _ _ _ qq973 qq974 qq976)
                                                       have qq978 := @Cash.Proof.cLeaf ℝ qq7 qq956 (⟨0, 39999800000000, 0⟩) (⟨39999800000000, 0, 0⟩) rfl
                                                       let qq979 := Cash.Proof.node qq951 qq963
                                                       have qq980 := Cash.Proof.left1 _ _ _ _ _ qq978 (@Cash.Proof.azr ℝ qq7 qq979)
                                                       have qq981 := Cash.Proof.right0 _ _ _ _ _ qq980 (@Cash.Proof.aj ℝ qq7 qq979 qq975)
                                                       have qq982 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq979 qq975) qq952
                                                       have qq983 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq966 qq977 (Cash.Proof.left0 _ _ _ _ _ qq981 qq982)
                                                       have qq986 := fun (qq984 : Cash.L.D qq655 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq418 qq648 qq649 qq654 _ _ 5 _ (@Cash.L.topD ℝ qq7 qq417) (Cash.L.refute _ _ qq626) qq647 qq984 rfl
                                                       have qq987 := @Cash.L.unpackD ℝ qq7 qq655 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq986)
                                                       have qq988 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1999990000, 0, 0⟩) (⟨1999990000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq652) rfl
                                                       have qq989 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1999990000, 0, 0⟩) (⟨0, 1999990000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq650) rfl
                                                       have qq990 := Cash.Proof.mulL _ _ _ _ _ _ qq988 qq989 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq991 := Cash.Proof.hmul _ _ _ _ _ qq987 (@Cash.Proof.hpos ℝ qq7 (⟨1999990000, 0, 0⟩) rfl) qq990
                                                       have qq992 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq983 qq991 (@Cash.Proof.both ℝ _ _ qq952 _ _ _ _ _ (@Cash.Proof.left0 ℝ _ qq979 qq975 _ _ _
                                                         (@Cash.Proof.aj ℝ _ qq979 _) (@Cash.Proof.aj ℝ _ _ qq975)) (@Cash.Proof.aj ℝ _ qq952 _) (@Cash.Proof.aj ℝ _ _ _))
                                                       let qq993 := Cash.Proof.node qq923 qq938
                                                       let qq994 := Cash.Proof.node qq979 (Cash.Proof.leaf ⟨1999990000, 0, 0⟩ qq652)
                                                       let qq995 := Cash.Proof.node qq993 qq994
                                                       have qq996 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq993 qq994) (@Cash.Proof.aj ℝ qq7 qq995 qq975)
                                                       let qq997 := Cash.Proof.leaf ⟨0, 1999990000, 0⟩ qq650
                                                       let qq998 := Cash.Proof.node qq997 qq939
                                                       have qq999 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq939 qq997) (@Cash.Proof.aj ℝ qq7 qq924 qq998)
                                                       let qq1000 := Cash.Proof.node qq924 qq998
                                                       have qq1001 := Cash.Proof.right1 _ _ _ _ _ qq999 (@Cash.Proof.aj ℝ qq7 qq952 qq1000)
                                                       have qq1002 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq995 qq975) (Cash.Proof.node qq952 qq1000)
                                                       have qq1003 := Cash.Proof.both _ _ _ _ _ _ _ qq996 qq1001 qq1002
                                                       have qq1004 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq942 qq992 qq1003
                                                       have qq1005 := @Cash.Proof.cLeaf ℝ qq7 qq812 (⟨0, 25599872, 0⟩) (⟨25599872, 0, 0⟩) rfl
                                                       have qq1006 := @Cash.Proof.right0 ℝ _ qq951 qq963 qq822 Cash.Proof.z qq963 qq1005 (@Cash.Proof.azl ℝ qq7 qq963)
                                                       have qq1007 := @Cash.Proof.aLeaf ℝ qq7 qq652 (⟨0, 102399488, 0⟩) (⟨1999990000, 0, 0⟩) (⟨1897590512, 0, 0⟩) rfl
                                                       let qq1008 := Cash.Proof.leaf ⟨1897590512, 0, 0⟩ qq652
                                                       have qq1009 := Cash.Proof.both _ _ _ _ _ _ _ qq1006 qq1007 (@Cash.Proof.aj ℝ qq7 qq963 qq1008)
                                                       let qq1010 := Cash.Proof.node qq963 qq1008
                                                       have qq1011 := Cash.Proof.right1 _ _ _ _ _ qq1009 (@Cash.Proof.aj ℝ qq7 qq993 qq1010)
                                                       let qq1012 := Cash.Proof.node qq993 qq1010
                                                       have qq1013 := Cash.Proof.left1 _ _ _ _ _ qq1011 (@Cash.Proof.aj ℝ qq7 qq905 qq1012)
                                                       let qq1014 := Cash.Proof.node qq905 qq1012
                                                       have qq1015 := Cash.Proof.left1 _ _ _ _ _ qq1013 (@Cash.Proof.aj ℝ qq7 qq353 qq1014)
                                                       let qq1016 := Cash.Proof.node qq855 qq975
                                                       have qq1017 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq855 qq975) (@Cash.Proof.aj ℝ qq7 qq1016 qq776)
                                                       let qq1018 := Cash.Proof.node qq1016 qq776
                                                       have qq1019 := Cash.Proof.left1 _ _ _ _ _ qq1017 (@Cash.Proof.aj ℝ qq7 qq894 qq1018)
                                                       let qq1020 := Cash.Proof.node qq353 qq1014
                                                       let qq1021 := Cash.Proof.node qq894 qq1018
                                                       have qq1022 := Cash.Proof.both _ _ _ _ _ _ _ qq1015 qq1019 (@Cash.Proof.aj ℝ qq7 qq1020 qq1021)
                                                       let qq1023 := Cash.Proof.node qq952 qq372
                                                       have qq1024 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq372 qq952) (@Cash.Proof.aj ℝ qq7 qq1023 qq1000)
                                                       have qq1025 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1020 qq1021) (Cash.Proof.node qq1023 qq1000)
                                                       have qq1026 := Cash.Proof.both _ _ _ _ _ _ _ qq1022 qq1024 qq1025
                                                       have qq1028 := @Cash.Proof.cLeaf ℝ qq7 qq271 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
                                                       have qq1029 := @Cash.Proof.left1 ℝ _ qq264 qq286 qq353 Cash.Proof.z qq264 qq1028 (@Cash.Proof.azr ℝ qq7 qq264)
                                                       let qq1030 := Cash.Proof.node qq240 qq264
                                                       have qq1031 := @Cash.Proof.left1 ℝ _ qq240 qq293 qq353 qq264 qq1030 qq1029 (@Cash.Proof.aj ℝ qq7 qq240 qq264)
                                                       have qq1032 := Cash.Proof.left0 _ _ _ _ _ qq1031 (@Cash.Proof.aj ℝ qq7 qq1030 qq324)
                                                       have qq1033 := @Cash.Proof.cLeaf ℝ qq7 qq315 (⟨0, 102399488, 0⟩) (⟨102399488, 0, 0⟩) rfl
                                                       have qq1034 := @Cash.Proof.right0 ℝ _ qq804 qq821 qq325 Cash.Proof.z qq821 qq1033 (@Cash.Proof.azl ℝ qq7 qq821)
                                                       let qq1035 := Cash.Proof.node qq821 qq835
                                                       have qq1036 := @Cash.Proof.right0 ℝ _ qq839 qq835 qq325 qq821 qq1035 qq1034 (@Cash.Proof.aj ℝ qq7 qq821 qq835)
                                                       have qq1037 := Cash.Proof.right0 _ _ _ _ _ qq1036 (@Cash.Proof.aj ℝ qq7 qq1035 qq882)
                                                       have qq1038 := @Cash.Proof.aLeaf ℝ qq7 qq72 (⟨0, 32896, 0⟩) (⟨98976, 0, 0⟩) (⟨66080, 0, 0⟩) rfl
                                                       let qq1039 := Cash.Proof.leaf ⟨66080, 0, 0⟩ qq72
                                                       have qq1040 := Cash.Proof.right1 _ _ _ _ _ qq1038 (@Cash.Proof.aj ℝ qq7 qq371 qq1039)
                                                       let qq1041 := Cash.Proof.node qq371 qq1039
                                                       have qq1042 := Cash.Proof.right1 _ _ _ _ _ qq1040 (@Cash.Proof.aj ℝ qq7 qq354 qq1041)
                                                       let qq1043 := Cash.Proof.node qq354 qq1041
                                                       let qq1044 := Cash.Proof.node qq1035 qq882
                                                       have qq1045 := Cash.Proof.both _ _ _ _ _ _ _ qq1042 qq1037 (@Cash.Proof.aj ℝ qq7 qq1043 qq1044)
                                                       have qq1046 := @Cash.Proof.cLeaf ℝ qq7 qq226 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                                       have qq1047 := @Cash.Proof.right0 ℝ _ qq923 qq938 qq236 Cash.Proof.z qq938 qq1046 (@Cash.Proof.azl ℝ qq7 qq938)
                                                       let qq1048 := Cash.Proof.node qq938 qq1010
                                                       have qq1049 := @Cash.Proof.right0 ℝ _ qq993 qq1010 qq236 qq938 qq1048 qq1047 (@Cash.Proof.aj ℝ qq7 qq938 qq1010)
                                                       let qq1050 := Cash.Proof.node qq1043 qq1044
                                                       have qq1051 := Cash.Proof.both _ _ _ _ _ _ _ qq1045 qq1049 (@Cash.Proof.aj ℝ qq7 qq1050 qq1048)
                                                       have qq1052 := Cash.Proof.both _ _ _ _ _ _ _ qq1032 qq1051 (@Cash.Proof.aj ℝ _ _ _)
                                                       let qq1053 := Cash.Proof.node qq883 qq222
                                                       have qq1054 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq222 qq883) (@Cash.Proof.aj ℝ qq7 qq1053 qq836)
                                                       let qq1055 := Cash.Proof.node qq1053 qq836
                                                       have qq1056 := Cash.Proof.right0 _ _ _ _ _ qq1054 (@Cash.Proof.aj ℝ qq7 qq1055 qq1018)
                                                       let qq1057 := Cash.Proof.node qq1030 qq324
                                                       have qq1058 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1057 (Cash.Proof.node qq1050 qq1048)) (Cash.Proof.node qq1055 qq1018)
                                                       have qq1059 := Cash.Proof.both _ _ _ _ _ _ _ qq1052 qq1056 qq1058
                                                       let qq1060 := Cash.Proof.node qq289 qq952
                                                       have qq1061 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq289 qq952) (@Cash.Proof.aj ℝ qq7 qq1060 qq372)
                                                       let qq1062 := Cash.Proof.node qq1060 qq372
                                                       have qq1063 := Cash.Proof.left1 _ _ _ _ _ qq1061 (@Cash.Proof.aj ℝ qq7 qq267 qq1062)
                                                       let qq1064 := Cash.Proof.node qq267 qq1062
                                                       have qq1065 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 15788948767580796403200000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1064
                                                       have qq1066 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 15788948767580796403200000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1064) qq1000
                                                       have qq1067 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1063 qq1065) qq1066
                                                       have qq1068 := Cash.Proof.both _ _ _ _ _ _ _ qq1059 qq1067 (@Cash.Proof.aj ℝ _ _ _)
                                                       let qq1070 := Cash.Proof.pre (Cash.L.Lg qq46) 1 Cash.Proof.eps
                                                       have qq1071 := @Cash.Proof.aLeaf ℝ qq7 qq1070 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1072 := @Cash.Proof.cLeaf ℝ qq7 qq1070 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1073 := @Cash.Proof.left1 ℝ _ qq861 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1070) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1070) Cash.Proof.z qq861 qq1072 (@Cash.Proof.azr ℝ qq7 qq861)
                                                       have qq1074 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq46) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq44) qq137 qq1071 qq1073
                                                       have qq1075 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq860) rfl
                                                       have qq1076 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1070) (@Eq.refl Bool true)
                                                       let qq1077 := Cash.Proof.leaf ⟨1024, 0, 0⟩ qq860
                                                       let qq1078 := Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1070
                                                       have qq1079 := Cash.Proof.mulL _ _ _ _ _ _ qq1075 qq1076 (@Cash.Proof.aj ℝ qq7 qq1077 qq1078)
                                                       have qq1080 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1074)) qq1079
                                                       have qq1081 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq443
                                                       have qq1082 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq441
                                                       let qq1083 := Cash.Proof.pre (Cash.L.Lg qq443) 1 Cash.Proof.eps
                                                       have qq1084 := @Cash.Proof.aLeaf ℝ qq7 qq1083 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1085 := @Cash.Proof.cLeaf ℝ qq7 qq1083 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let qq1086 := Cash.Proof.pre (Cash.L.Lg qq441) 1 Cash.Proof.eps
                                                       let qq1087 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1086
                                                       have qq1088 := Cash.Proof.left1 _ _ _ _ _ qq1085 (@Cash.Proof.azr ℝ qq7 qq1087)
                                                       have qq1089 := Cash.L.sqLinked _ _ _ _ _ _ qq1081 qq1082 qq580 qq1084 qq1088
                                                       have qq1090 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1023994880000, 0, 0⟩) (⟨1023994880000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1086) (@Eq.refl Bool true)
                                                       have qq1091 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1023994880000, 0, 0⟩) (⟨0, 2047989760000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1083) (@Eq.refl Bool true)
                                                       let qq1092 := Cash.Proof.leaf ⟨1023994880000, 0, 0⟩ qq1086
                                                       let qq1093 := Cash.Proof.leaf ⟨0, 2047989760000, 0⟩ qq1083
                                                       have qq1094 := Cash.Proof.mulL _ _ _ _ _ _ qq1090 qq1091 (@Cash.Proof.aj ℝ qq7 qq1092 qq1093)
                                                       have qq1095 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1089)) qq1094
                                                       have qq1096 := Cash.Proof.hadd _ _ _ _ _ qq1080 qq1095 (@Cash.Proof.both ℝ _ qq1077 qq1078 qq1092 qq1093 _ _ _ (@Cash.Proof.aj ℝ _ qq1077 qq1092) (@Cash.Proof.ajs ℝ _ qq1078 qq1093)
                                                         (@Cash.Proof.aj ℝ _ _ _))
                                                       have qq1097 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq412
                                                       have qq1098 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq410
                                                       let qq1099 := Cash.Proof.pre (Cash.L.Lg qq412) 1 Cash.Proof.eps
                                                       have qq1100 := @Cash.Proof.aLeaf ℝ qq7 qq1099 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1101 := @Cash.Proof.cLeaf ℝ qq7 qq1099 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let qq1102 := Cash.Proof.pre (Cash.L.Lg qq410) 1 Cash.Proof.eps
                                                       let qq1103 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1102
                                                       have qq1104 := Cash.Proof.left1 _ _ _ _ _ qq1101 (@Cash.Proof.azr ℝ qq7 qq1103)
                                                       have qq1105 := Cash.L.sqLinked _ _ _ _ _ _ qq1097 qq1098 qq667 qq1100 qq1104
                                                       have qq1106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨204798976, 0, 0⟩) (⟨204798976, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1102) (@Eq.refl Bool true)
                                                       have qq1107 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨204798976, 0, 0⟩) (⟨0, 409597952, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1099) (@Eq.refl Bool true)
                                                       let qq1108 := Cash.Proof.leaf ⟨204798976, 0, 0⟩ qq1102
                                                       let qq1109 := Cash.Proof.leaf ⟨0, 409597952, 0⟩ qq1099
                                                       have qq1110 := Cash.Proof.mulL _ _ _ _ _ _ qq1106 qq1107 (@Cash.Proof.aj ℝ qq7 qq1108 qq1109)
                                                       have qq1111 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1105)) qq1110
                                                       have qq1112 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq447
                                                       have qq1113 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq445
                                                       let qq1114 := Cash.Proof.pre (Cash.L.Lg qq447) 1 Cash.Proof.eps
                                                       have qq1115 := @Cash.Proof.aLeaf ℝ qq7 qq1114 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1116 := @Cash.Proof.cLeaf ℝ qq7 qq1114 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let qq1117 := Cash.Proof.pre (Cash.L.Lg qq445) 1 Cash.Proof.eps
                                                       let qq1118 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1117
                                                       have qq1119 := Cash.Proof.left1 _ _ _ _ _ qq1116 (@Cash.Proof.azr ℝ qq7 qq1118)
                                                       have qq1120 := Cash.L.sqLinked _ _ _ _ _ _ qq1112 qq1113 qq572 qq1115 qq1119
                                                       have qq1121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2047989760000, 0, 0⟩) (⟨2047989760000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1117) (@Eq.refl Bool true)
                                                       have qq1122 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2047989760000, 0, 0⟩) (⟨0, 4095979520000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1114) (@Eq.refl Bool true)
                                                       let qq1123 := Cash.Proof.leaf ⟨2047989760000, 0, 0⟩ qq1117
                                                       let qq1124 := Cash.Proof.leaf ⟨0, 4095979520000, 0⟩ qq1114
                                                       have qq1125 := Cash.Proof.mulL _ _ _ _ _ _ qq1121 qq1122 (@Cash.Proof.aj ℝ qq7 qq1123 qq1124)
                                                       have qq1126 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1120)) qq1125
                                                       have qq1127 := Cash.Proof.hadd _ _ _ _ _ qq1111 qq1126 (@Cash.Proof.right0 ℝ _ qq1123 qq1124 _ _ _ (@Cash.Proof.left0 ℝ _ qq1108 qq1109 qq1123 _ _ (@Cash.Proof.aj ℝ _ qq1108 qq1123)
                                                         (@Cash.Proof.aj ℝ _ _ qq1109)) (@Cash.Proof.aj ℝ _ _ qq1124))
                                                       have qq1130 := fun (qq1128 : Cash.L.D qq559 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq453 qq548 qq549 qq554 _ _ 5 2 (@Cash.L.topD ℝ qq7 qq452) (Cash.L.refute _ _ qq534) qq547
                                                         (@Cash.L.negD ℝ _ qq559 _ 1 qq557 qq1128) rfl
                                                       have qq1131 := Cash.L.negD _ _ _ qq557 (Cash.L.refute _ _ qq1130)
                                                       have qq1132 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq550) qq553) Cash.Proof.Kind.ge qq1131
                                                       have qq1133 := @Cash.Proof.hpos ℝ qq7 (⟨19999900000000, 0, 0⟩) rfl
                                                       have qq1134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨19999900000000, 0, 0⟩) (⟨0, 19999900000000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq550) rfl
                                                       have qq1135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨19999900000000, 0, 0⟩) (⟨19999900000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq552) rfl
                                                       have qq1136 := Cash.Proof.mulL _ _ _ _ _ _ qq1134 qq1135 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq1137 := @Cash.Proof.aLeaf ℝ qq7 qq932 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1138 := @Cash.Proof.cLeaf ℝ qq7 qq932 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1139 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq212)
                                                       have qq1140 := Cash.L.sqLinked _ _ _ _ _ _ qq928 qq207 qq618 qq1137 (Cash.Proof.left0 _ _ _ _ _ qq1138 qq1139)
                                                       have qq1141 := @Cash.Proof.cLeaf ℝ qq7 qq212 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq1142 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq932) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq212) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq932) (Cash.Proof.leaf
                                                         ⟨0, 1, 0⟩ qq212) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1138 qq1141 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1143 := Cash.L.negD _ _ 4 qq1142 (Cash.L.packD _ _ qq1140)
                                                       have qq1144 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq932) rfl
                                                       have qq1145 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq212) rfl
                                                       let qq1146 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq212
                                                       have qq1147 := Cash.Proof.mulL _ _ _ _ _ _ qq1144 qq1145 (@Cash.Proof.aj ℝ qq7 qq933 qq1146)
                                                       have qq1148 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq1147 qq1143
                                                       have qq1149 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq933 qq1146) Cash.Proof.Kind.eq qq1148
                                                       have qq1150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 15999920000, 0⟩) (⟨0, 15999920000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq932) rfl
                                                       have qq1151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 15999920000, 0⟩) (⟨7999960000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq212) rfl
                                                       let qq1152 := Cash.Proof.leaf ⟨0, 15999920000, 0⟩ qq932
                                                       let qq1153 := Cash.Proof.leaf ⟨7999960000, 0, 0⟩ qq212
                                                       have qq1154 := Cash.Proof.mulL _ _ _ _ _ _ qq1150 qq1151 (@Cash.Proof.aj ℝ qq7 qq1152 qq1153)
                                                       have qq1155 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq1132 qq1133 qq1136) (Cash.Proof.heqMul _ _ _ qq1149 qq1154)
                                                         (@Cash.Proof.both ℝ _ _ _ qq1152 qq1153 _ _ _ (@Cash.Proof.ajs ℝ _ _ qq1152) (@Cash.Proof.aj ℝ _ _ qq1153) (@Cash.Proof.aj ℝ _ _ _))
                                                       let qq1156 := Cash.Proof.node qq1108 qq1123
                                                       let qq1157 := Cash.Proof.leaf ⟨19999900000000, 0, 0⟩ qq552
                                                       let qq1158 := Cash.Proof.node qq1157 qq1153
                                                       let qq1159 := Cash.Proof.node qq1156 qq1158
                                                       have qq1160 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1156 qq1158) (@Cash.Proof.aj ℝ qq7 qq1159 qq1109)
                                                       let qq1161 := Cash.Proof.leaf ⟨0, 19999900000000, 0⟩ qq550
                                                       let qq1162 := Cash.Proof.node qq1152 qq1161
                                                       let qq1163 := Cash.Proof.node qq1159 qq1109
                                                       have qq1164 := Cash.Proof.right1 _ _ _ _ _ qq1160 (@Cash.Proof.aj ℝ qq7 qq1162 qq1163)
                                                       have qq1165 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1162 qq1163) qq1124
                                                       have qq1166 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq1127 qq1155 (Cash.Proof.left0 _ _ _ _ _ qq1164 qq1165)
                                                       let qq1167 := Cash.Proof.node qq1077 qq1092
                                                       let qq1168 := Cash.Proof.node qq1167 qq1159
                                                       have qq1169 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1167 qq1159) (@Cash.Proof.aj ℝ qq7 qq1168 qq1109)
                                                       let qq1170 := Cash.Proof.node qq1168 qq1109
                                                       have qq1171 := Cash.Proof.right1 _ _ _ _ _ qq1169 (@Cash.Proof.aj ℝ qq7 qq1162 qq1170)
                                                       let qq1172 := Cash.Proof.node qq1093 qq1078
                                                       have qq1173 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1162 qq1170) (Cash.Proof.node qq1124 qq1172)
                                                       have qq1174 := Cash.Proof.both _ _ _ _ _ _ _ qq1171 (@Cash.Proof.ajs ℝ qq7 qq1172 qq1124) qq1173
                                                       have qq1175 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq1096 qq1166 qq1174
                                                       have qq1176 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq414
                                                       have qq1177 := @Cash.Proof.aLeaf ℝ qq7 qq652 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1178 := @Cash.Proof.cLeaf ℝ qq7 qq652 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let qq1179 := Cash.Proof.pre (Cash.L.Lg qq414) 1 Cash.Proof.eps
                                                       let qq1180 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1179
                                                       have qq1181 := Cash.Proof.left0 _ _ _ _ _ qq1178 (@Cash.Proof.azl ℝ qq7 qq1180)
                                                       have qq1182 := Cash.L.sqLinked _ _ _ _ _ _ qq418 qq1176 qq659 qq1177 qq1181
                                                       have qq1183 := @Cash.Proof.cLeaf ℝ qq7 qq1179 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq1184 := Cash.Proof.both _ _ _ _ _ _ _ qq1178 qq1183 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1185 := Cash.L.negD _ _ 4 qq1184 (Cash.L.packD _ _ qq1182)
                                                       have qq1186 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq652) rfl
                                                       have qq1187 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq1179) rfl
                                                       have qq1188 := Cash.Proof.mulL _ _ _ _ _ _ qq1186 qq1187 (@Cash.Proof.aj ℝ _ qq653 _)
                                                       have qq1189 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq1188 qq1185
                                                       have qq1190 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq653 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1179)) Cash.Proof.Kind.eq qq1189
                                                       have qq1191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1638391808, 0⟩) (⟨0, 1638391808, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq652) rfl
                                                       have qq1192 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1638391808, 0⟩) (⟨819195904, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1179) rfl
                                                       have qq1193 := Cash.Proof.mulL _ _ _ _ _ _ qq1191 qq1192 (@Cash.Proof.aj ℝ _ _ _)
                                                       let qq1194 := Cash.Proof.pre (Cash.L.Lg qq52) 1 Cash.Proof.eps
                                                       have qq1195 := @Cash.Proof.aLeaf ℝ qq7 qq1194 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1196 := @Cash.Proof.cLeaf ℝ qq7 qq1194 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1197 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq826)
                                                       have qq1198 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq52) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq50) qq129 qq1195
                                                         (Cash.Proof.left1 _ _ _ _ _ qq1196 qq1197)
                                                       have qq1199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8192, 0, 0⟩) (⟨8192, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq826) rfl
                                                       have qq1200 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8192, 0, 0⟩) (⟨0, 16384, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1194) (@Eq.refl Bool true)
                                                       let qq1201 := Cash.Proof.leaf ⟨8192, 0, 0⟩ qq826
                                                       let qq1202 := Cash.Proof.leaf ⟨0, 16384, 0⟩ qq1194
                                                       have qq1203 := Cash.Proof.mulL _ _ _ _ _ _ qq1199 qq1200 (@Cash.Proof.aj ℝ qq7 qq1201 qq1202)
                                                       have qq1204 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1198)) qq1203
                                                       have qq1205 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1190 qq1193) qq1204 (@Cash.Proof.right0 ℝ _ qq1201 qq1202 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ qq1201 _ _
                                                         (@Cash.Proof.aj ℝ _ _ qq1201) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ qq1202))
                                                       let qq1206 := Cash.Proof.leaf ⟨0, 1638391808, 0⟩ qq652
                                                       let qq1207 := Cash.Proof.node qq1161 qq1206
                                                       have qq1208 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1161 qq1206) (@Cash.Proof.aj ℝ qq7 qq1152 qq1207)
                                                       let qq1209 := Cash.Proof.node (Cash.Proof.leaf ⟨819195904, 0, 0⟩ qq1179) qq1201
                                                       let qq1210 := Cash.Proof.node qq1168 qq1209
                                                       have qq1211 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1168 qq1209) (@Cash.Proof.aj ℝ qq7 qq1210 qq1109)
                                                       let qq1212 := Cash.Proof.node qq1152 qq1207
                                                       let qq1213 := Cash.Proof.node qq1210 qq1109
                                                       have qq1214 := Cash.Proof.both _ _ _ _ _ _ _ qq1208 qq1211 (@Cash.Proof.aj ℝ qq7 qq1212 qq1213)
                                                       let qq1215 := Cash.Proof.node qq1124 qq1202
                                                       have qq1216 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1124 qq1202) (@Cash.Proof.aj ℝ qq7 qq1215 qq1172)
                                                       have qq1217 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1212 qq1213) (Cash.Proof.node qq1215 qq1172)
                                                       have qq1218 := Cash.Proof.both _ _ _ _ _ _ _ qq1214 qq1216 qq1217
                                                       have qq1219 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq1175 qq1205 qq1218
                                                       have qq1220 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq439
                                                       have qq1221 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq437
                                                       let qq1222 := Cash.Proof.pre (Cash.L.Lg qq439) 1 Cash.Proof.eps
                                                       have qq1223 := @Cash.Proof.aLeaf ℝ qq7 qq1222 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1224 := @Cash.Proof.cLeaf ℝ qq7 qq1222 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let qq1225 := Cash.Proof.pre (Cash.L.Lg qq437) 1 Cash.Proof.eps
                                                       let qq1226 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1225
                                                       have qq1227 := Cash.Proof.left1 _ _ _ _ _ qq1224 (@Cash.Proof.azr ℝ qq7 qq1226)
                                                       have qq1228 := Cash.L.sqLinked _ _ _ _ _ _ qq1220 qq1221 qq588 qq1223 qq1227
                                                       have qq1229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨511997440000, 0, 0⟩) (⟨511997440000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1225) (@Eq.refl Bool true)
                                                       have qq1230 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨511997440000, 0, 0⟩) (⟨0, 1023994880000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1222) (@Eq.refl Bool true)
                                                       let qq1231 := Cash.Proof.leaf ⟨511997440000, 0, 0⟩ qq1225
                                                       let qq1232 := Cash.Proof.leaf ⟨0, 1023994880000, 0⟩ qq1222
                                                       have qq1233 := Cash.Proof.mulL _ _ _ _ _ _ qq1229 qq1230 (@Cash.Proof.aj ℝ qq7 qq1231 qq1232)
                                                       have qq1234 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1228)) qq1233
                                                       have qq1237 := fun (qq1235 : Cash.L.D qq512 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq469 qq481 qq483 qq511 _ _ _ _ (@Cash.L.topD ℝ qq7 qq468) qq486 qq505 qq1235 rfl
                                                       have qq1238 := @Cash.L.unpackD ℝ qq7 qq512 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq1237)
                                                       have qq1239 := @Cash.Proof.hpos ℝ qq7 (⟨639996800000000, 0, 0⟩) rfl
                                                       have qq1240 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨639996800000000, 0, 0⟩) (⟨0, 3839980800000000, 0⟩) qq196 rfl
                                                       have qq1241 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨639996800000000, 0, 0⟩) (⟨639996800000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq508) (@Eq.refl Bool true)
                                                       have qq1242 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                       have qq1243 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨639996800000000, 0, 0⟩) (⟨0, 639996800000000, 0⟩) qq1242 (@Eq.refl Bool true)
                                                       let qq1244 := Cash.Proof.leaf ⟨639996800000000, 0, 0⟩ qq508
                                                       have qq1245 := @Cash.Proof.aj ℝ qq7 qq1244 (Cash.Proof.leaf ⟨0, 639996800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                       have qq1246 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1244 (Cash.Proof.leaf ⟨0, 639996800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                         ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 3839980800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                       have qq1247 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq1241 qq1243 qq1245) qq1240 qq1246
                                                       have qq1248 := @Cash.Proof.aLeaf ℝ qq7 qq1179 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1249 := @Cash.Proof.cLeaf ℝ qq7 qq1179 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1250 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1099)
                                                       have qq1251 := Cash.L.sqLinked _ _ _ _ _ _ qq1176 qq1097 qq663 qq1248 (Cash.Proof.left0 _ _ _ _ _ qq1249 qq1250)
                                                       have qq1252 := @Cash.Proof.cLeaf ℝ qq7 qq1099 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq1253 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1179) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1099) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1179) (Cash.Proof.leaf
                                                         ⟨0, 1, 0⟩ qq1099) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1249 qq1252 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1254 := Cash.L.negD _ _ 4 qq1253 (Cash.L.packD _ _ qq1251)
                                                       have qq1255 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1179) rfl
                                                       have qq1256 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq1099) rfl
                                                       let qq1257 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1099
                                                       have qq1258 := Cash.Proof.mulL _ _ _ _ _ _ qq1255 qq1256 (@Cash.Proof.aj ℝ qq7 qq1180 qq1257)
                                                       have qq1259 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq1258 qq1254
                                                       have qq1260 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq1180 qq1257) Cash.Proof.Kind.eq qq1259
                                                       have qq1261 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 819195904, 0⟩) (⟨0, 819195904, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1179) rfl
                                                       have qq1262 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 819195904, 0⟩) (⟨409597952, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1099) rfl
                                                       let qq1263 := Cash.Proof.leaf ⟨0, 819195904, 0⟩ qq1179
                                                       let qq1264 := Cash.Proof.leaf ⟨409597952, 0, 0⟩ qq1099
                                                       have qq1265 := Cash.Proof.mulL _ _ _ _ _ _ qq1261 qq1262 (@Cash.Proof.aj ℝ qq7 qq1263 qq1264)
                                                       let qq1266 := Cash.Proof.node qq1244 qq1264
                                                       have qq1267 := @Cash.Proof.aj ℝ qq7 qq1266 (Cash.Proof.leaf ⟨0, 639996800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                       have qq1268 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1244 qq1264) qq1267
                                                       let qq1269 := Cash.Proof.node qq1266 (Cash.Proof.leaf ⟨0, 639996800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                       have qq1270 := Cash.Proof.right1 _ _ _ _ _ qq1268 (@Cash.Proof.aj ℝ qq7 qq1263 qq1269)
                                                       have qq1271 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1263 qq1269) (Cash.Proof.leaf ⟨0, 3839980800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                       have qq1272 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq1238 qq1239 qq1247) (Cash.Proof.heqMul _ _ _ qq1260 qq1265)
                                                         (Cash.Proof.left0 _ _ _ _ _ qq1270 qq1271)
                                                       let qq1273 := Cash.Proof.node qq1231 qq1266
                                                       have qq1274 := @Cash.Proof.aj ℝ qq7 qq1273 (Cash.Proof.leaf ⟨0, 639996800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                       have qq1275 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1231 qq1266) qq1274
                                                       let qq1276 := Cash.Proof.node qq1273 (Cash.Proof.leaf ⟨0, 639996800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                       have qq1277 := Cash.Proof.right1 _ _ _ _ _ qq1275 (@Cash.Proof.aj ℝ qq7 qq1263 qq1276)
                                                       have qq1278 := @Cash.Proof.ajs ℝ qq7 qq1232 (Cash.Proof.leaf ⟨0, 3839980800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                       have qq1279 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1263 qq1276) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3839980800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1232)
                                                       have qq1280 := Cash.Proof.both _ _ _ _ _ _ _ qq1277 qq1278 qq1279
                                                       have qq1281 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq1234 qq1272 qq1280
                                                       let qq1283 := Cash.Proof.node qq653 (Cash.Proof.node qq1103 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq848))
                                                       have qq1284 := @Cash.Proof.cLeaf ℝ qq7 qq1102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq1285 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq848)
                                                       have qq1286 := Cash.Proof.both _ _ _ _ _ _ _ qq793 (Cash.Proof.left0 _ _ _ _ _ qq1284 qq1285) qq1285
                                                       have qq1287 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1098 qq418 qq847 qq671 (@Cash.Proof.ajs ℝ qq7 qq1103 qq653) qq1286
                                                       have qq1288 := @Cash.L.weaken ℝ _ qq408 1 3 rfl (Cash.L.refute _ _ qq673)
                                                       have qq1289 := @Cash.Proof.cLeaf ℝ qq7 qq652 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq1290 := @Cash.Proof.cLeaf ℝ qq7 qq1102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq1291 := @Cash.Proof.cLeaf ℝ qq7 qq848 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq1292 := @Cash.Proof.both ℝ _ qq1103 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq848) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1102) (Cash.Proof.leaf
                                                         ⟨1, 0, 0⟩ qq848) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1290 qq1291 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1293 := Cash.Proof.both _ _ _ _ _ _ _ qq1289 qq1292 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1295 := fun (qq1282 : Cash.L.D qq1283 3) => Cash.L.orClash _ _ _ _ qq1287 qq1288 (Cash.L.negD _ _ _ qq1293 qq1282)
                                                       have qq1296 := @Cash.L.unpackD ℝ qq7 qq1283 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1295)
                                                       have qq1297 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 204798976, 0⟩) (⟨0, 204798976, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq652) rfl
                                                       have qq1298 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 204798976, 0⟩) (⟨0, 204798976, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1102) rfl
                                                       have qq1299 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 204798976, 0⟩) (⟨204798976, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq848) rfl
                                                       let qq1300 := Cash.Proof.leaf ⟨0, 204798976, 0⟩ qq1102
                                                       let qq1301 := Cash.Proof.leaf ⟨204798976, 0, 0⟩ qq848
                                                       have qq1302 := Cash.Proof.mulL _ _ _ _ _ _ qq1298 qq1299 (@Cash.Proof.aj ℝ qq7 qq1300 qq1301)
                                                       let qq1303 := Cash.Proof.leaf ⟨0, 204798976, 0⟩ qq652
                                                       have qq1304 := @Cash.Proof.aj ℝ qq7 qq1303 (Cash.Proof.node qq1300 qq1301)
                                                       have qq1305 := Cash.Proof.heqMul _ _ _ qq1296 (Cash.Proof.mulL _ _ _ _ _ _ qq1297 qq1302 qq1304)
                                                       have qq1306 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq463
                                                       let qq1307 := Cash.Proof.pre (Cash.L.Lg qq463) 1 Cash.Proof.eps
                                                       have qq1308 := @Cash.Proof.aLeaf ℝ qq7 qq1307 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1309 := @Cash.Proof.cLeaf ℝ qq7 qq1307 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1310 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq968)
                                                       have qq1311 := Cash.L.sqLinked _ _ _ _ _ _ qq1306 qq967 qq524 qq1308 (Cash.Proof.left1 _ _ _ _ _ qq1309 qq1310)
                                                       have qq1312 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨79999600000000, 0, 0⟩) (⟨79999600000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq968) rfl
                                                       have qq1313 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨79999600000000, 0, 0⟩) (⟨0, 159999200000000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1307) (@Eq.refl Bool true)
                                                       let qq1314 := Cash.Proof.leaf ⟨79999600000000, 0, 0⟩ qq968
                                                       let qq1315 := Cash.Proof.leaf ⟨0, 159999200000000, 0⟩ qq1307
                                                       have qq1316 := Cash.Proof.mulL _ _ _ _ _ _ qq1312 qq1313 (@Cash.Proof.aj ℝ qq7 qq1314 qq1315)
                                                       have qq1317 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1311)) qq1316
                                                       let qq1318 := Cash.Proof.node qq1301 qq1314
                                                       have qq1319 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1301 qq1314) (@Cash.Proof.aj ℝ qq7 qq1300 qq1318)
                                                       let qq1320 := Cash.Proof.node qq1300 qq1318
                                                       have qq1321 := Cash.Proof.left1 _ _ _ _ _ qq1319 (@Cash.Proof.aj ℝ qq7 qq1303 qq1320)
                                                       have qq1322 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1303 qq1320) qq1315
                                                       have qq1323 := Cash.Proof.hadd _ _ _ _ _ qq1305 qq1317 (Cash.Proof.right0 _ _ _ _ _ qq1321 qq1322)
                                                       have qq1324 := @Cash.Proof.aLeaf ℝ qq7 qq14 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1325 := @Cash.Proof.cLeaf ℝ qq7 qq14 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1326 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq70)
                                                       have qq1327 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq13) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq67) qq60 qq1324
                                                         (Cash.Proof.left1 _ _ _ _ _ qq1325 qq1326)
                                                       have qq1328 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq70) rfl
                                                       have qq1329 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨100000, 0, 0⟩) (⟨0, 200000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq14) rfl
                                                       let qq1330 := Cash.Proof.leaf ⟨100000, 0, 0⟩ qq70
                                                       let qq1331 := Cash.Proof.leaf ⟨0, 200000, 0⟩ qq14
                                                       have qq1332 := Cash.Proof.mulL _ _ _ _ _ _ qq1328 qq1329 (@Cash.Proof.aj ℝ qq7 qq1330 qq1331)
                                                       have qq1333 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1327)) qq1332
                                                       let qq1334 := Cash.Proof.node qq1318 qq1330
                                                       have qq1335 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1318 qq1330) (@Cash.Proof.aj ℝ qq7 qq1300 qq1334)
                                                       let qq1336 := Cash.Proof.node qq1300 qq1334
                                                       have qq1337 := Cash.Proof.left1 _ _ _ _ _ qq1335 (@Cash.Proof.aj ℝ qq7 qq1303 qq1336)
                                                       let qq1338 := Cash.Proof.node qq1315 qq1331
                                                       have qq1339 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1303 qq1336) qq1338
                                                       have qq1340 := Cash.Proof.both _ _ _ _ _ _ _ qq1337 (@Cash.Proof.aj ℝ qq7 qq1315 qq1331) qq1339
                                                       have qq1341 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1323 qq1333 qq1340
                                                       have qq1342 := @Cash.Proof.epsL ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                       have qq1343 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) qq1342 rfl
                                                       have qq1344 := @Cash.Proof.epsL ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                       have qq1345 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) qq1344 (@Eq.refl Bool true)
                                                       have qq1346 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                                       have qq1347 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨17857, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                       have qq1348 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ qq191 qq479 (@Cash.Proof.hpos ℝ qq7 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq7 (⟨15625, 0, 0⟩) rfl) qq1343 qq1345
                                                         (Cash.Proof.left1 _ _ _ _ _ qq1346 qq1347) (@Eq.refl Bool true)
                                                       have qq1349 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) qq196 rfl
                                                       have qq1350 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) qq1242 rfl
                                                       have qq1351 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                         ⟨0, 248776, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                       have qq1352 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 17856⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1350 qq1349 qq1351) (Cash.L.packD _ _ qq1348)
                                                       have qq1353 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                         (Cash.Proof.leaf ⟨0, 248776, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq1352
                                                       have qq1354 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨639996800000000, 0, 0⟩) (⟨0, 159215843916800000000, 17856⟩) qq196 rfl
                                                       have qq1355 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨639996800000000, 0, 0⟩) (⟨639996800000000, 0, 0⟩) qq1242 rfl
                                                       have qq1356 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨639996800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                         (Cash.Proof.leaf ⟨0, 159215843916800000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                       have qq1357 := Cash.Proof.hmul _ _ _ _ _ qq1353 qq1239 (Cash.Proof.mulL _ _ _ _ _ _ qq1355 qq1354 qq1356)
                                                       have qq1358 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq396
                                                       have qq1359 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq394
                                                       let qq1360 := Cash.Proof.pre (Cash.L.Lg qq396) 1 Cash.Proof.eps
                                                       have qq1361 := @Cash.Proof.aLeaf ℝ qq7 qq1360 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1362 := @Cash.Proof.cLeaf ℝ qq7 qq1360 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let qq1363 := Cash.Proof.pre (Cash.L.Lg qq394) 1 Cash.Proof.eps
                                                       let qq1364 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1363
                                                       have qq1365 := Cash.Proof.left1 _ _ _ _ _ qq1362 (@Cash.Proof.azr ℝ qq7 qq1364)
                                                       have qq1366 := Cash.L.sqLinked _ _ _ _ _ _ qq1358 qq1359 qq701 qq1361 qq1365
                                                       have qq1367 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3199984, 0, 0⟩) (⟨3199984, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1363) (@Eq.refl Bool true)
                                                       have qq1368 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨3199984, 0, 0⟩) (⟨0, 6399968, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1360) (@Eq.refl Bool true)
                                                       let qq1369 := Cash.Proof.leaf ⟨3199984, 0, 0⟩ qq1363
                                                       let qq1370 := Cash.Proof.leaf ⟨0, 6399968, 0⟩ qq1360
                                                       have qq1371 := Cash.Proof.mulL _ _ _ _ _ _ qq1367 qq1368 (@Cash.Proof.aj ℝ qq7 qq1369 qq1370)
                                                       have qq1372 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1366)) qq1371
                                                       have qq1373 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq1357 qq1372 (@Cash.Proof.both ℝ _ _ _ qq1369 qq1370 _ _ _ (@Cash.Proof.aj ℝ _ _ qq1369) (@Cash.Proof.aj ℝ _ _ qq1370)
                                                         (@Cash.Proof.aj ℝ _ _ _))
                                                       let qq1374 := Cash.Proof.node (Cash.Proof.leaf ⟨639996800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1369
                                                       let qq1375 := Cash.Proof.node qq1334 qq1374
                                                       have qq1376 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1334 qq1374) (@Cash.Proof.aj ℝ qq7 qq1300 qq1375)
                                                       let qq1377 := Cash.Proof.node qq1300 qq1375
                                                       have qq1378 := Cash.Proof.left1 _ _ _ _ _ qq1376 (@Cash.Proof.aj ℝ qq7 qq1303 qq1377)
                                                       let qq1379 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 159215843916800000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1370
                                                       have qq1380 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1303 qq1377) (Cash.Proof.node qq1379 qq1338)
                                                       have qq1381 := Cash.Proof.both _ _ _ _ _ _ _ qq1378 (@Cash.Proof.ajs ℝ qq7 qq1338 qq1379) qq1380
                                                       have qq1382 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq1341 qq1373 qq1381
                                                       have qq1383 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 639996800000000, 0⟩)
                                                         (⟨639996800000000, 0, 0⟩) rfl
                                                       have qq1384 := Cash.Proof.right0 _ _ _ _ _ qq1383 (@Cash.Proof.azl ℝ qq7 qq1369)
                                                       have qq1385 := Cash.Proof.right1 _ _ _ _ _ qq1384 (@Cash.Proof.aj ℝ qq7 qq1334 qq1369)
                                                       let qq1386 := Cash.Proof.node qq1334 qq1369
                                                       have qq1387 := Cash.Proof.left1 _ _ _ _ _ qq1385 (@Cash.Proof.aj ℝ qq7 qq1273 qq1386)
                                                       let qq1388 := Cash.Proof.node qq1300 qq1263
                                                       let qq1389 := Cash.Proof.node qq1273 qq1386
                                                       have qq1390 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq1263 qq1300) qq1387 (@Cash.Proof.aj ℝ qq7 qq1388 qq1389)
                                                       let qq1391 := Cash.Proof.node qq1388 qq1389
                                                       have qq1392 := Cash.Proof.right1 _ _ _ _ _ qq1390 (@Cash.Proof.aj ℝ qq7 qq1303 qq1391)
                                                       have qq1393 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3839980800000000, 0⟩)
                                                         (⟨0, 159215843916800000000, 17856⟩) (⟨0, 227786381062400000000, 17856⟩) rfl
                                                       let qq1394 := Cash.Proof.node qq1370 qq1232
                                                       have qq1395 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 227786381062400000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1394
                                                       have qq1396 := Cash.Proof.both _ _ _ _ _ _ _ qq1393 (@Cash.Proof.ajs ℝ qq7 qq1232 qq1370) qq1395
                                                       let qq1397 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 227786381062400000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1394
                                                       have qq1398 := Cash.Proof.right0 _ _ _ _ _ qq1396 (@Cash.Proof.aj ℝ qq7 qq1397 qq1338)
                                                       have qq1399 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1303 qq1391) (Cash.Proof.node qq1397 qq1338)
                                                       have qq1400 := Cash.Proof.both _ _ _ _ _ _ _ qq1392 qq1398 qq1399
                                                       have qq1401 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq1281 qq1382 qq1400
                                                       have qq1402 := @Cash.Proof.cLeaf ℝ qq7 qq1102 (⟨204798976, 0, 0⟩) (⟨0, 204798976, 0⟩) rfl
                                                       have qq1403 := @Cash.Proof.left0 ℝ _ qq1108 qq1123 qq1300 Cash.Proof.z qq1123 qq1402 (@Cash.Proof.azl ℝ qq7 qq1123)
                                                       let qq1404 := Cash.Proof.node qq1123 qq1158
                                                       have qq1405 := @Cash.Proof.left0 ℝ _ qq1156 qq1158 qq1300 qq1123 qq1404 qq1403 (@Cash.Proof.aj ℝ qq7 qq1123 qq1158)
                                                       have qq1406 := Cash.Proof.left1 _ _ _ _ _ qq1405 (@Cash.Proof.aj ℝ qq7 qq1167 qq1404)
                                                       have qq1407 := @Cash.Proof.cLeaf ℝ qq7 qq1179 (⟨819195904, 0, 0⟩) (⟨0, 819195904, 0⟩) rfl
                                                       have qq1408 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨819195904, 0, 0⟩ qq1179) qq1201 qq1263 Cash.Proof.z qq1201 qq1407 (@Cash.Proof.azl ℝ qq7 qq1201)
                                                       let qq1409 := Cash.Proof.node qq1167 qq1404
                                                       have qq1410 := Cash.Proof.both _ _ _ _ _ _ _ qq1406 qq1408 (@Cash.Proof.aj ℝ qq7 qq1409 qq1201)
                                                       have qq1411 := @Cash.Proof.cLeaf ℝ qq7 qq1099 (⟨0, 409597952, 0⟩) (⟨409597952, 0, 0⟩) rfl
                                                       have qq1412 := @Cash.Proof.right1 ℝ _ qq1244 qq1264 qq1109 Cash.Proof.z qq1244 qq1411 (@Cash.Proof.azr ℝ qq7 qq1244)
                                                       let qq1413 := Cash.Proof.node qq1231 qq1244
                                                       have qq1414 := @Cash.Proof.right1 ℝ _ qq1231 qq1266 qq1109 qq1244 qq1413 qq1412 (@Cash.Proof.aj ℝ qq7 qq1231 qq1244)
                                                       have qq1415 := Cash.Proof.right0 _ _ _ _ _ qq1414 (@Cash.Proof.aj ℝ qq7 qq1413 qq1386)
                                                       have qq1416 := Cash.Proof.both _ _ _ _ _ _ _ qq1410 qq1415 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq1417 := @Cash.Proof.aLeaf ℝ qq7 qq652 (⟨0, 1638391808, 0⟩) (⟨0, 204798976, 0⟩) (⟨0, 1843190784, 0⟩) rfl
                                                       let qq1418 := Cash.Proof.leaf ⟨0, 1843190784, 0⟩ qq652
                                                       have qq1419 := Cash.Proof.left1 _ _ _ _ _ qq1417 (@Cash.Proof.aj ℝ qq7 qq1161 qq1418)
                                                       let qq1420 := Cash.Proof.node qq1161 qq1418
                                                       have qq1421 := Cash.Proof.left1 _ _ _ _ _ qq1419 (@Cash.Proof.aj ℝ qq7 qq1152 qq1420)
                                                       have qq1422 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1152 qq1420) (Cash.Proof.node (Cash.Proof.node qq1409 qq1201) (Cash.Proof.node qq1413 qq1386))
                                                       have qq1423 := Cash.Proof.both _ _ _ _ _ _ _ qq1421 qq1416 qq1422
                                                       let qq1424 := Cash.Proof.node qq1093 qq1331
                                                       have qq1425 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1093 qq1331) (@Cash.Proof.aj ℝ qq7 qq1424 qq1078)
                                                       let qq1426 := Cash.Proof.node qq1424 qq1078
                                                       have qq1427 := Cash.Proof.right1 _ _ _ _ _ qq1425 (@Cash.Proof.aj ℝ qq7 qq1315 qq1426)
                                                       have qq1428 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1397 qq1215) (Cash.Proof.node qq1315 qq1426)
                                                       have qq1429 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq1215 qq1397) qq1427 qq1428
                                                       have qq1430 := Cash.Proof.both _ _ _ _ _ _ _ qq1423 qq1429 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq1431 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq1219 qq1401 qq1430
                                                       have qq1432 := @Cash.Proof.cLeaf ℝ qq7 qq932 (⟨15999920000, 0, 0⟩) (⟨0, 15999920000, 0⟩) rfl
                                                       have qq1433 := @Cash.Proof.cLeaf ℝ qq7 qq550 (⟨19999900000000, 0, 0⟩) (⟨0, 19999900000000, 0⟩) rfl
                                                       have qq1434 := @Cash.Proof.aLeaf ℝ qq7 qq652 (⟨1897590512, 0, 0⟩) (⟨0, 1843190784, 0⟩) (⟨54399728, 0, 0⟩) rfl
                                                       have qq1435 := Cash.Proof.both _ _ _ _ _ _ _ qq1433 qq1434 (@Cash.Proof.azl ℝ _ _)
                                                       let qq1436 := Cash.Proof.leaf ⟨54399728, 0, 0⟩ qq652
                                                       have qq1437 := Cash.Proof.both _ _ _ _ _ _ _ qq1432 qq1435 (@Cash.Proof.azl ℝ qq7 qq1436)
                                                       have qq1438 := Cash.Proof.left1 _ _ _ _ _ qq1437 (@Cash.Proof.aj ℝ qq7 qq1050 qq1436)
                                                       have qq1439 := @Cash.Proof.aj ℝ qq7 qq1057 (Cash.Proof.node qq1050 qq1436)
                                                       have qq1440 := @Cash.Proof.cLeaf ℝ qq7 qq860 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
                                                       have qq1441 := @Cash.Proof.right0 ℝ _ qq1077 qq1092 qq883 Cash.Proof.z qq1092 qq1440 (@Cash.Proof.azl ℝ qq7 qq1092)
                                                       have qq1442 := @Cash.Proof.cLeaf ℝ qq7 qq212 (⟨0, 7999960000, 0⟩) (⟨7999960000, 0, 0⟩) rfl
                                                       have qq1443 := @Cash.Proof.right1 ℝ _ qq1157 qq1153 qq222 Cash.Proof.z qq1157 qq1442 (@Cash.Proof.azr ℝ qq7 qq1157)
                                                       let qq1444 := Cash.Proof.node qq1123 qq1157
                                                       have qq1445 := @Cash.Proof.right1 ℝ _ qq1123 qq1158 qq222 qq1157 qq1444 qq1443 (@Cash.Proof.aj ℝ qq7 qq1123 qq1157)
                                                       have qq1446 := Cash.Proof.both _ _ _ _ _ _ _ qq1441 qq1445 (@Cash.Proof.aj ℝ qq7 qq1092 qq1444)
                                                       have qq1447 := @Cash.Proof.cLeaf ℝ qq7 qq826 (⟨0, 8192, 0⟩) (⟨8192, 0, 0⟩) rfl
                                                       have qq1448 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.node qq1092 qq1444)
                                                       have qq1449 := Cash.Proof.both _ _ _ _ _ _ _ qq1446 qq1447 qq1448
                                                       have qq1450 := @Cash.Proof.cLeaf ℝ qq7 qq848 (⟨0, 204798976, 0⟩) (⟨204798976, 0, 0⟩) rfl
                                                       have qq1451 := @Cash.Proof.cLeaf ℝ qq7 qq968 (⟨0, 79999600000000, 0⟩) (⟨79999600000000, 0, 0⟩) rfl
                                                       have qq1452 := @Cash.Proof.both ℝ _ qq855 qq975 qq1301 qq1314 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1450 qq1451 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1453 := @Cash.Proof.cLeaf ℝ qq7 qq70 (⟨0, 100000, 0⟩) (⟨100000, 0, 0⟩) rfl
                                                       have qq1454 := @Cash.Proof.both ℝ _ qq1016 qq776 qq1318 qq1330 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1452 qq1453 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1455 := @Cash.Proof.right0 ℝ _ qq1334 qq1369 qq1018 Cash.Proof.z qq1369 qq1454 (@Cash.Proof.azl ℝ qq7 qq1369)
                                                       have qq1456 := @Cash.Proof.right1 ℝ _ qq1413 qq1386 qq1018 qq1369 (Cash.Proof.node qq1413 qq1369) qq1455 (@Cash.Proof.aj ℝ qq7 qq1413 qq1369)
                                                       have qq1457 := Cash.Proof.both _ _ _ _ _ _ _ qq1449 qq1456 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq1458 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1438 qq1439) qq1457 (@Cash.Proof.aj ℝ _ _ _)
                                                       let qq1459 := Cash.Proof.node qq1202 qq289
                                                       have qq1460 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq289 qq1202) (@Cash.Proof.aj ℝ qq7 qq1459 qq952)
                                                       let qq1461 := Cash.Proof.node qq1459 qq952
                                                       have qq1462 := Cash.Proof.left0 _ _ _ _ _ qq1460 (@Cash.Proof.aj ℝ qq7 qq1461 qq372)
                                                       let qq1463 := Cash.Proof.node qq267 qq1124
                                                       let qq1464 := Cash.Proof.node qq1461 qq372
                                                       have qq1465 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq267 qq1124) qq1462 (@Cash.Proof.aj ℝ qq7 qq1463 qq1464)
                                                       have qq1466 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 15788948767580796403200000000, 17856⟩)
                                                         (⟨0, 227786381062400000000, 17856⟩) (⟨0, 15788948995367177465600000000, 17856⟩) rfl
                                                       have qq1467 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 15788948995367177465600000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1394
                                                       have qq1468 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 15788948995367177465600000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1394) (Cash.Proof.node qq1463 qq1464)
                                                       have qq1469 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1466 qq1467) qq1465 qq1468
                                                       let qq1470 := Cash.Proof.node qq1078 qq998
                                                       have qq1471 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq998 qq1078) (@Cash.Proof.aj ℝ qq7 qq924 qq1470)
                                                       let qq1472 := Cash.Proof.node qq924 qq1470
                                                       have qq1473 := Cash.Proof.right1 _ _ _ _ _ qq1471 (@Cash.Proof.aj ℝ qq7 qq1424 qq1472)
                                                       have qq1474 := @Cash.Proof.aj ℝ qq7 qq1315 (Cash.Proof.node qq1424 qq1472)
                                                       have qq1475 := Cash.Proof.both _ _ _ _ _ _ _ qq1469 (Cash.Proof.right1 _ _ _ _ _ qq1473 qq1474) (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq1476 := Cash.Proof.both _ _ _ _ _ _ _ qq1458 qq1475 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq1478 := @Cash.Proof.hpos ℝ qq7 (⟨50000000, 0, 34657358⟩) rfl
                                                       have qq1479 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                       have qq1480 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                       have qq1481 := Cash.L.log2Lower _ _ qq191 (Cash.Proof.left0 _ _ _ _ _ qq1479 qq1480)
                                                       have qq1482 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq1483 := Cash.Proof.both _ _ _ _ _ _ _ qq1479 qq1482 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1484 := Cash.L.negD _ _ 1 qq1483 (Cash.L.packD _ _ qq1481)
                                                       have qq1485 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                                       have qq1486 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq196 rfl
                                                       have qq1487 := Cash.Proof.mulL _ _ _ _ _ _ qq1485 qq1486 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq1488 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                       have qq1489 := Cash.Proof.both _ _ _ _ _ _ _ qq498 qq1488 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1490 := Cash.L.negD _ _ _ qq1489 (Cash.L.posScaleD _ _ _ 2 qq1478 qq1487 qq1484)
                                                       have qq1491 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq1490
                                                       have qq1492 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10944065471302592124840187008, 0, 17856⟩) (⟨0, 10944065471302592124840187008, 17856⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                                       have qq1493 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨10944065471302592124840187008, 0, 17856⟩) (⟨15788948995367177465600000000, 0, 17856⟩) qq196 rfl
                                                       have qq1494 := Cash.Proof.mulL _ _ _ _ _ _ qq1492 qq1493 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq1495 := @Cash.Proof.aLeaf ℝ qq7 qq339 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1496 := @Cash.Proof.cLeaf ℝ qq7 qq339 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let qq1497 := Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps
                                                       let qq1498 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1497
                                                       have qq1499 := Cash.Proof.left0 _ _ _ _ _ qq1496 (@Cash.Proof.azl ℝ qq7 qq1498)
                                                       have qq1500 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq30) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq28) qq157 qq1495 qq1499
                                                       have qq1501 := @Cash.Proof.cLeaf ℝ qq7 qq1497 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq1502 := Cash.Proof.both _ _ _ _ _ _ _ qq1496 qq1501 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1503 := Cash.L.negD _ _ 4 qq1502 (Cash.L.packD _ _ qq1500)
                                                       have qq1504 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq339) rfl
                                                       have qq1505 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq1497) rfl
                                                       have qq1506 := Cash.Proof.mulL _ _ _ _ _ _ qq1504 qq1505 (@Cash.Proof.aj ℝ _ qq340 _)
                                                       have qq1507 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq1506 qq1503
                                                       have qq1508 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq340 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1497)) Cash.Proof.Kind.eq qq1507
                                                       have qq1509 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq339) rfl
                                                       have qq1510 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1497) rfl
                                                       have qq1511 := Cash.Proof.mulL _ _ _ _ _ _ qq1509 qq1510 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq1512 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq1491 qq201 qq1494) (Cash.Proof.heqMul _ _ _ qq1508 qq1511) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                         (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                       have qq1513 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq386
                                                       let qq1514 := Cash.Proof.pre (Cash.L.Lg qq386) 1 Cash.Proof.eps
                                                       have qq1515 := @Cash.Proof.aLeaf ℝ qq7 qq1514 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1516 := @Cash.Proof.cLeaf ℝ qq7 qq1514 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1517 := @Cash.Proof.left1 ℝ _ qq754 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1514) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1514) Cash.Proof.z qq754 qq1516 (@Cash.Proof.azr ℝ qq7 qq754)
                                                       have qq1518 := Cash.L.sqLinked _ _ _ _ _ _ qq1513 qq744 qq721 qq1515 qq1517
                                                       have qq1519 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨199999, 0, 0⟩) (⟨199999, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq746) rfl
                                                       have qq1520 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨199999, 0, 0⟩) (⟨0, 399998, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1514) (@Eq.refl Bool true)
                                                       let qq1521 := Cash.Proof.leaf ⟨199999, 0, 0⟩ qq746
                                                       let qq1522 := Cash.Proof.leaf ⟨0, 399998, 0⟩ qq1514
                                                       have qq1523 := Cash.Proof.mulL _ _ _ _ _ _ qq1519 qq1520 (@Cash.Proof.aj ℝ qq7 qq1521 qq1522)
                                                       have qq1524 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1518)) qq1523
                                                       have qq1525 := @Cash.Proof.aLeaf ℝ qq7 qq859 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1526 := @Cash.Proof.cLeaf ℝ qq7 qq859 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let qq1527 := Cash.Proof.pre (Cash.L.Lg qq40) 1 Cash.Proof.eps
                                                       let qq1528 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1527
                                                       have qq1529 := Cash.Proof.left0 _ _ _ _ _ qq1526 (@Cash.Proof.azl ℝ qq7 qq1528)
                                                       have qq1530 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq42) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq40) qq142 qq1525 qq1529
                                                       have qq1531 := @Cash.Proof.cLeaf ℝ qq7 qq1527 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq1532 := Cash.Proof.both _ _ _ _ _ _ _ qq1526 qq1531 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1533 := Cash.L.negD _ _ 4 qq1532 (Cash.L.packD _ _ qq1530)
                                                       have qq1534 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq859) rfl
                                                       have qq1535 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq1527) rfl
                                                       have qq1536 := Cash.Proof.mulL _ _ _ _ _ _ qq1534 qq1535 (@Cash.Proof.aj ℝ _ qq864 _)
                                                       have qq1537 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq1536 qq1533
                                                       have qq1538 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq864 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1527)) Cash.Proof.Kind.eq qq1537
                                                       have qq1539 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq859) rfl
                                                       have qq1540 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1024, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1527) rfl
                                                       have qq1541 := Cash.Proof.mulL _ _ _ _ _ _ qq1539 qq1540 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq1542 := Cash.Proof.hadd _ _ _ _ _ qq1524 (Cash.Proof.heqMul _ _ _ qq1538 qq1541) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ qq1521 qq1522 _ _ _
                                                         (@Cash.Proof.aj ℝ _ qq1521 _) (@Cash.Proof.aj ℝ _ _ qq1522)) (@Cash.Proof.aj ℝ _ _ _))
                                                       have qq1543 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq449
                                                       have qq1544 := @Cash.Proof.aLeaf ℝ qq7 qq552 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1545 := @Cash.Proof.cLeaf ℝ qq7 qq552 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let qq1546 := Cash.Proof.pre (Cash.L.Lg qq449) 1 Cash.Proof.eps
                                                       let qq1547 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1546
                                                       have qq1548 := Cash.Proof.left0 _ _ _ _ _ qq1545 (@Cash.Proof.azl ℝ qq7 qq1547)
                                                       have qq1549 := Cash.L.sqLinked _ _ _ _ _ _ qq453 qq1543 qq564 qq1544 qq1548
                                                       have qq1550 := @Cash.Proof.cLeaf ℝ qq7 qq1546 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq1551 := Cash.Proof.both _ _ _ _ _ _ _ qq1545 qq1550 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1552 := Cash.L.negD _ _ 4 qq1551 (Cash.L.packD _ _ qq1549)
                                                       have qq1553 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq552) rfl
                                                       have qq1554 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq1546) rfl
                                                       have qq1555 := Cash.Proof.mulL _ _ _ _ _ _ qq1553 qq1554 (@Cash.Proof.aj ℝ _ qq553 _)
                                                       have qq1556 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq1555 qq1552
                                                       have qq1557 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq553 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1546)) Cash.Proof.Kind.eq qq1556
                                                       have qq1558 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16383918080000, 0⟩) (⟨0, 16383918080000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq552) rfl
                                                       have qq1559 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16383918080000, 0⟩) (⟨8191959040000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1546) rfl
                                                       have qq1560 := Cash.Proof.mulL _ _ _ _ _ _ qq1558 qq1559 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq1561 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1542 (Cash.Proof.heqMul _ _ _ qq1557 qq1560) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                         (@Cash.Proof.left0 ℝ _ _ qq1522 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ qq1522)) (@Cash.Proof.aj ℝ _ _ _))
                                                       let qq1562 := Cash.Proof.leaf ⟨0, 64, 0⟩ qq339
                                                       let qq1563 := Cash.Proof.leaf ⟨0, 1024, 0⟩ qq859
                                                       let qq1564 := Cash.Proof.node qq1562 qq1563
                                                       have qq1565 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 10944065471302592124840187008, 17856⟩ Cash.Proof.eps) qq1564
                                                       have qq1566 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1562 qq1563) qq1565
                                                       let qq1567 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 10944065471302592124840187008, 17856⟩ Cash.Proof.eps) qq1564
                                                       let qq1568 := Cash.Proof.leaf ⟨0, 16383918080000, 0⟩ qq552
                                                       have qq1569 := Cash.Proof.right0 _ _ _ _ _ qq1566 (@Cash.Proof.aj ℝ qq7 qq1567 qq1568)
                                                       let qq1570 := Cash.Proof.node (Cash.Proof.leaf ⟨15788948995367177465600000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                         (Cash.Proof.leaf ⟨32, 0, 0⟩ qq1497)
                                                       let qq1571 := Cash.Proof.node (Cash.Proof.node qq1521 (Cash.Proof.leaf ⟨512, 0, 0⟩ qq1527)) (Cash.Proof.leaf ⟨8191959040000, 0, 0⟩ qq1546)
                                                       let qq1572 := Cash.Proof.node qq1570 qq1571
                                                       have qq1573 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1570 qq1571) (@Cash.Proof.aj ℝ qq7 qq1572 qq1522)
                                                       have qq1574 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1567 qq1568) (Cash.Proof.node qq1572 qq1522)
                                                       have qq1575 := Cash.Proof.both _ _ _ _ _ _ _ qq1569 qq1573 qq1574
                                                       have qq1576 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq1512 qq1561 qq1575
                                                       have qq1577 := @Cash.Proof.aLeaf ℝ qq7 qq815 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1578 := @Cash.Proof.cLeaf ℝ qq7 qq815 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1579 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1360)
                                                       have qq1580 := Cash.L.sqLinked _ _ _ _ _ _ qq811 qq1358 qq697 qq1577 (Cash.Proof.left0 _ _ _ _ _ qq1578 qq1579)
                                                       have qq1581 := @Cash.Proof.cLeaf ℝ qq7 qq1360 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq1582 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq815) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1360) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq815) (Cash.Proof.leaf
                                                         ⟨0, 1, 0⟩ qq1360) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1578 qq1581 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1583 := Cash.L.negD _ _ 4 qq1582 (Cash.L.packD _ _ qq1580)
                                                       have qq1584 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq815) rfl
                                                       have qq1585 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq1360) rfl
                                                       let qq1586 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1360
                                                       have qq1587 := Cash.Proof.mulL _ _ _ _ _ _ qq1584 qq1585 (@Cash.Proof.aj ℝ qq7 qq816 qq1586)
                                                       have qq1588 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq1587 qq1583
                                                       have qq1589 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq816 qq1586) Cash.Proof.Kind.eq qq1588
                                                       have qq1590 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 12799936, 0⟩) (⟨0, 12799936, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq815) rfl
                                                       have qq1591 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 12799936, 0⟩) (⟨6399968, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1360) rfl
                                                       let qq1592 := Cash.Proof.leaf ⟨0, 12799936, 0⟩ qq815
                                                       let qq1593 := Cash.Proof.leaf ⟨6399968, 0, 0⟩ qq1360
                                                       have qq1594 := Cash.Proof.mulL _ _ _ _ _ _ qq1590 qq1591 (@Cash.Proof.aj ℝ qq7 qq1592 qq1593)
                                                       let qq1596 := Cash.Proof.node (Cash.Proof.node qq1087 qq553) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1222)
                                                       have qq1597 := @Cash.Proof.cLeaf ℝ qq7 qq1086 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq1598 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1086) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq552) qq1087 qq553 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1597 qq556
                                                         (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1599 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1222)
                                                       have qq1600 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1082 qq453 qq1220 qq584 (@Cash.Proof.aj ℝ qq7 qq1087 qq553) (Cash.Proof.left0 _ _ _ _ _ qq1598 qq1599)
                                                       have qq1601 := @Cash.L.weaken ℝ _ qq439 1 3 rfl (Cash.L.refute _ _ qq586)
                                                       have qq1602 := @Cash.Proof.cLeaf ℝ qq7 qq1222 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq1603 := @Cash.Proof.cLeaf ℝ qq7 qq1086 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq1604 := @Cash.Proof.cLeaf ℝ qq7 qq552 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq1605 := @Cash.Proof.both ℝ _ qq1087 qq553 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1086) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq552) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1603 qq1604
                                                         (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1606 := Cash.Proof.both _ _ _ _ _ _ _ qq1605 qq1602 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1608 := fun (qq1595 : Cash.L.D qq1596 3) => Cash.L.orClash _ _ _ _ qq1600 qq1601 (Cash.L.negD _ _ _ qq1606 qq1595)
                                                       have qq1609 := @Cash.L.unpackD ℝ qq7 qq1596 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1608)
                                                       have qq1610 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1023994880000, 0⟩) (⟨1023994880000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1222) rfl
                                                       have qq1611 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1023994880000, 0⟩) (⟨0, 1023994880000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1086) rfl
                                                       have qq1612 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1023994880000, 0⟩) (⟨0, 1023994880000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq552) rfl
                                                       let qq1613 := Cash.Proof.leaf ⟨0, 1023994880000, 0⟩ qq1086
                                                       let qq1614 := Cash.Proof.leaf ⟨0, 1023994880000, 0⟩ qq552
                                                       have qq1615 := Cash.Proof.mulL _ _ _ _ _ _ qq1611 qq1612 (@Cash.Proof.aj ℝ qq7 qq1613 qq1614)
                                                       let qq1616 := Cash.Proof.leaf ⟨1023994880000, 0, 0⟩ qq1222
                                                       have qq1617 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1613 qq1614) qq1616
                                                       have qq1618 := Cash.Proof.heqMul _ _ _ qq1609 (Cash.Proof.mulL _ _ _ _ _ _ qq1615 qq1610 qq1617)
                                                       have qq1619 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1589 qq1594) qq1618 (@Cash.Proof.both ℝ _ qq1592 qq1593 _ qq1616 _ _ _ (@Cash.Proof.aj ℝ _ qq1592 _)
                                                         (@Cash.Proof.aj ℝ _ qq1593 qq1616) (@Cash.Proof.aj ℝ _ _ _))
                                                       let qq1620 := Cash.Proof.node qq1592 qq1563
                                                       have qq1621 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq1563 qq1592) (@Cash.Proof.aj ℝ qq7 qq1562 qq1620)
                                                       let qq1622 := Cash.Proof.node qq1562 qq1620
                                                       have qq1623 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 10944065471302592124840187008, 17856⟩ Cash.Proof.eps) qq1622
                                                       have qq1624 := @Cash.Proof.aLeaf ℝ qq7 qq552 (⟨0, 16383918080000, 0⟩) (⟨0, 1023994880000, 0⟩) (⟨0, 17407912960000, 0⟩) rfl
                                                       let qq1625 := Cash.Proof.leaf ⟨0, 17407912960000, 0⟩ qq552
                                                       have qq1626 := Cash.Proof.right1 _ _ _ _ _ qq1624 (@Cash.Proof.aj ℝ qq7 qq1613 qq1625)
                                                       let qq1627 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 10944065471302592124840187008, 17856⟩ Cash.Proof.eps) qq1622
                                                       let qq1628 := Cash.Proof.node qq1613 qq1625
                                                       have qq1629 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1621 qq1623) qq1626 (@Cash.Proof.aj ℝ qq7 qq1627 qq1628)
                                                       let qq1630 := Cash.Proof.node qq1593 qq1616
                                                       let qq1631 := Cash.Proof.node qq1572 qq1630
                                                       have qq1632 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1572 qq1630) (@Cash.Proof.aj ℝ qq7 qq1631 qq1522)
                                                       have qq1633 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1627 qq1628) (Cash.Proof.node qq1631 qq1522)
                                                       have qq1634 := Cash.Proof.both _ _ _ _ _ _ _ qq1629 qq1632 qq1633
                                                       have qq1635 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq1576 qq1619 qq1634
                                                       have qq1636 := @Cash.Proof.aLeaf ℝ qq7 qq72 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1637 := @Cash.Proof.cLeaf ℝ qq7 qq72 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1638 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq72) qq252 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq72) Cash.Proof.z qq252 qq1637 (@Cash.Proof.azl ℝ qq7 qq252)
                                                       have qq1639 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq58) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq56) qq122 qq1636 qq1638
                                                       have qq1640 := @Cash.Proof.cLeaf ℝ qq7 qq250 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq1641 := Cash.Proof.both _ _ _ _ _ _ _ qq1637 qq1640 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1642 := Cash.L.negD _ _ 4 qq1641 (Cash.L.packD _ _ qq1639)
                                                       have qq1643 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq72) rfl
                                                       have qq1644 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq250) rfl
                                                       have qq1645 := Cash.Proof.mulL _ _ _ _ _ _ qq1643 qq1644 (@Cash.Proof.aj ℝ _ qq73 _)
                                                       have qq1646 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq1645 qq1642
                                                       have qq1647 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq73 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq250)) Cash.Proof.Kind.eq qq1646
                                                       have qq1648 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 65536, 0⟩) (⟨0, 65536, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq72) rfl
                                                       have qq1649 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 65536, 0⟩) (⟨32768, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq250) rfl
                                                       have qq1650 := Cash.Proof.mulL _ _ _ _ _ _ qq1648 qq1649 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq1651 := @Cash.Proof.aLeaf ℝ qq7 qq1546 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1652 := @Cash.Proof.cLeaf ℝ qq7 qq1546 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1653 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1114)
                                                       have qq1654 := Cash.L.sqLinked _ _ _ _ _ _ qq1543 qq1112 qq568 qq1651 (Cash.Proof.left0 _ _ _ _ _ qq1652 qq1653)
                                                       have qq1655 := @Cash.Proof.cLeaf ℝ qq7 qq1114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq1656 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1546) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1114) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1546) (Cash.Proof.leaf
                                                         ⟨0, 1, 0⟩ qq1114) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1652 qq1655 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1657 := Cash.L.negD _ _ 4 qq1656 (Cash.L.packD _ _ qq1654)
                                                       have qq1658 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1546) rfl
                                                       have qq1659 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq1114) rfl
                                                       let qq1660 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1114
                                                       have qq1661 := Cash.Proof.mulL _ _ _ _ _ _ qq1658 qq1659 (@Cash.Proof.aj ℝ qq7 qq1547 qq1660)
                                                       have qq1662 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq1661 qq1657
                                                       have qq1663 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq1547 qq1660) Cash.Proof.Kind.eq qq1662
                                                       have qq1664 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8191959040000, 0⟩) (⟨0, 8191959040000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1546) rfl
                                                       have qq1665 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8191959040000, 0⟩) (⟨4095979520000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1114) rfl
                                                       let qq1666 := Cash.Proof.leaf ⟨0, 8191959040000, 0⟩ qq1546
                                                       let qq1667 := Cash.Proof.leaf ⟨4095979520000, 0, 0⟩ qq1114
                                                       have qq1668 := Cash.Proof.mulL _ _ _ _ _ _ qq1664 qq1665 (@Cash.Proof.aj ℝ qq7 qq1666 qq1667)
                                                       have qq1669 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1647 qq1650) (Cash.Proof.heqMul _ _ _ qq1663 qq1668) (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                         (@Cash.Proof.right1 ℝ _ qq1666 qq1667 _ _ _ (@Cash.Proof.aj ℝ _ _ qq1667) (@Cash.Proof.aj ℝ _ qq1666 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                       have qq1670 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq431
                                                       have qq1671 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq429
                                                       let qq1672 := Cash.Proof.pre (Cash.L.Lg qq431) 1 Cash.Proof.eps
                                                       have qq1673 := @Cash.Proof.aLeaf ℝ qq7 qq1672 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1674 := @Cash.Proof.cLeaf ℝ qq7 qq1672 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let qq1675 := Cash.Proof.pre (Cash.L.Lg qq429) 1 Cash.Proof.eps
                                                       let qq1676 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1675
                                                       have qq1677 := Cash.Proof.left1 _ _ _ _ _ qq1674 (@Cash.Proof.azr ℝ qq7 qq1676)
                                                       have qq1678 := Cash.L.sqLinked _ _ _ _ _ _ qq1670 qq1671 qq606 qq1673 qq1677
                                                       have qq1679 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨31999840000, 0, 0⟩) (⟨31999840000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1675) (@Eq.refl Bool true)
                                                       have qq1680 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨31999840000, 0, 0⟩) (⟨0, 63999680000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1672) (@Eq.refl Bool true)
                                                       let qq1681 := Cash.Proof.leaf ⟨31999840000, 0, 0⟩ qq1675
                                                       let qq1682 := Cash.Proof.leaf ⟨0, 63999680000, 0⟩ qq1672
                                                       have qq1683 := Cash.Proof.mulL _ _ _ _ _ _ qq1679 qq1680 (@Cash.Proof.aj ℝ qq7 qq1681 qq1682)
                                                       have qq1684 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1678)) qq1683
                                                       let qq1685 := Cash.Proof.node (Cash.Proof.leaf ⟨32768, 0, 0⟩ qq250) qq1667
                                                       let qq1686 := Cash.Proof.node qq1685 qq1681
                                                       have qq1687 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1685 qq1681) (@Cash.Proof.aj ℝ qq7 qq1666 qq1686)
                                                       let qq1688 := Cash.Proof.node qq1666 qq1686
                                                       have qq1689 := Cash.Proof.right0 _ _ _ _ _ qq1687 (@Cash.Proof.aj ℝ qq7 qq1688 qq1682)
                                                       have qq1690 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 65536, 0⟩ qq72) (Cash.Proof.node qq1688 qq1682)
                                                       have qq1691 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1669 qq1684 (Cash.Proof.left1 _ _ _ _ _ qq1689 qq1690)
                                                       have qq1692 := @Cash.Proof.aLeaf ℝ qq7 qq247 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1693 := @Cash.Proof.cLeaf ℝ qq7 qq247 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1694 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1194)
                                                       have qq1695 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq54) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq52) qq127 qq1692
                                                         (Cash.Proof.left0 _ _ _ _ _ qq1693 qq1694)
                                                       have qq1696 := @Cash.Proof.cLeaf ℝ qq7 qq1194 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq1697 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq247) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1194) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq247) (Cash.Proof.leaf
                                                         ⟨0, 1, 0⟩ qq1194) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1693 qq1696 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1698 := Cash.L.negD _ _ 4 qq1697 (Cash.L.packD _ _ qq1695)
                                                       have qq1699 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq247) rfl
                                                       have qq1700 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq1194) rfl
                                                       let qq1701 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1194
                                                       have qq1702 := Cash.Proof.mulL _ _ _ _ _ _ qq1699 qq1700 (@Cash.Proof.aj ℝ qq7 qq248 qq1701)
                                                       have qq1703 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq1702 qq1698
                                                       have qq1704 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq248 qq1701) Cash.Proof.Kind.eq qq1703
                                                       have qq1705 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32768, 0⟩) (⟨0, 32768, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq247) rfl
                                                       have qq1706 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32768, 0⟩) (⟨16384, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1194) rfl
                                                       let qq1707 := Cash.Proof.leaf ⟨0, 32768, 0⟩ qq247
                                                       let qq1708 := Cash.Proof.leaf ⟨16384, 0, 0⟩ qq1194
                                                       have qq1709 := Cash.Proof.mulL _ _ _ _ _ _ qq1705 qq1706 (@Cash.Proof.aj ℝ qq7 qq1707 qq1708)
                                                       let qq1710 := Cash.Proof.pre (Cash.L.Lg qq36) 1 Cash.Proof.eps
                                                       have qq1711 := @Cash.Proof.aLeaf ℝ qq7 qq1710 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1712 := @Cash.Proof.cLeaf ℝ qq7 qq1710 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1713 := @Cash.Proof.left1 ℝ _ qq275 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1710) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1710) Cash.Proof.z qq275 qq1712 (@Cash.Proof.azr ℝ qq7 qq275)
                                                       have qq1714 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq36) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq34) qq149 qq1711 qq1713
                                                       have qq1715 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq273) rfl
                                                       have qq1716 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1710) (@Eq.refl Bool true)
                                                       let qq1717 := Cash.Proof.leaf ⟨128, 0, 0⟩ qq273
                                                       let qq1718 := Cash.Proof.leaf ⟨0, 256, 0⟩ qq1710
                                                       have qq1719 := Cash.Proof.mulL _ _ _ _ _ _ qq1715 qq1716 (@Cash.Proof.aj ℝ qq7 qq1717 qq1718)
                                                       have qq1720 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1714)) qq1719
                                                       have qq1721 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1704 qq1709) qq1720 (@Cash.Proof.left1 ℝ _ qq1707 qq1708 _ _ _ (@Cash.Proof.right0 ℝ _ qq1717 qq1718 qq1708 _ _
                                                         (@Cash.Proof.aj ℝ _ qq1708 qq1717) (@Cash.Proof.aj ℝ _ _ qq1718)) (@Cash.Proof.aj ℝ _ qq1707 _))
                                                       let qq1723 := Cash.Proof.node (Cash.Proof.node qq319 qq653) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq944)
                                                       have qq1724 := @Cash.Proof.cLeaf ℝ qq7 qq318 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq1725 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq318) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq652) qq319 qq653 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1724 qq793
                                                         (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1726 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq944)
                                                       have qq1727 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq312 qq418 qq943 qq685 (@Cash.Proof.aj ℝ qq7 qq319 qq653) (Cash.Proof.left0 _ _ _ _ _ qq1725 qq1726)
                                                       have qq1728 := @Cash.L.weaken ℝ _ qq402 1 3 rfl (Cash.L.refute _ _ qq687)
                                                       have qq1729 := @Cash.Proof.cLeaf ℝ qq7 qq944 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq1730 := @Cash.Proof.cLeaf ℝ qq7 qq318 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq1731 := @Cash.Proof.both ℝ _ qq319 qq653 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq318) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq652) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1730 qq1289
                                                         (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1732 := Cash.Proof.both _ _ _ _ _ _ _ qq1731 qq1729 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1734 := fun (qq1722 : Cash.L.D qq1723 3) => Cash.L.orClash _ _ _ _ qq1727 qq1728 (Cash.L.negD _ _ _ qq1732 qq1722)
                                                       have qq1735 := @Cash.L.unpackD ℝ qq7 qq1723 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1734)
                                                       have qq1736 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 51199744, 0⟩) (⟨51199744, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq944) rfl
                                                       have qq1737 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 51199744, 0⟩) (⟨0, 51199744, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq318) rfl
                                                       have qq1738 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 51199744, 0⟩) (⟨0, 51199744, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq652) rfl
                                                       let qq1739 := Cash.Proof.leaf ⟨0, 51199744, 0⟩ qq318
                                                       let qq1740 := Cash.Proof.leaf ⟨0, 51199744, 0⟩ qq652
                                                       have qq1741 := Cash.Proof.mulL _ _ _ _ _ _ qq1737 qq1738 (@Cash.Proof.aj ℝ qq7 qq1739 qq1740)
                                                       let qq1742 := Cash.Proof.leaf ⟨51199744, 0, 0⟩ qq944
                                                       have qq1743 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1739 qq1740) qq1742
                                                       have qq1744 := Cash.Proof.heqMul _ _ _ qq1735 (Cash.Proof.mulL _ _ _ _ _ _ qq1741 qq1736 qq1743)
                                                       have qq1745 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1721 qq1744 (@Cash.Proof.both ℝ _ qq1707 _ _ qq1742 _ _ _ (@Cash.Proof.right0 ℝ _ qq1739 qq1740 qq1707 _ _
                                                         (@Cash.Proof.aj ℝ _ qq1707 qq1739) (@Cash.Proof.aj ℝ _ _ qq1740)) (@Cash.Proof.left0 ℝ _ _ qq1718 qq1742 _ _ (@Cash.Proof.aj ℝ _ _ qq1742) (@Cash.Proof.aj ℝ _ _ qq1718))
                                                         (@Cash.Proof.aj ℝ _ _ _))
                                                       let qq1746 := Cash.Proof.pre (Cash.L.Lg qq18) 1 Cash.Proof.eps
                                                       have qq1747 := @Cash.Proof.aLeaf ℝ qq7 qq1746 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1748 := @Cash.Proof.cLeaf ℝ qq7 qq1746 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let qq1749 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq1746
                                                       let qq1750 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq1746
                                                       have qq1751 := @Cash.Proof.left1 ℝ _ qq11 qq1749 qq1750 Cash.Proof.z qq11 qq1748 (@Cash.Proof.azr ℝ qq7 qq11)
                                                       have qq1752 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq18) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq9) qq173 qq1747 qq1751
                                                       have qq1753 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq392
                                                       have qq1754 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq390
                                                       let qq1755 := Cash.Proof.pre (Cash.L.Lg qq392) 1 Cash.Proof.eps
                                                       have qq1756 := @Cash.Proof.aLeaf ℝ qq7 qq1755 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1757 := @Cash.Proof.cLeaf ℝ qq7 qq1755 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let qq1758 := Cash.Proof.pre (Cash.L.Lg qq390) 1 Cash.Proof.eps
                                                       let qq1759 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1758
                                                       have qq1760 := Cash.Proof.left1 _ _ _ _ _ qq1757 (@Cash.Proof.azr ℝ qq7 qq1759)
                                                       have qq1761 := Cash.L.sqLinked _ _ _ _ _ _ qq1753 qq1754 qq709 qq1756 qq1760
                                                       have qq1762 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1599992, 0, 0⟩) (⟨1599992, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1758) (@Eq.refl Bool true)
                                                       have qq1763 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1599992, 0, 0⟩) (⟨0, 3199984, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1755) (@Eq.refl Bool true)
                                                       let qq1764 := Cash.Proof.leaf ⟨1599992, 0, 0⟩ qq1758
                                                       let qq1765 := Cash.Proof.leaf ⟨0, 3199984, 0⟩ qq1755
                                                       have qq1766 := Cash.Proof.mulL _ _ _ _ _ _ qq1762 qq1763 (@Cash.Proof.aj ℝ qq7 qq1764 qq1765)
                                                       have qq1767 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1761)) qq1766
                                                       have qq1768 := Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1752)) qq1767 (@Cash.Proof.both ℝ _ qq11 qq1749 qq1764 qq1765 _ _ _ (@Cash.Proof.aj ℝ _ qq11 qq1764)
                                                         (@Cash.Proof.aj ℝ _ qq1749 qq1765) (@Cash.Proof.aj ℝ _ _ _))
                                                       let qq1769 := Cash.Proof.node (Cash.Proof.node qq1708 qq1717) qq1742
                                                       let qq1770 := Cash.Proof.node qq11 qq1764
                                                       let qq1771 := Cash.Proof.node qq1718 qq1765
                                                       have qq1772 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1718 qq1765) (@Cash.Proof.aj ℝ qq7 qq1749 qq1771)
                                                       let qq1773 := Cash.Proof.node qq1769 qq1770
                                                       let qq1774 := Cash.Proof.node qq1749 qq1771
                                                       have qq1775 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1769 qq1770) qq1772 (@Cash.Proof.aj ℝ qq7 qq1773 qq1774)
                                                       let qq1776 := Cash.Proof.node qq1707 qq1739
                                                       have qq1777 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1776 qq1740) (Cash.Proof.node qq1773 qq1774)
                                                       have qq1778 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1745 qq1768 (Cash.Proof.left1 _ _ _ _ _ qq1775 qq1777)
                                                       have qq1779 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq435
                                                       let qq1780 := Cash.Proof.pre (Cash.L.Lg qq435) 1 Cash.Proof.eps
                                                       have qq1781 := @Cash.Proof.aLeaf ℝ qq7 qq1780 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1782 := @Cash.Proof.cLeaf ℝ qq7 qq1780 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1783 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq362)
                                                       have qq1784 := Cash.L.sqLinked _ _ _ _ _ _ qq1779 qq357 qq596 qq1781 (Cash.Proof.left1 _ _ _ _ _ qq1782 qq1783)
                                                       have qq1785 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨255998720000, 0, 0⟩) (⟨255998720000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq362) rfl
                                                       have qq1786 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨255998720000, 0, 0⟩) (⟨0, 511997440000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1780) (@Eq.refl Bool true)
                                                       let qq1787 := Cash.Proof.leaf ⟨255998720000, 0, 0⟩ qq362
                                                       let qq1788 := Cash.Proof.leaf ⟨0, 511997440000, 0⟩ qq1780
                                                       have qq1789 := Cash.Proof.mulL _ _ _ _ _ _ qq1785 qq1786 (@Cash.Proof.aj ℝ qq7 qq1787 qq1788)
                                                       have qq1790 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1784)) qq1789
                                                       let qq1792 := Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps
                                                       let qq1793 := Cash.Proof.node qq73 (Cash.Proof.node qq1528 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1792))
                                                       have qq1794 := @Cash.Proof.cLeaf ℝ qq7 qq1527 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       let qq1795 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1792
                                                       have qq1796 := Cash.Proof.left0 _ _ _ _ _ qq1794 (@Cash.Proof.azl ℝ qq7 qq1795)
                                                       have qq1797 := Cash.Proof.both _ _ _ _ _ _ _ qq253 qq1796 (@Cash.Proof.azl ℝ qq7 qq1795)
                                                       have qq1798 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq40) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq58)
                                                         (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq38) qq144 (@Cash.Proof.ajs ℝ qq7 qq1528 qq73) qq1797
                                                       have qq1800 := @Cash.Proof.cLeaf ℝ qq7 qq1792 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq1801 := Cash.Proof.both _ _ _ _ _ _ _ qq1531 qq1800 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1802 := Cash.Proof.both _ _ _ _ _ _ _ qq870 qq1801 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1806 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq72) rfl
                                                       have qq1807 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1527) rfl
                                                       have qq1808 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1792) rfl
                                                       have qq1809 := Cash.Proof.mulL _ _ _ _ _ _ qq1807 qq1808 (@Cash.Proof.aj ℝ _ _ _)
                                                       let qq1810 := Cash.Proof.leaf ⟨0, 512, 0⟩ qq72
                                                       let qq1811 := Cash.Proof.leaf ⟨0, 512, 0⟩ qq1527
                                                       let qq1812 := Cash.Proof.leaf ⟨512, 0, 0⟩ qq1792
                                                       have qq1813 := @Cash.Proof.aj ℝ qq7 qq1810 (Cash.Proof.node qq1811 qq1812)
                                                       let qq1815 := Cash.Proof.node qq1787 qq1812
                                                       have qq1816 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1787 qq1812) (@Cash.Proof.aj ℝ qq7 qq1811 qq1815)
                                                       let qq1817 := Cash.Proof.node qq1811 qq1815
                                                       have qq1818 := Cash.Proof.left0 _ _ _ _ _ qq1816 (@Cash.Proof.aj ℝ qq7 qq1817 qq1788)
                                                       have qq1819 := @Cash.Proof.aj ℝ qq7 qq1810 (Cash.Proof.node qq1817 qq1788)
                                                       let qq1821 := Cash.Proof.node qq1810 qq1740
                                                       have qq1822 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq1740 qq1810) (@Cash.Proof.aj ℝ qq7 qq1776 qq1821)
                                                       let qq1823 := Cash.Proof.node qq1773 qq1815
                                                       have qq1824 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1773 qq1815) (@Cash.Proof.aj ℝ qq7 qq1811 qq1823)
                                                       let qq1825 := Cash.Proof.node qq1811 qq1823
                                                       let qq1826 := Cash.Proof.node qq1788 qq1774
                                                       have qq1827 := Cash.Proof.both _ _ _ _ _ _ _ qq1824 (@Cash.Proof.ajs ℝ qq7 qq1774 qq1788) (@Cash.Proof.aj ℝ qq7 qq1825 qq1826)
                                                       have qq1828 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1776 qq1821) (Cash.Proof.node qq1825 qq1826)
                                                       have qq1829 := Cash.Proof.both _ _ _ _ _ _ _ qq1822 qq1827 qq1828
                                                       have qq1831 := @Cash.Proof.aLeaf ℝ qq7 qq72 (⟨0, 65536, 0⟩) (⟨0, 512, 0⟩) (⟨0, 66048, 0⟩) rfl
                                                       let qq1832 := Cash.Proof.leaf ⟨0, 66048, 0⟩ qq72
                                                       have qq1833 := Cash.Proof.right0 _ _ _ _ _ qq1831 (@Cash.Proof.aj ℝ qq7 qq1832 qq1740)
                                                       let qq1834 := Cash.Proof.node qq1832 qq1740
                                                       have qq1835 := Cash.Proof.right1 _ _ _ _ _ qq1833 (@Cash.Proof.aj ℝ qq7 qq1776 qq1834)
                                                       let qq1836 := Cash.Proof.node qq1811 qq1666
                                                       let qq1837 := Cash.Proof.node qq1686 qq1823
                                                       have qq1838 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq1666 qq1811) (@Cash.Proof.aj ℝ qq7 qq1686 qq1823) (@Cash.Proof.aj ℝ qq7 qq1836 qq1837)
                                                       let qq1839 := Cash.Proof.node qq1682 qq1788
                                                       have qq1840 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1682 qq1788) (@Cash.Proof.aj ℝ qq7 qq1839 qq1774)
                                                       let qq1841 := Cash.Proof.node qq1836 qq1837
                                                       let qq1842 := Cash.Proof.node qq1839 qq1774
                                                       have qq1843 := Cash.Proof.both _ _ _ _ _ _ _ qq1838 qq1840 (@Cash.Proof.aj ℝ qq7 qq1841 qq1842)
                                                       have qq1844 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1776 qq1834) (Cash.Proof.node qq1841 qq1842)
                                                       have qq1845 := Cash.Proof.both _ _ _ _ _ _ _ qq1835 qq1843 qq1844
                                                       have qq1847 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 10944065471302592124840187008, 17856⟩ Cash.Proof.eps) qq1707
                                                       let qq1848 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 10944065471302592124840187008, 17856⟩ Cash.Proof.eps) qq1707
                                                       have qq1849 := Cash.Proof.right0 _ _ _ _ _ qq1847 (@Cash.Proof.aj ℝ qq7 qq1848 qq1739)
                                                       let qq1850 := Cash.Proof.node qq1562 qq1832
                                                       have qq1851 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1562 qq1832) (@Cash.Proof.aj ℝ qq7 qq1850 qq1620)
                                                       let qq1852 := Cash.Proof.node qq1850 qq1620
                                                       have qq1853 := Cash.Proof.right0 _ _ _ _ _ qq1851 (@Cash.Proof.aj ℝ qq7 qq1852 qq1740)
                                                       let qq1854 := Cash.Proof.node qq1848 qq1739
                                                       let qq1855 := Cash.Proof.node qq1852 qq1740
                                                       have qq1856 := Cash.Proof.both _ _ _ _ _ _ _ qq1849 qq1853 (@Cash.Proof.aj ℝ qq7 qq1854 qq1855)
                                                       have qq1857 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1854 qq1855) qq1628
                                                       have qq1858 := @Cash.Proof.cLeaf ℝ qq7 qq1546 (⟨8191959040000, 0, 0⟩) (⟨0, 8191959040000, 0⟩) rfl
                                                       have qq1859 := @Cash.Proof.cLeaf ℝ qq7 qq1527 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
                                                       have qq1860 := @Cash.Proof.left1 ℝ _ qq1521 (Cash.Proof.leaf ⟨512, 0, 0⟩ qq1527) qq1811 Cash.Proof.z qq1521 qq1859 (@Cash.Proof.azr ℝ qq7 qq1521)
                                                       have qq1861 := Cash.Proof.both _ _ _ _ _ _ _ qq1860 qq1858 (@Cash.Proof.azr ℝ qq7 qq1521)
                                                       have qq1862 := Cash.Proof.left1 _ _ _ _ _ qq1861 (@Cash.Proof.aj ℝ qq7 qq1570 qq1521)
                                                       let qq1863 := Cash.Proof.node qq1570 qq1521
                                                       have qq1864 := Cash.Proof.left0 _ _ _ _ _ qq1862 (@Cash.Proof.aj ℝ qq7 qq1863 qq1630)
                                                       let qq1865 := Cash.Proof.node qq1863 qq1630
                                                       have qq1866 := Cash.Proof.right0 _ _ _ _ _ qq1864 (@Cash.Proof.aj ℝ qq7 qq1865 qq1837)
                                                       let qq1867 := Cash.Proof.node qq1522 qq1749
                                                       have qq1868 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1522 qq1749) (@Cash.Proof.aj ℝ qq7 qq1867 qq1771)
                                                       let qq1869 := Cash.Proof.node qq1867 qq1771
                                                       have qq1870 := Cash.Proof.right1 _ _ _ _ _ qq1868 (@Cash.Proof.aj ℝ qq7 qq1839 qq1869)
                                                       have qq1871 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1865 qq1837) (Cash.Proof.node qq1839 qq1869)
                                                       have qq1872 := Cash.Proof.both _ _ _ _ _ _ _ qq1866 qq1870 qq1871
                                                       have qq1873 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1856 qq1857) qq1872 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq1875 := @Cash.Proof.aLeaf ℝ qq7 qq365 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1876 := @Cash.Proof.cLeaf ℝ qq7 qq365 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1877 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1672)
                                                       have qq1878 := Cash.L.sqLinked _ _ _ _ _ _ qq359 qq1670 qq602 qq1875 (Cash.Proof.left0 _ _ _ _ _ qq1876 qq1877)
                                                       have qq1879 := @Cash.Proof.cLeaf ℝ qq7 qq1672 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq1880 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq365) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1672) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq365) (Cash.Proof.leaf
                                                         ⟨0, 1, 0⟩ qq1672) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1876 qq1879 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1881 := Cash.L.negD _ _ 4 qq1880 (Cash.L.packD _ _ qq1878)
                                                       have qq1882 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq365) rfl
                                                       have qq1883 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq1672) rfl
                                                       let qq1884 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1672
                                                       have qq1885 := Cash.Proof.mulL _ _ _ _ _ _ qq1882 qq1883 (@Cash.Proof.aj ℝ qq7 qq366 qq1884)
                                                       have qq1886 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq1885 qq1881
                                                       have qq1887 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq366 qq1884) Cash.Proof.Kind.eq qq1886
                                                       have qq1888 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 127999360000, 0⟩) (⟨0, 127999360000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq365) rfl
                                                       have qq1889 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 127999360000, 0⟩) (⟨63999680000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1672) rfl
                                                       let qq1890 := Cash.Proof.leaf ⟨0, 127999360000, 0⟩ qq365
                                                       let qq1891 := Cash.Proof.leaf ⟨63999680000, 0, 0⟩ qq1672
                                                       have qq1892 := Cash.Proof.mulL _ _ _ _ _ _ qq1888 qq1889 (@Cash.Proof.aj ℝ qq7 qq1890 qq1891)
                                                       have qq1893 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq465
                                                       have qq1894 := @Cash.Proof.aLeaf ℝ qq7 qq508 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1895 := @Cash.Proof.cLeaf ℝ qq7 qq508 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let qq1896 := Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps
                                                       let qq1897 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1896
                                                       have qq1898 := Cash.Proof.left0 _ _ _ _ _ qq1895 (@Cash.Proof.azl ℝ qq7 qq1897)
                                                       have qq1899 := Cash.L.sqLinked _ _ _ _ _ _ qq469 qq1893 qq516 qq1894 qq1898
                                                       have qq1900 := @Cash.Proof.cLeaf ℝ qq7 qq1896 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq1901 := Cash.Proof.both _ _ _ _ _ _ _ qq1895 qq1900 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1902 := Cash.L.negD _ _ 4 qq1901 (Cash.L.packD _ _ qq1899)
                                                       have qq1903 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq508) rfl
                                                       have qq1904 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq1896) rfl
                                                       let qq1905 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1896
                                                       have qq1906 := Cash.Proof.mulL _ _ _ _ _ _ qq1903 qq1904 (@Cash.Proof.aj ℝ qq7 qq509 qq1905)
                                                       have qq1907 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq1906 qq1902
                                                       have qq1908 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq509 qq1905) Cash.Proof.Kind.eq qq1907
                                                       have qq1909 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 639996800000000, 0⟩) (⟨0, 639996800000000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq508) rfl
                                                       have qq1910 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 639996800000000, 0⟩) (⟨319998400000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1896) rfl
                                                       let qq1911 := Cash.Proof.leaf ⟨0, 639996800000000, 0⟩ qq508
                                                       have qq1912 := @Cash.Proof.aj ℝ qq7 qq1911 (Cash.Proof.leaf ⟨319998400000000, 0, 0⟩ qq1896)
                                                       have qq1913 := Cash.Proof.heqMul _ _ _ qq1908 (Cash.Proof.mulL _ _ _ _ _ _ qq1909 qq1910 qq1912)
                                                       let qq1915 := Cash.Proof.node (Cash.Proof.node qq553 qq1226) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1780)
                                                       have qq1916 := @Cash.Proof.cLeaf ℝ qq7 qq1225 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq1917 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq552) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1225) qq553 qq1226 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq556 qq1916
                                                         (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1918 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1780)
                                                       have qq1919 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1221 qq453 qq1779 qq592 (@Cash.Proof.ajs ℝ qq7 qq1226 qq553) (Cash.Proof.left0 _ _ _ _ _ qq1917 qq1918)
                                                       have qq1920 := @Cash.L.weaken ℝ _ qq435 1 3 rfl (Cash.L.refute _ _ qq594)
                                                       have qq1921 := @Cash.Proof.cLeaf ℝ qq7 qq1780 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq1922 := @Cash.Proof.cLeaf ℝ qq7 qq1225 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq1923 := @Cash.Proof.both ℝ _ qq553 qq1226 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq552) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1225) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1604 qq1922
                                                         (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1924 := Cash.Proof.both _ _ _ _ _ _ _ qq1923 qq1921 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1926 := fun (qq1914 : Cash.L.D qq1915 3) => Cash.L.orClash _ _ _ _ qq1919 qq1920 (Cash.L.negD _ _ _ qq1924 qq1914)
                                                       have qq1927 := @Cash.L.unpackD ℝ qq7 qq1915 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1926)
                                                       have qq1928 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 511997440000, 0⟩) (⟨511997440000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1780) rfl
                                                       have qq1929 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 511997440000, 0⟩) (⟨0, 511997440000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq552) rfl
                                                       have qq1930 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 511997440000, 0⟩) (⟨0, 511997440000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1225) rfl
                                                       let qq1931 := Cash.Proof.leaf ⟨0, 511997440000, 0⟩ qq552
                                                       let qq1932 := Cash.Proof.leaf ⟨0, 511997440000, 0⟩ qq1225
                                                       have qq1933 := Cash.Proof.mulL _ _ _ _ _ _ qq1929 qq1930 (@Cash.Proof.aj ℝ qq7 qq1931 qq1932)
                                                       let qq1934 := Cash.Proof.leaf ⟨511997440000, 0, 0⟩ qq1780
                                                       have qq1935 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1931 qq1932) qq1934
                                                       have qq1936 := Cash.Proof.heqMul _ _ _ qq1927 (Cash.Proof.mulL _ _ _ _ _ _ qq1933 qq1928 qq1935)
                                                       have qq1937 := @Cash.Proof.aLeaf ℝ qq7 qq1896 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1938 := @Cash.Proof.cLeaf ℝ qq7 qq1896 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1939 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1307)
                                                       have qq1940 := Cash.L.sqLinked _ _ _ _ _ _ qq1893 qq1306 qq520 qq1937 (Cash.Proof.left0 _ _ _ _ _ qq1938 qq1939)
                                                       have qq1941 := @Cash.Proof.cLeaf ℝ qq7 qq1307 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq1942 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1896) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1307) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1896) (Cash.Proof.leaf
                                                         ⟨0, 1, 0⟩ qq1307) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1938 qq1941 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1943 := Cash.L.negD _ _ 4 qq1942 (Cash.L.packD _ _ qq1940)
                                                       have qq1944 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1896) rfl
                                                       have qq1945 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq1307) rfl
                                                       let qq1946 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1307
                                                       have qq1947 := Cash.Proof.mulL _ _ _ _ _ _ qq1944 qq1945 (@Cash.Proof.aj ℝ qq7 qq1897 qq1946)
                                                       have qq1948 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq1947 qq1943
                                                       have qq1949 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq1897 qq1946) Cash.Proof.Kind.eq qq1948
                                                       have qq1950 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 319998400000000, 0⟩) (⟨0, 319998400000000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1896) rfl
                                                       have qq1951 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 319998400000000, 0⟩) (⟨159999200000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1307) rfl
                                                       let qq1952 := Cash.Proof.leaf ⟨159999200000000, 0, 0⟩ qq1307
                                                       have qq1953 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 319998400000000, 0⟩ qq1896) qq1952
                                                       have qq1954 := Cash.Proof.heqMul _ _ _ qq1949 (Cash.Proof.mulL _ _ _ _ _ _ qq1950 qq1951 qq1953)
                                                       have qq1955 := Cash.Proof.hadd _ _ _ _ _ qq1936 qq1954 (@Cash.Proof.left1 ℝ _ _ qq1934 _ _ _ (@Cash.Proof.right1 ℝ _ _ qq1952 qq1934 _ _ (@Cash.Proof.aj ℝ _ qq1934 qq1952)
                                                         (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                       have qq1956 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq1913 qq1955 (@Cash.Proof.both ℝ _ qq1911 _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ qq1931 qq1932 qq1911 _ _
                                                         (@Cash.Proof.ajs ℝ _ qq1911 qq1932) (@Cash.Proof.aj ℝ _ qq1931 _)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq1896 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
                                                         (@Cash.Proof.aj ℝ _ _ _))
                                                       have qq1957 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq1887 qq1892) qq1956 (@Cash.Proof.both ℝ _ qq1890 qq1891 _ _ _ _ _ (@Cash.Proof.aj ℝ _ qq1890 _)
                                                         (@Cash.Proof.aj ℝ _ qq1891 _) (@Cash.Proof.aj ℝ _ _ _))
                                                       have qq1958 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq388
                                                       let qq1959 := Cash.Proof.pre (Cash.L.Lg qq388) 1 Cash.Proof.eps
                                                       have qq1960 := @Cash.Proof.aLeaf ℝ qq7 qq1959 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1961 := @Cash.Proof.cLeaf ℝ qq7 qq1959 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq1962 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1514)
                                                       have qq1963 := Cash.L.sqLinked _ _ _ _ _ _ qq1958 qq1513 qq717 qq1960 (Cash.Proof.left1 _ _ _ _ _ qq1961 qq1962)
                                                       have qq1964 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨399998, 0, 0⟩) (⟨399998, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1514) rfl
                                                       have qq1965 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨399998, 0, 0⟩) (⟨0, 799996, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1959) (@Eq.refl Bool true)
                                                       let qq1966 := Cash.Proof.leaf ⟨399998, 0, 0⟩ qq1514
                                                       let qq1967 := Cash.Proof.leaf ⟨0, 799996, 0⟩ qq1959
                                                       have qq1968 := Cash.Proof.mulL _ _ _ _ _ _ qq1964 qq1965 (@Cash.Proof.aj ℝ qq7 qq1966 qq1967)
                                                       have qq1969 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1963)) qq1968
                                                       let qq1971 := Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps
                                                       let qq1972 := Cash.Proof.node qq73 (Cash.Proof.node qq1498 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1971))
                                                       have qq1973 := @Cash.Proof.cLeaf ℝ qq7 qq1497 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       let qq1974 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1971
                                                       have qq1975 := Cash.Proof.left0 _ _ _ _ _ qq1973 (@Cash.Proof.azl ℝ qq7 qq1974)
                                                       have qq1976 := Cash.Proof.both _ _ _ _ _ _ _ qq253 qq1975 (@Cash.Proof.azl ℝ qq7 qq1974)
                                                       have qq1977 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq28) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq58)
                                                         (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq26) qq160 (@Cash.Proof.ajs ℝ qq7 qq1498 qq73) qq1976
                                                       have qq1979 := @Cash.Proof.cLeaf ℝ qq7 qq1971 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq1980 := Cash.Proof.both _ _ _ _ _ _ _ qq1501 qq1979 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1981 := Cash.Proof.both _ _ _ _ _ _ _ qq870 qq1980 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq1985 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq72) rfl
                                                       have qq1986 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1497) rfl
                                                       have qq1987 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1971) rfl
                                                       have qq1988 := Cash.Proof.mulL _ _ _ _ _ _ qq1986 qq1987 (@Cash.Proof.aj ℝ _ _ _)
                                                       let qq1989 := Cash.Proof.leaf ⟨0, 32, 0⟩ qq72
                                                       let qq1990 := Cash.Proof.leaf ⟨0, 32, 0⟩ qq1497
                                                       let qq1991 := Cash.Proof.leaf ⟨32, 0, 0⟩ qq1971
                                                       have qq1992 := @Cash.Proof.aj ℝ qq7 qq1989 (Cash.Proof.node qq1990 qq1991)
                                                       let qq1994 := Cash.Proof.node qq1966 qq1991
                                                       have qq1995 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1966 qq1991) (@Cash.Proof.aj ℝ qq7 qq1994 qq1967)
                                                       let qq1996 := Cash.Proof.node qq1994 qq1967
                                                       have qq1997 := Cash.Proof.right1 _ _ _ _ _ qq1995 (@Cash.Proof.aj ℝ qq7 qq1990 qq1996)
                                                       have qq1998 := @Cash.Proof.aj ℝ qq7 qq1989 (Cash.Proof.node qq1990 qq1996)
                                                       have qq2000 := @Cash.Proof.aLeaf ℝ qq7 qq229 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq2001 := @Cash.Proof.cLeaf ℝ qq7 qq229 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq2002 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1746)
                                                       have qq2003 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq20) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq18) qq170 qq2000
                                                         (Cash.Proof.left0 _ _ _ _ _ qq2001 qq2002)
                                                       have qq2004 := @Cash.Proof.cLeaf ℝ qq7 qq1746 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq2005 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq229) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1746) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq229) (Cash.Proof.leaf
                                                         ⟨0, 1, 0⟩ qq1746) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2001 qq2004 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2006 := Cash.L.negD _ _ 4 qq2005 (Cash.L.packD _ _ qq2003)
                                                       have qq2007 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq229) rfl
                                                       have qq2008 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq1746) (@Eq.refl Bool true)
                                                       let qq2009 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1746
                                                       have qq2010 := Cash.Proof.mulL _ _ _ _ _ _ qq2007 qq2008 (@Cash.Proof.aj ℝ qq7 qq230 qq2009)
                                                       have qq2011 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq2010 qq2006
                                                       have qq2012 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq230 qq2009) Cash.Proof.Kind.eq qq2011
                                                       have qq2013 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq229) rfl
                                                       have qq2014 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1746) rfl
                                                       let qq2015 := Cash.Proof.leaf ⟨0, 4, 0⟩ qq229
                                                       have qq2016 := Cash.Proof.mulL _ _ _ _ _ _ qq2013 qq2014 (@Cash.Proof.aj ℝ qq7 qq2015 qq1750)
                                                       let qq2017 := Cash.Proof.node qq1994 qq1750
                                                       have qq2018 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1994 qq1750) (@Cash.Proof.aj ℝ qq7 qq2017 qq1967)
                                                       let qq2019 := Cash.Proof.node qq2017 qq1967
                                                       have qq2020 := Cash.Proof.left1 _ _ _ _ _ qq2018 (@Cash.Proof.aj ℝ qq7 qq1990 qq2019)
                                                       have qq2021 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq2015 qq1989) (Cash.Proof.node qq1990 qq2019)
                                                       have qq2022 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq1989 qq2015) qq2020 qq2021
                                                       have qq2024 := @Cash.Proof.aLeaf ℝ qq7 qq1792 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq2025 := @Cash.Proof.cLeaf ℝ qq7 qq1792 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq2026 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1710)
                                                       have qq2027 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq38) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq36) qq147 qq2024
                                                         (Cash.Proof.left0 _ _ _ _ _ qq2025 qq2026)
                                                       have qq2028 := @Cash.Proof.cLeaf ℝ qq7 qq1710 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq2029 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1792) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1710) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1792) (Cash.Proof.leaf
                                                         ⟨0, 1, 0⟩ qq1710) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2025 qq2028 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2030 := Cash.L.negD _ _ 4 qq2029 (Cash.L.packD _ _ qq2027)
                                                       have qq2031 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1792) rfl
                                                       have qq2032 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq1710) rfl
                                                       let qq2033 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1710
                                                       have qq2034 := Cash.Proof.mulL _ _ _ _ _ _ qq2031 qq2032 (@Cash.Proof.aj ℝ qq7 qq1795 qq2033)
                                                       have qq2035 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq2034 qq2030
                                                       have qq2036 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq1795 qq2033) Cash.Proof.Kind.eq qq2035
                                                       have qq2037 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1792) rfl
                                                       have qq2038 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1710) rfl
                                                       let qq2039 := Cash.Proof.leaf ⟨0, 512, 0⟩ qq1792
                                                       let qq2040 := Cash.Proof.leaf ⟨256, 0, 0⟩ qq1710
                                                       have qq2041 := Cash.Proof.mulL _ _ _ _ _ _ qq2037 qq2038 (@Cash.Proof.aj ℝ qq7 qq2039 qq2040)
                                                       let qq2043 := Cash.Proof.node (Cash.Proof.node qq653 qq1364) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1755)
                                                       have qq2044 := @Cash.Proof.cLeaf ℝ qq7 qq1363 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq2045 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq652) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1363) qq653 qq1364 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq793 qq2044
                                                         (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2046 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1755)
                                                       have qq2047 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1359 qq418 qq1753 qq705 (@Cash.Proof.ajs ℝ qq7 qq1364 qq653) (Cash.Proof.left0 _ _ _ _ _ qq2045 qq2046)
                                                       have qq2048 := @Cash.L.weaken ℝ _ qq392 1 3 rfl (Cash.L.refute _ _ qq707)
                                                       have qq2049 := @Cash.Proof.cLeaf ℝ qq7 qq1755 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq2050 := @Cash.Proof.cLeaf ℝ qq7 qq1363 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq2051 := @Cash.Proof.both ℝ _ qq653 qq1364 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq652) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1363) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1289 qq2050
                                                         (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2052 := Cash.Proof.both _ _ _ _ _ _ _ qq2051 qq2049 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2054 := fun (qq2042 : Cash.L.D qq2043 3) => Cash.L.orClash _ _ _ _ qq2047 qq2048 (Cash.L.negD _ _ _ qq2052 qq2042)
                                                       have qq2055 := @Cash.L.unpackD ℝ qq7 qq2043 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq2054)
                                                       have qq2056 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 3199984, 0⟩) (⟨3199984, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1755) rfl
                                                       have qq2057 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3199984, 0⟩) (⟨0, 3199984, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq652) rfl
                                                       have qq2058 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3199984, 0⟩) (⟨0, 3199984, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1363) rfl
                                                       let qq2059 := Cash.Proof.leaf ⟨0, 3199984, 0⟩ qq652
                                                       let qq2060 := Cash.Proof.leaf ⟨0, 3199984, 0⟩ qq1363
                                                       have qq2061 := Cash.Proof.mulL _ _ _ _ _ _ qq2057 qq2058 (@Cash.Proof.aj ℝ qq7 qq2059 qq2060)
                                                       let qq2062 := Cash.Proof.leaf ⟨3199984, 0, 0⟩ qq1755
                                                       have qq2063 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq2059 qq2060) qq2062
                                                       have qq2064 := Cash.Proof.heqMul _ _ _ qq2055 (Cash.Proof.mulL _ _ _ _ _ _ qq2061 qq2056 qq2063)
                                                       have qq2065 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq2036 qq2041) qq2064 (@Cash.Proof.right1 ℝ _ _ qq2062 _ _ _ (@Cash.Proof.left1 ℝ _ qq2039 qq2040 qq2062 _ _
                                                         (@Cash.Proof.aj ℝ _ qq2040 qq2062) (@Cash.Proof.aj ℝ _ qq2039 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                       let qq2066 := Cash.Proof.node qq1989 qq2059
                                                       have qq2067 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1989 qq2059) (@Cash.Proof.aj ℝ qq7 qq2015 qq2066)
                                                       let qq2068 := Cash.Proof.node qq2015 qq2066
                                                       have qq2069 := Cash.Proof.right0 _ _ _ _ _ qq2067 (@Cash.Proof.aj ℝ qq7 qq2068 qq2060)
                                                       let qq2070 := Cash.Proof.node qq2040 qq2062
                                                       let qq2071 := Cash.Proof.node qq2017 qq2070
                                                       have qq2072 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq2017 qq2070) (@Cash.Proof.aj ℝ qq7 qq2071 qq1967)
                                                       let qq2073 := Cash.Proof.node qq1990 qq2039
                                                       let qq2074 := Cash.Proof.node qq2071 qq1967
                                                       have qq2075 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1990 qq2039) qq2072 (@Cash.Proof.aj ℝ qq7 qq2073 qq2074)
                                                       have qq2076 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq2068 qq2060) (Cash.Proof.node qq2073 qq2074)
                                                       have qq2077 := Cash.Proof.both _ _ _ _ _ _ _ qq2069 qq2075 qq2076
                                                       let qq2079 := Cash.Proof.node qq1890 qq1989
                                                       have qq2080 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1890 qq1989) (@Cash.Proof.aj ℝ qq7 qq2079 qq2059)
                                                       let qq2081 := Cash.Proof.node qq2079 qq2059
                                                       have qq2082 := Cash.Proof.right1 _ _ _ _ _ qq2080 (@Cash.Proof.aj ℝ qq7 qq2015 qq2081)
                                                       let qq2083 := Cash.Proof.node qq1932 qq1911
                                                       let qq2084 := Cash.Proof.node qq2083 qq2060
                                                       have qq2085 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq2083 qq2060) (@Cash.Proof.aj ℝ qq7 qq1931 qq2084)
                                                       let qq2086 := Cash.Proof.node qq2015 qq2081
                                                       let qq2087 := Cash.Proof.node qq1931 qq2084
                                                       have qq2088 := Cash.Proof.both _ _ _ _ _ _ _ qq2082 qq2085 (@Cash.Proof.aj ℝ qq7 qq2086 qq2087)
                                                       let qq2089 := Cash.Proof.node qq1891 (Cash.Proof.node qq1934 qq1952)
                                                       let qq2090 := Cash.Proof.node qq2089 qq2071
                                                       have qq2091 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq2089 qq2071) (@Cash.Proof.aj ℝ qq7 qq2090 qq1967)
                                                       let qq2092 := Cash.Proof.node qq2090 qq1967
                                                       have qq2093 := Cash.Proof.right1 _ _ _ _ _ qq2091 (@Cash.Proof.aj ℝ qq7 qq2073 qq2092)
                                                       have qq2094 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq2086 qq2087) (Cash.Proof.node qq2073 qq2092)
                                                       have qq2095 := Cash.Proof.both _ _ _ _ _ _ _ qq2088 qq2093 qq2094
                                                       let qq2098 := Cash.Proof.node (Cash.Proof.node qq1118 qq553) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1083)
                                                       have qq2099 := @Cash.Proof.cLeaf ℝ qq7 qq1117 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq2100 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1117) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq552) qq1118 qq553 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2099 qq556
                                                         (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2101 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1083)
                                                       have qq2102 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1113 qq453 qq1081 qq576 (@Cash.Proof.aj ℝ qq7 qq1118 qq553) (Cash.Proof.left0 _ _ _ _ _ qq2100 qq2101)
                                                       have qq2103 := @Cash.L.weaken ℝ _ qq443 1 3 rfl (Cash.L.refute _ _ qq578)
                                                       have qq2104 := @Cash.Proof.cLeaf ℝ qq7 qq1083 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq2105 := @Cash.Proof.cLeaf ℝ qq7 qq1117 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq2106 := @Cash.Proof.both ℝ _ qq1118 qq553 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1117) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq552) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2105 qq1604
                                                         (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2107 := Cash.Proof.both _ _ _ _ _ _ _ qq2106 qq2104 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2109 := fun (qq2097 : Cash.L.D qq2098 3) => Cash.L.orClash _ _ _ _ qq2102 qq2103 (Cash.L.negD _ _ _ qq2107 qq2097)
                                                       have qq2110 := @Cash.L.unpackD ℝ qq7 qq2098 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq2109)
                                                       have qq2111 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2047989760000, 0⟩) (⟨2047989760000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1083) rfl
                                                       have qq2112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2047989760000, 0⟩) (⟨0, 2047989760000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1117) rfl
                                                       have qq2113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2047989760000, 0⟩) (⟨0, 2047989760000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq552) rfl
                                                       let qq2114 := Cash.Proof.leaf ⟨0, 2047989760000, 0⟩ qq1117
                                                       let qq2115 := Cash.Proof.leaf ⟨0, 2047989760000, 0⟩ qq552
                                                       have qq2116 := Cash.Proof.mulL _ _ _ _ _ _ qq2112 qq2113 (@Cash.Proof.aj ℝ qq7 qq2114 qq2115)
                                                       let qq2117 := Cash.Proof.leaf ⟨2047989760000, 0, 0⟩ qq1083
                                                       have qq2118 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq2114 qq2115) qq2117
                                                       have qq2119 := Cash.Proof.heqMul _ _ _ qq2110 (Cash.Proof.mulL _ _ _ _ _ _ qq2116 qq2111 qq2118)
                                                       have qq2122 := fun (qq2120 : Cash.L.D qq756 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq381 qq744 qq745 qq750 _ _ 5 2 (@Cash.L.topD ℝ qq7 qq380) (Cash.L.refute _ _ qq723) qq743
                                                         (@Cash.L.negD ℝ _ qq756 _ 1 qq753 qq2120) rfl
                                                       have qq2123 := Cash.L.negD _ _ _ qq753 (Cash.L.refute _ _ qq2122)
                                                       have qq2124 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq746) qq749) Cash.Proof.Kind.ge qq2123
                                                       have qq2125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨199999, 0, 0⟩) (⟨0, 199999, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq746) rfl
                                                       have qq2126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨199999, 0, 0⟩) (⟨199999, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq748) rfl
                                                       have qq2127 := Cash.Proof.mulL _ _ _ _ _ _ qq2125 qq2126 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq2128 := Cash.Proof.hmul _ _ _ _ _ qq2124 (@Cash.Proof.hpos ℝ qq7 (⟨199999, 0, 0⟩) rfl) qq2127
                                                       have qq2129 := @Cash.Proof.cLeaf ℝ qq7 qq748 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq2130 := Cash.Proof.both _ _ _ _ _ _ _ qq2129 qq185 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2133 := fun (qq2131 : Cash.L.D qq765 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq381 (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq13) qq763 qq764 _ _ 6 _
                                                         (Cash.L.refute _ _ qq759) (@Cash.L.topD ℝ qq7 qq13) qq761 qq2131 rfl
                                                       have qq2134 := Cash.L.negD _ _ _ qq2130 (Cash.L.refute _ _ qq2133)
                                                       have qq2135 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq755 qq188) Cash.Proof.Kind.ge qq2134
                                                       have qq2136 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨199999, 0, 0⟩) (⟨0, 199999, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq748) rfl
                                                       have qq2137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨199999, 0, 0⟩) (⟨199999, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq14) rfl
                                                       have qq2138 := Cash.Proof.mulL _ _ _ _ _ _ qq2136 qq2137 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq2139 := Cash.Proof.hmul _ _ _ _ _ qq2135 (@Cash.Proof.hpos ℝ qq7 (⟨199999, 0, 0⟩) rfl) qq2138
                                                       have qq2140 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq2128 qq2139 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                         (@Cash.Proof.cLeaf ℝ _ qq748 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                       have qq2141 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq2119 qq2140 (@Cash.Proof.left1 ℝ _ _ qq2117 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ qq2117 _ _ (@Cash.Proof.aj ℝ _ qq2117 _)
                                                         (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                       have qq2142 := @Cash.Proof.aLeaf ℝ qq7 qq1971 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq2143 := @Cash.Proof.cLeaf ℝ qq7 qq1971 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq2144 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq916)
                                                       have qq2145 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq26) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq24) qq163 qq2142
                                                         (Cash.Proof.left0 _ _ _ _ _ qq2143 qq2144)
                                                       have qq2146 := @Cash.Proof.cLeaf ℝ qq7 qq916 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq2147 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1971) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq916) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1971) (Cash.Proof.leaf
                                                         ⟨0, 1, 0⟩ qq916) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2143 qq2146 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2148 := Cash.L.negD _ _ 4 qq2147 (Cash.L.packD _ _ qq2145)
                                                       have qq2149 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1971) rfl
                                                       have qq2150 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq916) rfl
                                                       let qq2151 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq916
                                                       have qq2152 := Cash.Proof.mulL _ _ _ _ _ _ qq2149 qq2150 (@Cash.Proof.aj ℝ qq7 qq1974 qq2151)
                                                       have qq2153 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq2152 qq2148
                                                       have qq2154 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq1974 qq2151) Cash.Proof.Kind.eq qq2153
                                                       have qq2155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1971) rfl
                                                       have qq2156 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq916) rfl
                                                       let qq2157 := Cash.Proof.leaf ⟨0, 32, 0⟩ qq1971
                                                       let qq2158 := Cash.Proof.leaf ⟨16, 0, 0⟩ qq916
                                                       have qq2159 := Cash.Proof.mulL _ _ _ _ _ _ qq2155 qq2156 (@Cash.Proof.aj ℝ qq7 qq2157 qq2158)
                                                       have qq2160 := @Cash.Proof.aLeaf ℝ qq7 qq1758 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq2161 := @Cash.Proof.cLeaf ℝ qq7 qq1758 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq2162 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1959)
                                                       have qq2163 := Cash.L.sqLinked _ _ _ _ _ _ qq1754 qq1958 qq713 qq2160 (Cash.Proof.left0 _ _ _ _ _ qq2161 qq2162)
                                                       have qq2164 := @Cash.Proof.cLeaf ℝ qq7 qq1959 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq2165 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1758) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1959) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1758) (Cash.Proof.leaf
                                                         ⟨0, 1, 0⟩ qq1959) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2161 qq2164 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2166 := Cash.L.negD _ _ 4 qq2165 (Cash.L.packD _ _ qq2163)
                                                       have qq2167 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1758) rfl
                                                       have qq2168 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq1959) rfl
                                                       let qq2169 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1959
                                                       have qq2170 := Cash.Proof.mulL _ _ _ _ _ _ qq2167 qq2168 (@Cash.Proof.aj ℝ qq7 qq1759 qq2169)
                                                       have qq2171 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq2170 qq2166
                                                       have qq2172 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq1759 qq2169) Cash.Proof.Kind.eq qq2171
                                                       have qq2173 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1599992, 0⟩) (⟨0, 1599992, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1758) rfl
                                                       have qq2174 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1599992, 0⟩) (⟨799996, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1959) rfl
                                                       let qq2175 := Cash.Proof.leaf ⟨0, 1599992, 0⟩ qq1758
                                                       let qq2176 := Cash.Proof.leaf ⟨799996, 0, 0⟩ qq1959
                                                       have qq2177 := Cash.Proof.mulL _ _ _ _ _ _ qq2173 qq2174 (@Cash.Proof.aj ℝ qq7 qq2175 qq2176)
                                                       have qq2178 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq2154 qq2159) (Cash.Proof.heqMul _ _ _ qq2172 qq2177) (@Cash.Proof.right1 ℝ _ qq2175 qq2176 _ _ _
                                                         (@Cash.Proof.left1 ℝ _ qq2157 qq2158 qq2176 _ _ (@Cash.Proof.aj ℝ _ qq2158 qq2176) (@Cash.Proof.aj ℝ _ qq2157 _)) (@Cash.Proof.aj ℝ _ qq2175 _))
                                                       have qq2179 := @Cash.Proof.aLeaf ℝ qq7 qq829 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq2180 := @Cash.Proof.cLeaf ℝ qq7 qq829 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq2181 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1070)
                                                       have qq2182 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq48) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq46) qq134 qq2179
                                                         (Cash.Proof.left0 _ _ _ _ _ qq2180 qq2181)
                                                       have qq2183 := @Cash.Proof.cLeaf ℝ qq7 qq1070 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq2184 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq829) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1070) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq829) (Cash.Proof.leaf
                                                         ⟨0, 1, 0⟩ qq1070) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2180 qq2183 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2185 := Cash.L.negD _ _ 4 qq2184 (Cash.L.packD _ _ qq2182)
                                                       have qq2186 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq829) rfl
                                                       have qq2187 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq1070) rfl
                                                       let qq2188 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1070
                                                       have qq2189 := Cash.Proof.mulL _ _ _ _ _ _ qq2186 qq2187 (@Cash.Proof.aj ℝ qq7 qq830 qq2188)
                                                       have qq2190 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq2189 qq2185
                                                       have qq2191 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq830 qq2188) Cash.Proof.Kind.eq qq2190
                                                       have qq2192 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4096, 0⟩) (⟨0, 4096, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq829) rfl
                                                       have qq2193 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4096, 0⟩) (⟨2048, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1070) rfl
                                                       let qq2194 := Cash.Proof.leaf ⟨0, 4096, 0⟩ qq829
                                                       let qq2195 := Cash.Proof.leaf ⟨2048, 0, 0⟩ qq1070
                                                       have qq2196 := Cash.Proof.mulL _ _ _ _ _ _ qq2192 qq2193 (@Cash.Proof.aj ℝ qq7 qq2194 qq2195)
                                                       have qq2197 := @Cash.Proof.aLeaf ℝ qq7 qq215 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq2198 := @Cash.Proof.cLeaf ℝ qq7 qq215 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have qq2199 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq650)
                                                       have qq2200 := Cash.L.sqLinked _ _ _ _ _ _ qq209 qq648 qq624 qq2197 (Cash.Proof.left0 _ _ _ _ _ qq2198 qq2199)
                                                       have qq2201 := @Cash.Proof.cLeaf ℝ qq7 qq650 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq2202 := Cash.Proof.both _ _ _ _ _ _ _ qq2198 qq2201 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2203 := Cash.L.negD _ _ 4 qq2202 (Cash.L.packD _ _ qq2200)
                                                       have qq2204 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq215) rfl
                                                       have qq2205 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq650) rfl
                                                       let qq2206 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq650
                                                       have qq2207 := Cash.Proof.mulL _ _ _ _ _ _ qq2204 qq2205 (@Cash.Proof.aj ℝ qq7 qq216 qq2206)
                                                       have qq2208 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq2207 qq2203
                                                       have qq2209 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq216 qq2206) Cash.Proof.Kind.eq qq2208
                                                       have qq2210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3999980000, 0⟩) (⟨0, 3999980000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq215) rfl
                                                       have qq2211 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 3999980000, 0⟩) (⟨1999990000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq650) rfl
                                                       let qq2212 := Cash.Proof.leaf ⟨0, 3999980000, 0⟩ qq215
                                                       let qq2213 := Cash.Proof.leaf ⟨1999990000, 0, 0⟩ qq650
                                                       have qq2214 := Cash.Proof.mulL _ _ _ _ _ _ qq2210 qq2211 (@Cash.Proof.aj ℝ qq7 qq2212 qq2213)
                                                       let qq2216 := Cash.Proof.node qq553 (Cash.Proof.node qq1676 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq929))
                                                       have qq2217 := @Cash.Proof.cLeaf ℝ qq7 qq1675 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq2218 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq929)
                                                       have qq2219 := Cash.Proof.both _ _ _ _ _ _ _ qq556 (Cash.Proof.left0 _ _ _ _ _ qq2217 qq2218) qq2218
                                                       have qq2220 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1671 qq453 qq927 qq610 (@Cash.Proof.ajs ℝ qq7 qq1676 qq553) qq2219
                                                       have qq2221 := @Cash.L.weaken ℝ _ qq427 1 3 rfl (Cash.L.refute _ _ qq612)
                                                       have qq2222 := @Cash.Proof.cLeaf ℝ qq7 qq1675 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq2223 := @Cash.Proof.cLeaf ℝ qq7 qq929 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq2224 := @Cash.Proof.both ℝ _ qq1676 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq929) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1675) (Cash.Proof.leaf
                                                         ⟨1, 0, 0⟩ qq929) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2222 qq2223 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2225 := Cash.Proof.both _ _ _ _ _ _ _ qq1604 qq2224 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2227 := fun (qq2215 : Cash.L.D qq2216 3) => Cash.L.orClash _ _ _ _ qq2220 qq2221 (Cash.L.negD _ _ _ qq2225 qq2215)
                                                       have qq2228 := @Cash.L.unpackD ℝ qq7 qq2216 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq2227)
                                                       have qq2229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 31999840000, 0⟩) (⟨0, 31999840000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq552) rfl
                                                       have qq2230 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 31999840000, 0⟩) (⟨0, 31999840000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1675) rfl
                                                       have qq2231 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 31999840000, 0⟩) (⟨31999840000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq929) rfl
                                                       let qq2232 := Cash.Proof.leaf ⟨0, 31999840000, 0⟩ qq1675
                                                       let qq2233 := Cash.Proof.leaf ⟨31999840000, 0, 0⟩ qq929
                                                       have qq2234 := Cash.Proof.mulL _ _ _ _ _ _ qq2230 qq2231 (@Cash.Proof.aj ℝ qq7 qq2232 qq2233)
                                                       let qq2235 := Cash.Proof.leaf ⟨0, 31999840000, 0⟩ qq552
                                                       have qq2236 := @Cash.Proof.aj ℝ qq7 qq2235 (Cash.Proof.node qq2232 qq2233)
                                                       have qq2237 := Cash.Proof.heqMul _ _ _ qq2228 (Cash.Proof.mulL _ _ _ _ _ _ qq2229 qq2234 qq2236)
                                                       have qq2238 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq2209 qq2214) qq2237 (@Cash.Proof.both ℝ _ qq2212 qq2213 qq2235 _ _ _ _ (@Cash.Proof.aj ℝ _ qq2212 qq2235)
                                                         (@Cash.Proof.right1 ℝ _ qq2232 qq2233 qq2213 _ _ (@Cash.Proof.aj ℝ _ qq2213 qq2233) (@Cash.Proof.aj ℝ _ qq2232 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                       have qq2239 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq2191 qq2196) qq2238 (@Cash.Proof.both ℝ _ qq2194 qq2195 _ _ _ _ _
                                                         (@Cash.Proof.right0 ℝ _ qq2212 qq2235 qq2194 _ _ (@Cash.Proof.ajs ℝ _ qq2194 qq2212) (@Cash.Proof.aj ℝ _ _ qq2235)) (@Cash.Proof.right1 ℝ _ qq2232 _ qq2195 _ _
                                                         (@Cash.Proof.aj ℝ _ qq2195 _) (@Cash.Proof.aj ℝ _ qq2232 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                       let qq2240 := Cash.Proof.node qq2158 qq2176
                                                       let qq2241 := Cash.Proof.node qq2195 (Cash.Proof.node qq2213 qq2233)
                                                       let qq2242 := Cash.Proof.node qq2240 qq2241
                                                       have qq2243 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq2240 qq2241) (@Cash.Proof.aj ℝ qq7 qq2157 qq2242)
                                                       let qq2244 := Cash.Proof.node qq2232 qq2175
                                                       let qq2245 := Cash.Proof.node qq2157 qq2242
                                                       have qq2246 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq2175 qq2232) qq2243 (@Cash.Proof.aj ℝ qq7 qq2244 qq2245)
                                                       let qq2247 := Cash.Proof.node qq2212 qq2194
                                                       have qq2248 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq2247 qq2235) (Cash.Proof.node qq2244 qq2245)
                                                       have qq2249 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq2178 qq2239 (Cash.Proof.right1 _ _ _ _ _ qq2246 qq2248)
                                                       have qq2250 := @Cash.Proof.aLeaf ℝ qq7 qq552 (⟨0, 2047989760000, 0⟩) (⟨0, 31999840000, 0⟩) (⟨0, 2079989600000, 0⟩) rfl
                                                       let qq2251 := Cash.Proof.leaf ⟨0, 2079989600000, 0⟩ qq552
                                                       have qq2252 := Cash.Proof.left1 _ _ _ _ _ qq2250 (@Cash.Proof.aj ℝ qq7 qq2114 qq2251)
                                                       let qq2253 := Cash.Proof.node qq2114 qq2251
                                                       have qq2254 := Cash.Proof.right1 _ _ _ _ _ qq2252 (@Cash.Proof.aj ℝ qq7 qq2247 qq2253)
                                                       let qq2255 := Cash.Proof.leaf ⟨0, 199999, 0⟩ qq746
                                                       let qq2256 := Cash.Proof.node qq2117 (Cash.Proof.leaf ⟨199999, 0, 0⟩ qq14)
                                                       let qq2257 := Cash.Proof.node qq2256 qq2242
                                                       have qq2258 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq2256 qq2242) (@Cash.Proof.aj ℝ qq7 qq2157 qq2257)
                                                       let qq2259 := Cash.Proof.node qq2255 qq2244
                                                       let qq2260 := Cash.Proof.node qq2157 qq2257
                                                       have qq2261 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq2255 qq2244) qq2258 (@Cash.Proof.aj ℝ qq7 qq2259 qq2260)
                                                       have qq2262 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq2247 qq2253) (Cash.Proof.node qq2259 qq2260)
                                                       have qq2263 := Cash.Proof.both _ _ _ _ _ _ _ qq2254 qq2261 qq2262
                                                       have qq2264 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq2141 qq2249 qq2263
                                                       let qq2265 := Cash.Proof.node qq2079 qq2194
                                                       have qq2266 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq2079 qq2194) (@Cash.Proof.aj ℝ qq7 qq2265 qq2059)
                                                       let qq2267 := Cash.Proof.node qq2212 qq2015
                                                       let qq2268 := Cash.Proof.node qq2265 qq2059
                                                       have qq2269 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq2015 qq2212) qq2266 (@Cash.Proof.aj ℝ qq7 qq2267 qq2268)
                                                       have qq2270 := @Cash.Proof.aLeaf ℝ qq7 qq552 (⟨0, 511997440000, 0⟩) (⟨0, 2079989600000, 0⟩) (⟨0, 2591987040000, 0⟩) rfl
                                                       let qq2271 := Cash.Proof.leaf ⟨0, 2591987040000, 0⟩ qq552
                                                       have qq2272 := Cash.Proof.right1 _ _ _ _ _ qq2270 (@Cash.Proof.aj ℝ qq7 qq2114 qq2271)
                                                       let qq2273 := Cash.Proof.node qq2114 qq2271
                                                       have qq2274 := Cash.Proof.left0 _ _ _ _ _ qq2272 (@Cash.Proof.aj ℝ qq7 qq2273 qq2084)
                                                       have qq2275 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq2267 qq2268) (Cash.Proof.node qq2273 qq2084)
                                                       have qq2276 := Cash.Proof.both _ _ _ _ _ _ _ qq2269 qq2274 qq2275
                                                       have qq2277 := @Cash.Proof.cLeaf ℝ qq7 qq1971 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                       have qq2278 := @Cash.Proof.left1 ℝ _ qq1966 qq1991 qq2157 Cash.Proof.z qq1966 qq2277 (@Cash.Proof.azr ℝ qq7 qq1966)
                                                       let qq2279 := Cash.Proof.node qq1966 qq1750
                                                       have qq2280 := @Cash.Proof.left0 ℝ _ qq1994 qq1750 qq2157 qq1966 qq2279 qq2278 (@Cash.Proof.aj ℝ qq7 qq1966 qq1750)
                                                       have qq2281 := Cash.Proof.left0 _ _ _ _ _ qq2280 (@Cash.Proof.aj ℝ qq7 qq2279 qq2070)
                                                       let qq2282 := Cash.Proof.node qq2279 qq2070
                                                       have qq2283 := Cash.Proof.left1 _ _ _ _ _ qq2281 (@Cash.Proof.aj ℝ qq7 qq2089 qq2282)
                                                       have qq2284 := @Cash.Proof.cLeaf ℝ qq7 qq1959 (⟨0, 799996, 0⟩) (⟨799996, 0, 0⟩) rfl
                                                       have qq2285 := @Cash.Proof.right1 ℝ _ qq2158 qq2176 qq1967 Cash.Proof.z qq2158 qq2284 (@Cash.Proof.azr ℝ qq7 qq2158)
                                                       let qq2286 := Cash.Proof.node qq2158 qq2241
                                                       have qq2287 := @Cash.Proof.right0 ℝ _ qq2240 qq2241 qq1967 qq2158 qq2286 qq2285 (@Cash.Proof.aj ℝ qq7 qq2158 qq2241)
                                                       have qq2288 := Cash.Proof.right1 _ _ _ _ _ qq2287 (@Cash.Proof.aj ℝ qq7 qq2256 qq2286)
                                                       have qq2289 := Cash.Proof.both _ _ _ _ _ _ _ qq2283 qq2288 (@Cash.Proof.aj ℝ _ _ _)
                                                       let qq2290 := Cash.Proof.node qq2175 qq2039
                                                       have qq2291 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq2039 qq2175) (@Cash.Proof.aj ℝ qq7 qq2232 qq2290)
                                                       let qq2292 := Cash.Proof.node qq1990 qq2255
                                                       let qq2293 := Cash.Proof.node qq2232 qq2290
                                                       have qq2294 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1990 qq2255) qq2291 (@Cash.Proof.aj ℝ qq7 qq2292 qq2293)
                                                       let qq2295 := Cash.Proof.node qq2256 qq2286
                                                       have qq2296 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq2292 qq2293) (Cash.Proof.node (Cash.Proof.node qq2089 qq2282) qq2295)
                                                       have qq2297 := Cash.Proof.both _ _ _ _ _ _ _ qq2294 qq2289 qq2296
                                                       have qq2298 := Cash.Proof.both _ _ _ _ _ _ _ qq2276 qq2297 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq2300 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 10944065471302592124840187008, 17856⟩ Cash.Proof.eps) qq2212
                                                       let qq2301 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 10944065471302592124840187008, 17856⟩ Cash.Proof.eps) qq2212
                                                       have qq2302 := Cash.Proof.right0 _ _ _ _ _ qq2300 (@Cash.Proof.aj ℝ qq7 qq2301 qq2015)
                                                       let qq2303 := Cash.Proof.node qq2301 qq2015
                                                       have qq2304 := Cash.Proof.left0 _ _ _ _ _ qq2302 (@Cash.Proof.aj ℝ qq7 qq2303 qq1707)
                                                       have qq2305 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq2303 qq1707) qq1739
                                                       have qq2306 := @Cash.Proof.aLeaf ℝ qq7 qq72 (⟨0, 66048, 0⟩) (⟨0, 32, 0⟩) (⟨0, 66080, 0⟩) rfl
                                                       let qq2307 := Cash.Proof.leaf ⟨0, 66080, 0⟩ qq72
                                                       have qq2308 := Cash.Proof.right1 _ _ _ _ _ qq2306 (@Cash.Proof.aj ℝ qq7 qq1890 qq2307)
                                                       let qq2309 := Cash.Proof.node qq1890 qq2307
                                                       have qq2310 := Cash.Proof.left1 _ _ _ _ _ qq2308 (@Cash.Proof.aj ℝ qq7 qq1562 qq2309)
                                                       let qq2311 := Cash.Proof.node qq1592 qq2194
                                                       have qq2312 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq1592 qq2194) (@Cash.Proof.aj ℝ qq7 qq2311 qq1563)
                                                       have qq2313 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1562 qq2309) (Cash.Proof.node qq2311 qq1563)
                                                       have qq2314 := Cash.Proof.both _ _ _ _ _ _ _ qq2310 qq2312 qq2313
                                                       have qq2315 := @Cash.Proof.aLeaf ℝ qq7 qq652 (⟨0, 51199744, 0⟩) (⟨0, 3199984, 0⟩) (⟨0, 54399728, 0⟩) rfl
                                                       have qq2316 := Cash.Proof.both _ _ _ _ _ _ _ qq2314 qq2315 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq2317 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq2304 qq2305) qq2316 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq2318 := @Cash.Proof.aLeaf ℝ qq7 qq552 (⟨0, 17407912960000, 0⟩) (⟨0, 2591987040000, 0⟩) (⟨0, 19999900000000, 0⟩) rfl
                                                       let qq2319 := Cash.Proof.leaf ⟨0, 19999900000000, 0⟩ qq552
                                                       have qq2320 := Cash.Proof.right1 _ _ _ _ _ qq2318 (@Cash.Proof.aj ℝ qq7 qq2114 qq2319)
                                                       let qq2321 := Cash.Proof.node qq2114 qq2319
                                                       have qq2322 := Cash.Proof.left1 _ _ _ _ _ qq2320 (@Cash.Proof.aj ℝ qq7 qq1613 qq2321)
                                                       have qq2323 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq1613 qq2321) qq2084
                                                       have qq2324 := Cash.Proof.both _ _ _ _ _ _ _ qq2317 (Cash.Proof.right0 _ _ _ _ _ qq2322 qq2323) (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq2325 := @Cash.Proof.cLeaf ℝ qq7 qq746 (⟨199999, 0, 0⟩) (⟨0, 199999, 0⟩) rfl
                                                       have qq2326 := @Cash.Proof.cLeaf ℝ qq7 qq1497 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                       have qq2327 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨15788948995367177465600000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                       have qq2328 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq2326 qq2327) qq2325 qq2327
                                                       have qq2329 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨15788948995367177465600000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1630
                                                       have qq2330 := @Cash.Proof.cLeaf ℝ qq7 qq1675 (⟨31999840000, 0, 0⟩) (⟨0, 31999840000, 0⟩) rfl
                                                       have qq2331 := @Cash.Proof.left1 ℝ _ qq1685 qq1681 qq2232 Cash.Proof.z qq1685 qq2330 (@Cash.Proof.azr ℝ qq7 qq1685)
                                                       have qq2332 := @Cash.Proof.cLeaf ℝ qq7 qq1792 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
                                                       have qq2333 := @Cash.Proof.left1 ℝ _ qq1787 qq1812 qq2039 Cash.Proof.z qq1787 qq2332 (@Cash.Proof.azr ℝ qq7 qq1787)
                                                       have qq2334 := @Cash.Proof.cLeaf ℝ qq7 qq1758 (⟨1599992, 0, 0⟩) (⟨0, 1599992, 0⟩) rfl
                                                       have qq2335 := @Cash.Proof.left1 ℝ _ qq11 qq1764 qq2175 Cash.Proof.z qq11 qq2334 (@Cash.Proof.azr ℝ qq7 qq11)
                                                       let qq2336 := Cash.Proof.node qq1769 qq11
                                                       have qq2337 := @Cash.Proof.left1 ℝ _ qq1769 qq1770 qq2175 qq11 qq2336 qq2335 (@Cash.Proof.aj ℝ qq7 qq1769 qq11)
                                                       have qq2338 := Cash.Proof.both _ _ _ _ _ _ _ qq2337 qq2333 (@Cash.Proof.aj ℝ qq7 qq2336 qq1787)
                                                       have qq2339 := @Cash.Proof.aj ℝ qq7 qq1685 (Cash.Proof.node qq2336 qq1787)
                                                       have qq2340 := Cash.Proof.both _ _ _ _ _ _ _ qq2331 qq2338 qq2339
                                                       have qq2341 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq2328 qq2329) qq2340 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq2342 := @Cash.Proof.cLeaf ℝ qq7 qq1514 (⟨0, 399998, 0⟩) (⟨399998, 0, 0⟩) rfl
                                                       have qq2343 := @Cash.Proof.both ℝ _ qq1522 qq1749 qq1966 qq1750 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2342 qq1748 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2344 := @Cash.Proof.cLeaf ℝ qq7 qq1710 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                                                       have qq2345 := @Cash.Proof.cLeaf ℝ qq7 qq1755 (⟨0, 3199984, 0⟩) (⟨3199984, 0, 0⟩) rfl
                                                       have qq2346 := @Cash.Proof.both ℝ _ qq1718 qq1765 qq2040 qq2062 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2344 qq2345 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2347 := @Cash.Proof.both ℝ _ qq1867 qq1771 qq2279 qq2070 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2343 qq2346 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2348 := @Cash.Proof.cLeaf ℝ qq7 qq1672 (⟨0, 63999680000, 0⟩) (⟨63999680000, 0, 0⟩) rfl
                                                       have qq2349 := @Cash.Proof.cLeaf ℝ qq7 qq1780 (⟨0, 511997440000, 0⟩) (⟨511997440000, 0, 0⟩) rfl
                                                       have qq2350 := @Cash.Proof.right0 ℝ _ qq1934 qq1952 qq1788 Cash.Proof.z qq1952 qq2349 (@Cash.Proof.azl ℝ qq7 qq1952)
                                                       have qq2351 := @Cash.Proof.both ℝ _ qq1682 qq1788 qq1891 (Cash.Proof.node qq1934 qq1952) Cash.Proof.z qq1952 qq1952 qq2348 qq2350 (@Cash.Proof.azl ℝ qq7 qq1952)
                                                       have qq2352 := Cash.Proof.both _ _ _ _ _ _ _ qq2351 qq2347 (@Cash.Proof.azr ℝ qq7 qq1952)
                                                       have qq2353 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node qq2089 qq2282) qq2295 (Cash.Proof.node qq1839 qq1869) qq1952 (Cash.Proof.node qq1952 qq2295) qq2352
                                                         (@Cash.Proof.aj ℝ qq7 qq1952 qq2295)
                                                       have qq2354 := Cash.Proof.both _ _ _ _ _ _ _ qq2341 qq2353 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq2355 := Cash.Proof.both _ _ _ _ _ _ _ qq2324 qq2354 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq2357 := @Cash.Proof.cLeaf ℝ qq7 qq229 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                       have qq2358 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨10944065471302592124840187008, 0, 17856⟩) (⟨0, 10944065471302592124840187008, 17856⟩) rfl
                                                       have qq2359 := @Cash.Proof.cLeaf ℝ qq7 qq215 (⟨3999980000, 0, 0⟩) (⟨0, 3999980000, 0⟩) rfl
                                                       have qq2360 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨10944065471302592124840187008, 0, 17856⟩ Cash.Proof.eps) qq221 (Cash.Proof.leaf
                                                         ⟨0, 10944065471302592124840187008, 17856⟩ Cash.Proof.eps) qq2212 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2358 qq2359 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2361 := Cash.Proof.both _ _ _ _ _ _ _ qq2360 qq2357 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2362 := @Cash.Proof.cLeaf ℝ qq7 qq247 (⟨32768, 0, 0⟩) (⟨0, 32768, 0⟩) rfl
                                                       have qq2363 := @Cash.Proof.both ℝ _ qq240 qq264 qq2303 qq1707 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2361 qq2362 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2364 := @Cash.Proof.cLeaf ℝ qq7 qq318 (⟨51199744, 0, 0⟩) (⟨0, 51199744, 0⟩) rfl
                                                       have qq2365 := @Cash.Proof.both ℝ _ qq1030 qq324 (Cash.Proof.node qq2303 qq1707) qq1739 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2363 qq2364 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2366 := @Cash.Proof.cLeaf ℝ qq7 qq339 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
                                                       have qq2367 := @Cash.Proof.cLeaf ℝ qq7 qq365 (⟨127999360000, 0, 0⟩) (⟨0, 127999360000, 0⟩) rfl
                                                       have qq2368 := @Cash.Proof.cLeaf ℝ qq7 qq72 (⟨66080, 0, 0⟩) (⟨0, 66080, 0⟩) rfl
                                                       have qq2369 := @Cash.Proof.both ℝ _ qq371 qq1039 qq1890 qq2307 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2367 qq2368 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2370 := @Cash.Proof.both ℝ _ qq354 qq1041 qq1562 qq2309 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2366 qq2369 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2371 := @Cash.Proof.cLeaf ℝ qq7 qq815 (⟨12799936, 0, 0⟩) (⟨0, 12799936, 0⟩) rfl
                                                       have qq2372 := @Cash.Proof.cLeaf ℝ qq7 qq829 (⟨4096, 0, 0⟩) (⟨0, 4096, 0⟩) rfl
                                                       have qq2373 := @Cash.Proof.both ℝ _ qq821 qq835 qq1592 qq2194 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2371 qq2372 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2374 := @Cash.Proof.cLeaf ℝ qq7 qq859 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
                                                       have qq2375 := @Cash.Proof.both ℝ _ qq1035 qq882 qq2311 qq1563 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2373 qq2374 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2376 := @Cash.Proof.both ℝ _ qq1043 qq1044 (Cash.Proof.node qq1562 qq2309) (Cash.Proof.node qq2311 qq1563) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2370 qq2375
                                                         (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2377 := @Cash.Proof.cLeaf ℝ qq7 qq652 (⟨54399728, 0, 0⟩) (⟨0, 54399728, 0⟩) rfl
                                                       have qq2378 := Cash.Proof.both _ _ _ _ _ _ _ qq2376 qq2377 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2379 := Cash.Proof.both _ _ _ _ _ _ _ qq2365 qq2378 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2380 := @Cash.Proof.cLeaf ℝ qq7 qq1086 (⟨1023994880000, 0, 0⟩) (⟨0, 1023994880000, 0⟩) rfl
                                                       have qq2381 := @Cash.Proof.cLeaf ℝ qq7 qq1117 (⟨2047989760000, 0, 0⟩) (⟨0, 2047989760000, 0⟩) rfl
                                                       have qq2382 := @Cash.Proof.cLeaf ℝ qq7 qq552 (⟨19999900000000, 0, 0⟩) (⟨0, 19999900000000, 0⟩) rfl
                                                       have qq2383 := @Cash.Proof.both ℝ _ qq1123 qq1157 qq2114 qq2319 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2381 qq2382 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2384 := @Cash.Proof.both ℝ _ qq1092 qq1444 qq1613 qq2321 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2380 qq2383 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2385 := @Cash.Proof.cLeaf ℝ qq7 qq1225 (⟨511997440000, 0, 0⟩) (⟨0, 511997440000, 0⟩) rfl
                                                       have qq2386 := @Cash.Proof.cLeaf ℝ qq7 qq508 (⟨639996800000000, 0, 0⟩) (⟨0, 639996800000000, 0⟩) rfl
                                                       have qq2387 := @Cash.Proof.both ℝ _ qq1231 qq1244 qq1932 qq1911 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2385 qq2386 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2388 := @Cash.Proof.cLeaf ℝ qq7 qq1363 (⟨3199984, 0, 0⟩) (⟨0, 3199984, 0⟩) rfl
                                                       have qq2389 := @Cash.Proof.both ℝ _ qq1413 qq1369 qq2083 qq2060 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2387 qq2388 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2390 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq1092 qq1444) (Cash.Proof.node qq1413 qq1369)
                                                         (Cash.Proof.node qq1613 qq2321) qq2084 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2384 qq2389 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2391 := Cash.Proof.both _ _ _ _ _ _ _ qq2379 qq2390 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2392 := @Cash.Proof.cLeaf ℝ qq7 qq1194 (⟨0, 16384, 0⟩) (⟨16384, 0, 0⟩) rfl
                                                       have qq2393 := @Cash.Proof.cLeaf ℝ qq7 qq273 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
                                                       have qq2394 := @Cash.Proof.both ℝ _ qq1202 qq289 qq1708 qq1717 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2392 qq2393 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2395 := @Cash.Proof.cLeaf ℝ qq7 qq944 (⟨0, 51199744, 0⟩) (⟨51199744, 0, 0⟩) rfl
                                                       have qq2396 := @Cash.Proof.both ℝ _ qq1459 qq952 (Cash.Proof.node qq1708 qq1717) qq1742 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2394 qq2395 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2397 := Cash.Proof.right0 _ _ _ _ _ qq2396 (@Cash.Proof.azl ℝ qq7 qq11)
                                                       have qq2398 := @Cash.Proof.cLeaf ℝ qq7 qq362 (⟨0, 255998720000, 0⟩) (⟨255998720000, 0, 0⟩) rfl
                                                       have qq2399 := @Cash.Proof.both ℝ _ qq1461 qq372 qq2336 qq1787 qq11 Cash.Proof.z qq11 qq2397 qq2398 (@Cash.Proof.azr ℝ qq7 qq11)
                                                       have qq2400 := @Cash.Proof.cLeaf ℝ qq7 qq250 (⟨0, 32768, 0⟩) (⟨32768, 0, 0⟩) rfl
                                                       have qq2401 := @Cash.Proof.cLeaf ℝ qq7 qq1114 (⟨0, 4095979520000, 0⟩) (⟨4095979520000, 0, 0⟩) rfl
                                                       have qq2402 := @Cash.Proof.both ℝ _ qq267 qq1124 (Cash.Proof.leaf ⟨32768, 0, 0⟩ qq250) qq1667 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2400 qq2401 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2403 := Cash.Proof.both _ _ _ _ _ _ _ qq2402 qq2399 (@Cash.Proof.azl ℝ qq7 qq11)
                                                       have qq2404 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 15788948995367177465600000000, 17856⟩)
                                                         (⟨15788948995367177465600000000, 0, 17856⟩) rfl
                                                       have qq2405 := @Cash.Proof.cLeaf ℝ qq7 qq1360 (⟨0, 6399968, 0⟩) (⟨6399968, 0, 0⟩) rfl
                                                       have qq2406 := @Cash.Proof.cLeaf ℝ qq7 qq1222 (⟨0, 1023994880000, 0⟩) (⟨1023994880000, 0, 0⟩) rfl
                                                       have qq2407 := @Cash.Proof.both ℝ _ qq1370 qq1232 qq1593 qq1616 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2405 qq2406 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2408 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 15788948995367177465600000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1394 (Cash.Proof.leaf ⟨15788948995367177465600000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1630 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2404 qq2407 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2409 := Cash.Proof.both _ _ _ _ _ _ _ qq2408 qq2403 (@Cash.Proof.azl ℝ qq7 qq11)
                                                       have qq2410 := @Cash.Proof.cLeaf ℝ qq7 qq1307 (⟨0, 159999200000000, 0⟩) (⟨159999200000000, 0, 0⟩) rfl
                                                       have qq2411 := @Cash.Proof.cLeaf ℝ qq7 qq916 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                                       have qq2412 := @Cash.Proof.cLeaf ℝ qq7 qq1070 (⟨0, 2048, 0⟩) (⟨2048, 0, 0⟩) rfl
                                                       have qq2413 := @Cash.Proof.cLeaf ℝ qq7 qq650 (⟨0, 1999990000, 0⟩) (⟨1999990000, 0, 0⟩) rfl
                                                       have qq2414 := @Cash.Proof.cLeaf ℝ qq7 qq929 (⟨0, 31999840000, 0⟩) (⟨31999840000, 0, 0⟩) rfl
                                                       have qq2415 := @Cash.Proof.both ℝ _ qq997 qq939 qq2213 qq2233 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2413 qq2414 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2416 := @Cash.Proof.both ℝ _ qq1078 qq998 qq2195 (Cash.Proof.node qq2213 qq2233) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2412 qq2415 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2417 := Cash.Proof.both _ _ _ _ _ _ _ qq2411 qq2416 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                       have qq2418 := @Cash.Proof.cLeaf ℝ qq7 qq1083 (⟨0, 2047989760000, 0⟩) (⟨2047989760000, 0, 0⟩) rfl
                                                       have qq2419 := @Cash.Proof.aLeaf ℝ qq7 qq14 (⟨0, 200000, 0⟩) (⟨199999, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq2420 := @Cash.Proof.both ℝ _ qq1093 qq1331 qq2117 (Cash.Proof.leaf ⟨199999, 0, 0⟩ qq14) Cash.Proof.z qq15 qq15 qq2418 qq2419 (@Cash.Proof.azl ℝ qq7 qq15)
                                                       have qq2421 := Cash.Proof.both _ _ _ _ _ _ _ qq2420 qq2417 (@Cash.Proof.azr ℝ qq7 qq15)
                                                       have qq2422 := @Cash.Proof.both ℝ _ qq1315 (Cash.Proof.node qq1424 qq1472) qq1952 qq2295 Cash.Proof.z qq15 qq15 qq2410 qq2421 (@Cash.Proof.azl ℝ qq7 qq15)
                                                       have qq2423 := Cash.Proof.both _ _ _ _ _ _ _ qq2409 qq2422 (@Cash.Proof.aj ℝ qq7 qq11 qq15)
                                                       have qq2424 := Cash.Proof.both _ _ _ _ _ _ _ qq2391 qq2423 (@Cash.Proof.azl ℝ _ _)
                                                       have qq2427 := fun (qq1 : (¬qq4 ≤ qq5 ^ 2 :)) => have qq66 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq65 (@Cash.Proof.negLE ℝ _ qq4 _ qq1) :); have qq77 := (fun
                                                         (qq57 : Cash.L.D qq58 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq58)
                                                         (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq67) qq69 qq74 _ 5 1 _ qq57 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ qq60)) (Cash.L.packD _ _ qq66) (@Cash.L.topD ℝ qq7 qq75)
                                                         (@Eq.refl Bool true) :); have qq79 := (fun (qq55 : Cash.L.D qq56 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq4 _ _ _ 1 1
                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq77) (Cash.L.refute _ _ qq77) qq55 rfl :); have qq81 := (fun (qq53 : Cash.L.D qq54 6) => Cash.L.Product.conflict _ _ _
                                                         (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq4 _ _ _ 2 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq79) (Cash.L.refute _ _ qq77) qq53 rfl :);
                                                         have qq83 := (fun (qq51 : Cash.L.D qq52 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq4 _ _ _ 3 3 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                                         (Cash.L.refute _ _ qq81) (Cash.L.refute _ _ qq81) qq51 rfl :); have qq85 := (fun (qq49 : Cash.L.D qq50 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                         (@Cash.Proof.preB ℝ _ qq4 _ _ _ 6 6 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq83) (Cash.L.refute _ _ qq83) qq49 rfl :); have qq87 := (fun (qq47 : Cash.L.D qq48 6) =>
                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq4 _ _ _ 12 12 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq85)
                                                         (Cash.L.refute _ _ qq85) qq47 rfl :); have qq89 := (fun (qq45 : Cash.L.D qq46 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                         (@Cash.Proof.preB ℝ _ qq4 _ _ _ 24 24 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq87) (Cash.L.refute _ _ qq87) qq45 rfl :); have qq91 := (fun (qq43 : Cash.L.D qq44 6) =>
                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq4 _ _ _ 48 48 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq89)
                                                         (Cash.L.refute _ _ qq89) qq43 rfl :); have qq93 := (fun (qq41 : Cash.L.D qq42 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                         (@Cash.Proof.preB ℝ _ qq4 _ _ _ 96 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq91) (Cash.L.refute _ _ qq77) qq41 rfl :); have qq95 := (fun (qq39 : Cash.L.D qq40 6) =>
                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq4 _ _ _ 97 97 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq93)
                                                         (Cash.L.refute _ _ qq93) qq39 rfl :); have qq97 := (fun (qq37 : Cash.L.D qq38 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                         (@Cash.Proof.preB ℝ _ qq4 _ _ _ 194 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq95) (Cash.L.refute _ _ qq77) qq37 rfl :); have qq99 := (fun (qq35 : Cash.L.D qq36 6) =>
                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq4 _ _ _ 195 195 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq97)
                                                         (Cash.L.refute _ _ qq97) qq35 rfl :); have qq101 := (fun (qq33 : Cash.L.D qq34 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                         (@Cash.Proof.preB ℝ _ qq4 _ _ _ 390 390 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq99) (Cash.L.refute _ _ qq99) qq33 rfl :); have qq103 := (fun
                                                         (qq31 : Cash.L.D qq32 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq4 _ _ _ 780 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                                         (Cash.L.refute _ _ qq101) (Cash.L.refute _ _ qq77) qq31 rfl :); have qq105 := (fun (qq29 : Cash.L.D qq30 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                         (@Cash.Proof.preB ℝ _ qq4 _ _ _ 781 781 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq103) (Cash.L.refute _ _ qq103) qq29 rfl :); have qq107 := (fun
                                                         (qq27 : Cash.L.D qq28 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq4 _ _ _ 1562 1562 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                                         (Cash.L.refute _ _ qq105) (Cash.L.refute _ _ qq105) qq27 rfl :); have qq109 := (fun (qq25 : Cash.L.D qq26 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                         (@Cash.Proof.preB ℝ _ qq4 _ _ _ 3124 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq107) (Cash.L.refute _ _ qq77) qq25 rfl :); have qq111 := (fun
                                                         (qq23 : Cash.L.D qq24 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq4 _ _ _ 3125 3125 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                                         (Cash.L.refute _ _ qq109) (Cash.L.refute _ _ qq109) qq23 rfl :); have qq113 := (fun (qq21 : Cash.L.D qq22 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                         (@Cash.Proof.preB ℝ _ qq4 _ _ _ 6250 6250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq111) (Cash.L.refute _ _ qq111) qq21 rfl :); have qq115 := (fun
                                                         (qq19 : Cash.L.D qq20 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq4 _ _ _ 12500 12500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                                         (Cash.L.refute _ _ qq113) (Cash.L.refute _ _ qq113) qq19 rfl :); have qq117 := (fun (qq17 : Cash.L.D qq18 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                         (@Cash.Proof.preB ℝ _ qq4 _ _ _ 25000 25000 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq115) (Cash.L.refute _ _ qq115) qq17 rfl :); have qq119 := (fun
                                                         (qq16 : Cash.L.D qq9 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq8 _ _ _ (@Cash.Proof.preB ℝ _ qq4 _ _ _ 50000 50000 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                                         (Cash.L.refute _ _ qq117) (Cash.L.refute _ _ qq117) qq16 rfl :); have qq183 := (fun (qq6 : Cash.L.D (Cash.Proof.node qq11 qq15) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                         (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq9) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq13) (@Cash.Proof.left1 ℝ _ qq9 _ qq13 _ qq9 (@Cash.Proof.cLeaf ℝ _ qq12 _ _ rfl)
                                                         (@Cash.Proof.azr ℝ _ qq9)) (@Cash.Proof.left1 ℝ _ qq11 qq15 _ _ qq11 (@Cash.Proof.cLeaf ℝ _ qq14 _ _ rfl) (@Cash.Proof.azr ℝ _ qq11)) _ _ 6 _ (Cash.L.refute _ _ qq119)
                                                         (@Cash.L.topD ℝ qq7 qq13) (Cash.L.negD _ _ 5 qq181 (Cash.L.packD _ _ qq178)) qq6 rfl :); have qq187 := (Cash.L.negD _ _ _ qq186 (Cash.L.refute _ _ qq183) :);
                                                         have qq189 := (@Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq10) qq188) Cash.Proof.Kind.ge qq187 :); have qq258 := (@Cash.L.weaken ℝ _ qq54 1 3 rfl
                                                         (Cash.L.refute _ _ qq81) :); have qq259 := (fun (qq246 : Cash.L.D qq251 3) => Cash.L.orClash _ _ _ _ qq257 qq258 qq246 :);
                                                         have qq260 := (@Cash.L.unpackD ℝ qq7 qq251 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq259) :); have qq269 := (Cash.Proof.heqMul _ _ _ qq260
                                                         (Cash.Proof.mulL _ _ _ _ _ _ qq266 qq261 qq268) :); have qq280 := (@Cash.L.weaken ℝ _ qq32 1 3 rfl (Cash.L.refute _ _ qq103) :); have qq281 := (fun (qq270 : Cash.L.D qq274 3) =>
                                                         Cash.L.orClash _ _ _ _ qq279 qq280 qq270 :); have qq282 := (@Cash.L.unpackD ℝ qq7 qq274 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq281) :); have qq291 := (Cash.Proof.heqMul _ _ _ qq282
                                                         (Cash.Proof.mulL _ _ _ _ _ _ qq288 qq283 qq290) :); have qq307 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq245 (Cash.Proof.hadd _ _ _ _ _ qq269 qq291 qq298)
                                                         (Cash.Proof.both _ _ _ _ _ _ _ qq303 qq304 qq306) :); have qq336 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq307 qq327 (Cash.Proof.left0 _ _ _ _ _ qq334 qq335) :);
                                                         have qq771 := (fun (qq375 : Cash.L.D qq75 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq58)
                                                         (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq67) qq69 qq74 _ _ 1 _ (@Cash.L.topD ℝ qq7 qq58) (Cash.L.refute _ _ qq769) (Cash.L.packD _ _ qq66) qq375 rfl :);
                                                         have qq772 := (@Cash.L.unpackD ℝ qq7 qq75 Cash.Proof.Kind.gt (Cash.L.refute _ _ qq771) :); have qq778 := (Cash.Proof.hmul _ _ _ _ _ qq772 (@Cash.Proof.hpos ℝ qq7
                                                         (⟨100000, 0, 0⟩) rfl) qq777 :); have qq779 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq374 qq778 (@Cash.Proof.left0 ℝ _ qq371 qq372 _ _ _
                                                         (@Cash.Proof.right0 ℝ _ qq775 qq776 qq371 _ _ (@Cash.Proof.aj ℝ _ qq371 qq775) (@Cash.Proof.aj ℝ _ _ qq776)) (@Cash.Proof.aj ℝ _ _ qq372)) :);
                                                         have qq786 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ qq350 qq355) qq779 (Cash.Proof.right0 _ _ _ _ _ qq784 qq785) :);
                                                         have qq868 := (@Cash.L.weaken ℝ _ qq42 1 3 rfl (Cash.L.refute _ _ qq93) :); have qq875 := (fun (qq858 : Cash.L.D qq862 3) => Cash.L.orClash _ _ _ _ qq867 qq868
                                                         (Cash.L.negD _ _ _ qq873 qq858) :); have qq876 := (@Cash.L.unpackD ℝ qq7 qq862 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq875) :); have qq885 := (Cash.Proof.heqMul _ _ _ qq876
                                                         (Cash.Proof.mulL _ _ _ _ _ _ qq880 qq877 qq884) :); have qq886 := (Cash.Proof.hadd _ _ _ _ _ qq857 qq885 (@Cash.Proof.both ℝ _ _ qq855 _ qq883 _ _ _
                                                         (@Cash.Proof.right1 ℝ _ qq881 qq882 _ _ _ (@Cash.Proof.aj ℝ _ _ qq882) (@Cash.Proof.aj ℝ _ qq881 _)) (@Cash.Proof.ajs ℝ _ qq855 qq883) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                         have qq897 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq846 qq886 (Cash.Proof.both _ _ _ _ _ _ _ qq893 qq895 qq896) :);
                                                         have qq915 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq786 qq897 (Cash.Proof.left0 _ _ _ _ _ qq913 qq914) :);
                                                         have qq1027 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq915 qq1004 qq1026 :);
                                                         have qq1069 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq336 qq1027 qq1068 :);
                                                         have qq1477 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq1069 qq1431 qq1476 :); have qq1799 := (@Cash.L.weaken ℝ _ qq38 1 3 rfl (Cash.L.refute _ _ qq97) :);
                                                         have qq1804 := (fun (qq1791 : Cash.L.D qq1793 3) => Cash.L.orClash _ _ _ _ qq1798 qq1799 (Cash.L.negD _ _ _ qq1802 qq1791) :);
                                                         have qq1805 := (@Cash.L.unpackD ℝ qq7 qq1793 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1804) :); have qq1814 := (Cash.Proof.heqMul _ _ _ qq1805
                                                         (Cash.Proof.mulL _ _ _ _ _ _ qq1806 qq1809 qq1813) :); have qq1820 := (Cash.Proof.hadd _ _ _ _ _ qq1790 qq1814 (Cash.Proof.right1 _ _ _ _ _ qq1818 qq1819) :);
                                                         have qq1830 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1778 qq1820 qq1829 :);
                                                         have qq1846 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1691 qq1830 qq1845 :);
                                                         have qq1874 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq1635 qq1846 qq1873 :); have qq1978 := (@Cash.L.weaken ℝ _ qq26 1 3 rfl (Cash.L.refute _ _ qq109) :);
                                                         have qq1983 := (fun (qq1970 : Cash.L.D qq1972 3) => Cash.L.orClash _ _ _ _ qq1977 qq1978 (Cash.L.negD _ _ _ qq1981 qq1970) :);
                                                         have qq1984 := (@Cash.L.unpackD ℝ qq7 qq1972 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1983) :); have qq1993 := (Cash.Proof.heqMul _ _ _ qq1984
                                                         (Cash.Proof.mulL _ _ _ _ _ _ qq1985 qq1988 qq1992) :); have qq1999 := (Cash.Proof.hadd _ _ _ _ _ qq1969 qq1993 (Cash.Proof.right1 _ _ _ _ _ qq1997 qq1998) :);
                                                         have qq2023 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1999 (Cash.Proof.heqMul _ _ _ qq2012 qq2016) qq2022 :);
                                                         have qq2078 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq2023 qq2065 qq2077 :);
                                                         have qq2096 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1957 qq2078 qq2095 :);
                                                         have qq2299 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq2096 qq2264 qq2298 :);
                                                         have qq2356 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq1874 qq2299 qq2355 :);
                                                         have qq2425 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq1477 qq2356 qq2424 :); have qq2426 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq189 qq2425
                                                         (@Cash.Proof.both ℝ _ _ qq188 qq11 qq15 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq10 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ qq14 _ _ (@Eq.refl Bool true))
                                                         (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) :); (Cash.Proof.hfalse qq2426 :)
                                                       exact Classical.byContradiction qq2427))) (q.near j)).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                       let qq2 := t.toDial
                                                                                                                       let qq3 := qq2.I
                                                                                                                       let qq4 := Inv.Scale.dust qq3 ^ 8
                                                                                                                       let qq6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                                       let qq7 := qq2.n
                                                                                                                       let qq8 : ℝ := Nat.cast qq7
                                                                                                                       let qq9 := Cash.Proof.pre qq8 1 Cash.Proof.eps
                                                                                                                       let qq10 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq9
                                                                                                                       let qq11 := Cash.Proof.pre (Cash.L.Lg qq10) 1 Cash.Proof.eps
                                                                                                                       let qq12 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq11
                                                                                                                       have qq13 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                       have qq14 := Cash.Proof.left0 _ _ _ _ _ qq13 (@Cash.Proof.azl ℝ qq6 qq10)
                                                                                                                       have qq15 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 0⟩) rfl)
                                                                                                                       have qq18 := @Cash.Proof.cLeaf ℝ qq6 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have qq19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq8) qq18
                                                                                                                       have qq20 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq9)
                                                                                                                       have qq21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq6) qq19 qq20
                                                                                                                       let qq25 : ℝ := Nat.cast qq2.N
                                                                                                                       let qq44 : ℝ := Nat.cast qq3.G
                                                                                                                       let qq63 := qq3.L
                                                                                                                       have qq69 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                                                                       have qq70 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                                                                       have qq71 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                                                       have qq72 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _)
                                                                                                                         (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                                                                         (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq69 (@Cash.Proof.hpos ℝ qq6 (⟨4, 0, 0⟩) rfl)
                                                                                                                         (@Cash.Proof.hpos ℝ qq6 (⟨2, 0, 0⟩) rfl) qq70 qq71
                                                                                                                       have qq73 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                                                                       have qq74 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                                                                       have qq75 := Cash.L.assemble _ _ _ _ _ _ qq72 qq72 (@Cash.Proof.hpos ℝ qq6 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6
                                                                                                                         (⟨8, 0, 0⟩) rfl) qq73 qq74
                                                                                                                       have qq76 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                                                                                                       have qq77 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩)
                                                                                                                         (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                                                                       have qq78 := Cash.L.assemble _ _ _ _ _ _ qq75 qq76 (@Cash.Proof.hpos ℝ qq6 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6
                                                                                                                         (⟨15625, 0, 0⟩) rfl) qq77 (@Cash.Proof.ajs ℝ _ _ _)
                                                                                                                       have qq79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩)
                                                                                                                         (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                                                                       have qq80 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq6 (⟨1000000, 0, 0⟩) rfl) qq79 qq15
                                                                                                                       have qq81 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                                                                                                       have qq82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq6 1000000) qq81
                                                                                                                       have qq83 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq63) qq82 (@Cash.Proof.ajs ℝ _ _ _)
                                                                                                                       have qq84 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq83 (And.left (Dial.pay qq2))
                                                                                                                       have qq85 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                                                                                                       have qq86 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq63 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have qq87 := Cash.Proof.both _ _ _ _ _ _ _ qq85 qq86 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                                                       have qq88 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩)
                                                                                                                         (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                                                                       have qq89 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre qq63 1 Cash.Proof.eps)
                                                                                                                       have qq90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) qq89 (@Eq.refl Bool true)
                                                                                                                       have qq91 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩
                                                                                                                         (Cash.Proof.pre qq63 1 Cash.Proof.eps))
                                                                                                                       have qq92 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 999999⟩) rfl)
                                                                                                                         (Cash.Proof.mulL _ _ _ _ _ _ qq88 qq90 qq91) (Cash.L.negD _ _ 5 qq87 (Cash.L.packD _ _ qq84))
                                                                                                                       have qq93 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have qq94 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq63 1 Cash.Proof.eps) (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                                                                                                       have qq95 := Cash.Proof.both _ _ _ _ _ _ _ qq93 qq94 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                                                       have qq96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩)
                                                                                                                         (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                                                                       have qq97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq89 rfl
                                                                                                                       have qq98 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                                         (Cash.Proof.pre qq63 1 Cash.Proof.eps))
                                                                                                                       have qq99 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq6 (⟨1000000, 0, 0⟩) rfl)
                                                                                                                         (Cash.Proof.mulL _ _ _ _ _ _ qq96 qq97 qq98) (Cash.L.negD _ _ _ qq95 qq92)
                                                                                                                       have qq100 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                                                         ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have qq101 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                                                                                                       have qq102 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                                         (Cash.Proof.pre qq63 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                       have qq103 := Cash.Proof.both _ _ _ _ _ _ _ qq102 qq101 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                                                       have qq104 := Cash.Proof.both _ _ _ _ _ _ _ qq100 qq103 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                                                       have qq105 := @Cash.L.topD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                                                         ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                                                                                         (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                                                                         ⟨6, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
                                                                                                                       have qq107 := fun (qq68 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 1 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) qq78 (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                                                                         (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                                                                         (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                                                                         (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) _ _ _ 7 qq68 qq80 qq99 (Cash.L.negD _ _ _ qq104 qq105) rfl
                                                                                                                       have qq109 := fun (qq67 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 2 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq63 _ _ _ 1 1
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq107) (Cash.L.refute _ _ qq107) qq67 rfl
                                                                                                                       have qq111 := fun (qq66 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 4 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq63 _ _ _ 2 2
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq109) (Cash.L.refute _ _ qq109) qq66 rfl
                                                                                                                       have qq113 := fun (qq65 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 8 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq63 _ _ _ 4 4
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq111) (Cash.L.refute _ _ qq111) qq65 rfl
                                                                                                                       have qq115 := fun (qq64 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 16 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq63 _ _ _ 8 8
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq113) (Cash.L.refute _ _ qq113) qq64 rfl
                                                                                                                       have qq117 := fun (qq62 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 32 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq63 _ _ _ 16 16
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq115) (Cash.L.refute _ _ qq115) qq62 rfl
                                                                                                                       have qq118 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq63)
                                                                                                                       have qq119 := Cash.Proof.preB qq63 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq119 rfl
                                                                                                                       have qq121 := Cash.Proof.preB qq63 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq121 rfl
                                                                                                                       have qq123 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq118 qq120) qq122
                                                                                                                       have qq124 := Cash.Proof.preB qq63 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq124 rfl
                                                                                                                       have qq126 := Cash.Proof.preB qq63 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq126 rfl
                                                                                                                       have qq128 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq123 qq125) qq127
                                                                                                                       have qq129 := Cash.Proof.preB qq63 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq129 rfl
                                                                                                                       have qq131 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq63 32 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have qq132 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ qq128 qq130) qq131
                                                                                                                       have qq133 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq44) qq132 (@Cash.Proof.ajs ℝ _ _ _)
                                                                                                                       have qq134 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq133 (And.left (And.right (Dial.pay qq2)))
                                                                                                                       have qq135 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq63 32 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                       have qq136 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq44 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have qq137 := Cash.Proof.both _ _ _ _ _ _ _ qq135 qq136 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                                                       have qq138 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq44 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                       have qq139 := Cash.Proof.both _ _ _ _ _ _ _ qq131 qq138 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                                                       have qq140 := Cash.L.negD _ _ 6 qq139 (Cash.L.negD _ _ 5 qq137 (Cash.L.packD _ _ qq134))
                                                                                                                       have qq141 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                                         (Cash.Proof.pre qq44 1 Cash.Proof.eps))
                                                                                                                       have qq142 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                                         (Cash.Proof.pre qq63 32 Cash.Proof.eps))
                                                                                                                       have qq143 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq44 1 Cash.Proof.eps))
                                                                                                                       have qq144 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                                         (Cash.Proof.pre qq63 32 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                       have qq145 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                                         (Cash.Proof.pre qq44 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                                                                                                       have qq146 := @Cash.L.topD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                                                         ⟨1, 0, 0⟩ (Cash.Proof.pre qq44 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                                                                                         (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 32 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                                                                                                                       have qq148 := fun (qq61 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq44 1 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.OrderBox.conflict _ _ _ _ _ _ qq141 qq142 (Cash.Proof.left0 _ _ _ _ _ qq135 qq143)
                                                                                                                         (Cash.Proof.left1 _ _ _ _ _ qq144 qq145) _ _ 5 _ qq61 (Cash.L.refute _ _ qq117) qq140 qq146 (@Eq.refl Bool true)
                                                                                                                       have qq150 := fun (qq60 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq44 2 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq44 _ _ _ 1 1
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq148) (Cash.L.refute _ _ qq148) qq60 rfl
                                                                                                                       have qq152 := fun (qq59 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq44 4 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq44 _ _ _ 2 2
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq150) (Cash.L.refute _ _ qq150) qq59 rfl
                                                                                                                       have qq154 := fun (qq58 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq44 8 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq44 _ _ _ 4 4
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq152) (Cash.L.refute _ _ qq152) qq58 rfl
                                                                                                                       have qq156 := fun (qq57 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq44 9 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq44 _ _ _ 8 1
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq154) (Cash.L.refute _ _ qq148) qq57 rfl
                                                                                                                       have qq158 := fun (qq56 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq44 18 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq44 _ _ _ 9 9
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq156) (Cash.L.refute _ _ qq156) qq56 rfl
                                                                                                                       have qq160 := fun (qq55 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq44 19 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq44 _ _ _ 18 1
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq158) (Cash.L.refute _ _ qq148) qq55 rfl
                                                                                                                       have qq162 := fun (qq54 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq44 38 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq44 _ _ _ 19 19
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq160) (Cash.L.refute _ _ qq160) qq54 rfl
                                                                                                                       have qq164 := fun (qq53 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq44 39 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq44 _ _ _ 38 1
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq162) (Cash.L.refute _ _ qq148) qq53 rfl
                                                                                                                       have qq166 := fun (qq52 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq44 78 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq44 _ _ _ 39 39
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq164) (Cash.L.refute _ _ qq164) qq52 rfl
                                                                                                                       have qq168 := fun (qq51 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq44 156 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq44 _ _ _ 78 78
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq166) (Cash.L.refute _ _ qq166) qq51 rfl
                                                                                                                       have qq170 := fun (qq50 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq44 312 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq44 _ _ _ 156 156
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq168) (Cash.L.refute _ _ qq168) qq50 rfl
                                                                                                                       have qq172 := fun (qq49 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq44 624 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq44 _ _ _ 312 312
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq170) (Cash.L.refute _ _ qq170) qq49 rfl
                                                                                                                       have qq174 := fun (qq48 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq44 625 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq44 _ _ _ 624 1
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq172) (Cash.L.refute _ _ qq148) qq48 rfl
                                                                                                                       have qq176 := fun (qq47 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq44 1250 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq44 _ _ _ 625 625
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq174) (Cash.L.refute _ _ qq174) qq47 rfl
                                                                                                                       have qq178 := fun (qq46 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq44 2500 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq44 _ _ _ 1250 1250
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq176) (Cash.L.refute _ _ qq176) qq46 rfl
                                                                                                                       have qq180 := fun (qq45 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq44 5000 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq44 _ _ _ 2500 2500
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq178) (Cash.L.refute _ _ qq178) qq45 rfl
                                                                                                                       have qq182 := fun (qq43 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq44 10000 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq44 _ _ _ 5000 5000
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq180) (Cash.L.refute _ _ qq180) qq43 rfl
                                                                                                                       have qq183 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq44)
                                                                                                                       have qq184 := Cash.Proof.preB qq44 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq185 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq184 rfl
                                                                                                                       have qq186 := Cash.Proof.preB qq44 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq187 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq186 rfl
                                                                                                                       have qq188 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq183 qq185) qq187
                                                                                                                       have qq189 := Cash.Proof.preB qq44 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq190 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq189 rfl
                                                                                                                       have qq191 := Cash.Proof.preB qq44 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq192 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq191 rfl
                                                                                                                       have qq193 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq188 qq190)
                                                                                                                         (@Cash.Proof.normAtom ℝ qq6 qq44) qq192
                                                                                                                       have qq194 := Cash.Proof.preB qq44 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq195 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq194 rfl
                                                                                                                       have qq196 := Cash.Proof.preB qq44 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq197 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq196 rfl
                                                                                                                       have qq198 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq193 qq195)
                                                                                                                         (@Cash.Proof.normAtom ℝ qq6 qq44) qq197
                                                                                                                       have qq199 := Cash.Proof.preB qq44 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq200 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq199 rfl
                                                                                                                       have qq201 := Cash.Proof.preB qq44 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq201 rfl
                                                                                                                       have qq203 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq198 qq200)
                                                                                                                         (@Cash.Proof.normAtom ℝ qq6 qq44) qq202
                                                                                                                       have qq204 := Cash.Proof.preB qq44 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq205 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq204 rfl
                                                                                                                       have qq206 := Cash.Proof.preB qq44 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq207 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq206 rfl
                                                                                                                       have qq208 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq203 qq205) qq207
                                                                                                                       have qq209 := Cash.Proof.preB qq44 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq209 rfl
                                                                                                                       have qq211 := Cash.Proof.preB qq44 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq212 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq211 rfl
                                                                                                                       have qq213 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq208 qq210) qq212
                                                                                                                       have qq214 := Cash.Proof.preB qq44 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq215 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq214 rfl
                                                                                                                       have qq216 := Cash.Proof.powSucc _ _ _ _ _ qq213 (@Cash.Proof.normAtom ℝ qq6 qq44) qq215
                                                                                                                       have qq217 := Cash.Proof.preB qq44 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq218 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq217 rfl
                                                                                                                       have qq219 := Cash.Proof.preB qq44 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq220 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq219 rfl
                                                                                                                       have qq221 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq216 qq218) qq220
                                                                                                                       have qq222 := Cash.Proof.preB qq44 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq223 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq222 rfl
                                                                                                                       have qq224 := Cash.Proof.preB qq44 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq225 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq224 rfl
                                                                                                                       have qq226 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq221 qq223) qq225
                                                                                                                       have qq227 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq44 10000 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have qq228 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq25) (Cash.Proof.normNeg _ _ _ qq226 qq227)
                                                                                                                         (@Cash.Proof.ajs ℝ _ _ _)
                                                                                                                       have qq229 := And.left (And.right (And.right (And.right (Dial.pay qq2))))
                                                                                                                       have qq230 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq228 qq229
                                                                                                                       have qq231 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq44 10000 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                       have qq232 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq25 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have qq233 := Cash.Proof.both _ _ _ _ _ _ _ qq231 qq232 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                                                       have qq234 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq25 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                       have qq235 := Cash.Proof.both _ _ _ _ _ _ _ qq227 qq234 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                                                       have qq236 := Cash.L.negD _ _ 6 qq235 (Cash.L.negD _ _ 5 qq233 (Cash.L.packD _ _ qq230))
                                                                                                                       have qq237 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                                         (Cash.Proof.pre qq25 1 Cash.Proof.eps))
                                                                                                                       have qq238 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                                         (Cash.Proof.pre qq44 10000 Cash.Proof.eps))
                                                                                                                       have qq239 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 1 Cash.Proof.eps))
                                                                                                                       have qq240 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                                         (Cash.Proof.pre qq44 10000 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                       have qq241 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                                         (Cash.Proof.pre qq25 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                                                                                                       have qq242 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                                         (Cash.Proof.pre qq44 10000 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have qq243 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                                         (Cash.Proof.pre qq25 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                       have qq244 := Cash.Proof.both _ _ _ _ _ _ _ qq242 qq243 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                                                       have qq245 := @Cash.L.topD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                                                         ⟨1, 0, 0⟩ (Cash.Proof.pre qq44 10000 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                                                                                         (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                                                                                                                       have qq247 := fun (qq42 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 1 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.OrderBox.conflict _ _ _ _ _ _ qq237 qq238 (Cash.Proof.left0 _ _ _ _ _ qq231 qq239)
                                                                                                                         (Cash.Proof.left0 _ _ _ _ _ qq240 qq241) _ _ 5 7 qq42 (Cash.L.refute _ _ qq182) qq236 (Cash.L.negD _ _ _ qq244 qq245)
                                                                                                                         (@Eq.refl Bool true)
                                                                                                                       have qq249 := fun (qq41 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 2 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 1 1
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq247) (Cash.L.refute _ _ qq247) qq41 rfl
                                                                                                                       have qq251 := fun (qq40 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 4 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 2 2
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq249) (Cash.L.refute _ _ qq249) qq40 rfl
                                                                                                                       have qq253 := fun (qq39 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 8 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 4 4
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq251) (Cash.L.refute _ _ qq251) qq39 rfl
                                                                                                                       have qq255 := fun (qq38 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 9 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 8 1
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq253) (Cash.L.refute _ _ qq247) qq38 rfl
                                                                                                                       have qq257 := fun (qq37 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 18 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 9 9
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq255) (Cash.L.refute _ _ qq255) qq37 rfl
                                                                                                                       have qq259 := fun (qq36 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 19 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 18 1
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq257) (Cash.L.refute _ _ qq247) qq36 rfl
                                                                                                                       have qq261 := fun (qq35 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 38 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 19 19
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq259) (Cash.L.refute _ _ qq259) qq35 rfl
                                                                                                                       have qq263 := fun (qq34 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 39 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 38 1
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq261) (Cash.L.refute _ _ qq247) qq34 rfl
                                                                                                                       have qq265 := fun (qq33 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 78 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 39 39
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq263) (Cash.L.refute _ _ qq263) qq33 rfl
                                                                                                                       have qq267 := fun (qq32 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 156 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 78 78
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq265) (Cash.L.refute _ _ qq265) qq32 rfl
                                                                                                                       have qq269 := fun (qq31 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 312 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 156 156
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq267) (Cash.L.refute _ _ qq267) qq31 rfl
                                                                                                                       have qq271 := fun (qq30 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 624 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 312 312
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq269) (Cash.L.refute _ _ qq269) qq30 rfl
                                                                                                                       have qq273 := fun (qq29 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 625 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 624 1
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq271) (Cash.L.refute _ _ qq247) qq29 rfl
                                                                                                                       have qq275 := fun (qq28 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 1250 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 625 625
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq273) (Cash.L.refute _ _ qq273) qq28 rfl
                                                                                                                       have qq277 := fun (qq27 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 2500 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 1250 1250
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq275) (Cash.L.refute _ _ qq275) qq27 rfl
                                                                                                                       have qq279 := fun (qq26 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 5000 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 2500 2500
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq277) (Cash.L.refute _ _ qq277) qq26 rfl
                                                                                                                       have qq281 := fun (qq24 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 10000 Cash.Proof.eps)) 6) =>
                                                                                                                         Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 5000 5000
                                                                                                                         (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq279) (Cash.L.refute _ _ qq279) qq24 rfl
                                                                                                                       have qq282 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq25)
                                                                                                                       have qq283 := Cash.Proof.preB qq25 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq284 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq283 rfl
                                                                                                                       have qq285 := Cash.Proof.preB qq25 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq286 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq285 rfl
                                                                                                                       have qq287 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq282 qq284) qq286
                                                                                                                       have qq288 := Cash.Proof.preB qq25 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq289 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq288 rfl
                                                                                                                       have qq290 := Cash.Proof.preB qq25 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq291 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq290 rfl
                                                                                                                       have qq292 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq287 qq289)
                                                                                                                         (@Cash.Proof.normAtom ℝ qq6 qq25) qq291
                                                                                                                       have qq293 := Cash.Proof.preB qq25 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq294 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq293 rfl
                                                                                                                       have qq295 := Cash.Proof.preB qq25 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq296 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq295 rfl
                                                                                                                       have qq297 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq292 qq294)
                                                                                                                         (@Cash.Proof.normAtom ℝ qq6 qq25) qq296
                                                                                                                       have qq298 := Cash.Proof.preB qq25 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq299 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq298 rfl
                                                                                                                       have qq300 := Cash.Proof.preB qq25 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq301 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq300 rfl
                                                                                                                       have qq302 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq297 qq299)
                                                                                                                         (@Cash.Proof.normAtom ℝ qq6 qq25) qq301
                                                                                                                       have qq303 := Cash.Proof.preB qq25 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq304 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq303 rfl
                                                                                                                       have qq305 := Cash.Proof.preB qq25 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq306 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq305 rfl
                                                                                                                       have qq307 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq302 qq304) qq306
                                                                                                                       have qq308 := Cash.Proof.preB qq25 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq309 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq308 rfl
                                                                                                                       have qq310 := Cash.Proof.preB qq25 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq311 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq310 rfl
                                                                                                                       have qq312 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq307 qq309) qq311
                                                                                                                       have qq313 := Cash.Proof.preB qq25 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq314 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq313 rfl
                                                                                                                       have qq315 := Cash.Proof.powSucc _ _ _ _ _ qq312 (@Cash.Proof.normAtom ℝ qq6 qq25) qq314
                                                                                                                       have qq316 := Cash.Proof.preB qq25 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq317 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq316 rfl
                                                                                                                       have qq318 := Cash.Proof.preB qq25 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq319 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq318 rfl
                                                                                                                       have qq320 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq315 qq317) qq319
                                                                                                                       have qq321 := Cash.Proof.preB qq25 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq322 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq321 rfl
                                                                                                                       have qq323 := Cash.Proof.preB qq25 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq324 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq323 rfl
                                                                                                                       have qq325 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq320 qq322) qq324
                                                                                                                       have qq326 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq25 10000 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have qq327 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq8) (Cash.Proof.normNeg _ _ _ qq325 qq326)
                                                                                                                         (@Cash.Proof.ajs ℝ _ qq10 _)
                                                                                                                       have qq328 := And.right (And.right (And.right (And.right (Dial.pay qq2))))
                                                                                                                       have qq329 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq327 (And.left qq328)
                                                                                                                       have qq330 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq25 10000 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                       have qq331 := Cash.Proof.both _ _ _ _ _ _ _ qq330 qq18 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                                                       have qq332 := @Cash.Proof.cLeaf ℝ qq6 qq9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                       have qq333 := Cash.Proof.both _ _ _ _ _ _ _ qq326 qq332 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                                                       have qq334 := Cash.L.negD _ _ 6 qq333 (Cash.L.negD _ _ 5 qq331 (Cash.L.packD _ _ qq329))
                                                                                                                       have qq335 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                                         (Cash.Proof.pre qq25 10000 Cash.Proof.eps))
                                                                                                                       have qq336 := Cash.Proof.left0 _ _ _ _ _ qq330 (@Cash.Proof.azl ℝ qq6 qq10)
                                                                                                                       have qq337 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                                         (Cash.Proof.pre qq25 10000 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                       have qq338 := Cash.Proof.left1 _ _ _ _ _ qq337 (@Cash.Proof.azr ℝ qq6 qq12)
                                                                                                                       have qq339 := @Cash.L.topD ℝ qq6 (Cash.Proof.node qq12 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                                                                         (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 10000 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                                                                                                                       have qq341 := fun (qq23 : Cash.L.D qq10 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                                                                         (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq10) qq335 qq336 qq338 _ _ 5 _ qq23 (Cash.L.refute _ _ qq281) qq334 qq339
                                                                                                                         (@Eq.refl Bool true)
                                                                                                                       have qq342 := @Cash.L.weaken ℝ _ qq10 1 3 rfl (Cash.L.refute _ _ qq341)
                                                                                                                       have qq344 := fun (qq17 : qq8 = 0) => have qq22 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq21 qq17 :);
                                                                                                                         have qq343 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ qq22) (Cash.L.negD _ _ _ qq18 qq342) :);
                                                                                                                         (Cash.L.botD _ qq343 :)
                                                                                                                       have qq349 := fun (qq16 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                                                                         ⟨0, 1, 0⟩ qq9)) 1) => have qq348 := (fun (qq345 : 1 ≤ qq8) =>
                                                                                                                         have qq346 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq8 _ qq10 _ _
                                                                                                                         (@Cash.Proof.normAtom ℝ qq6 qq8) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) qq93)
                                                                                                                         (@Cash.Proof.ajs ℝ _ qq10 _)) qq345 :); have qq347 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq346)
                                                                                                                         (@Cash.L.negD ℝ _ _ _ 1 (@Cash.Proof.both ℝ _ _ _ _ qq10 _ _ _ qq93 qq332
                                                                                                                         (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) qq16) :); (Cash.L.botD _ qq347 :) :);
                                                                                                                         (Or.elim (Cash.L.Rules.natGap qq7) qq344 qq348 :)
                                                                                                                       have qq350 := Cash.Proof.both _ _ _ _ _ _ _ qq93 qq332 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                                                       have qq351 := Cash.L.negD _ _ _ qq350 (Cash.L.refute _ _ qq349)
                                                                                                                       have qq353 := fun (qq5 : Cash.L.D qq12 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                                                                         (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq10) (@Cash.L.linkOne ℝ qq6 Cash.L.Rules.realLaw) qq14
                                                                                                                         (@Cash.Proof.azr ℝ qq6 qq12) _ 1 5 _ (@Cash.L.topD ℝ qq6 qq10) qq15 qq351 qq5 rfl
                                                                                                                       have qq354 := @Cash.L.unpackD ℝ qq6 qq12 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq353)
                                                                                                                       let qq356 := Inv.Scale.H qq3
                                                                                                                       let qq357 := qq356⁻¹
                                                                                                                       let qq358 := Cash.Proof.pre (Real.log qq357) 1 Cash.Proof.eps
                                                                                                                       let qq359 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq358
                                                                                                                       let qq360 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq357 8 Cash.Proof.eps)
                                                                                                                       let qq361 := Cash.Proof.pre (Cash.L.Lg qq360) 1 Cash.Proof.eps
                                                                                                                       have qq362 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq360
                                                                                                                       let qq364 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq357 1 Cash.Proof.eps)
                                                                                                                       have qq371 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq356 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have qq372 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq356) qq371
                                                                                                                       have qq373 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq356 1 Cash.Proof.eps))
                                                                                                                       have qq374 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq6) qq372 qq373
                                                                                                                       have qq377 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq6) (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                                                       have qq378 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq8) qq377 (@Cash.Proof.azr ℝ qq6 qq10)
                                                                                                                       have qq379 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq378 (@Cash.Rules.natNonneg ℝ qq6 qq7)
                                                                                                                       have qq380 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq356 qq8 _ _ _
                                                                                                                         (@Cash.Proof.normAtom ℝ qq6 qq356) qq19 (@Cash.Proof.ajs ℝ _ _ _)) (And.left (And.right qq328))
                                                                                                                       have qq381 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ qq10 _ _ _ _ qq332 qq371 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z))
                                                                                                                         (Cash.L.packD _ _ qq380)
                                                                                                                       have qq382 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq356) (@Cash.Proof.normAtom ℝ _ _)
                                                                                                                       have qq383 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq356 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                       have qq384 := Cash.Proof.left1 _ _ _ _ _ qq383 (@Cash.Proof.azr ℝ qq6 qq10)
                                                                                                                       let qq385 := Cash.Proof.pre (Real.log qq356) 1 Cash.Proof.eps
                                                                                                                       have qq386 := @Cash.Proof.cLeaf ℝ qq6 qq385 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                       have qq387 := Cash.Proof.left1 _ _ _ _ _ qq386 (@Cash.Proof.azr ℝ qq6 qq12)
                                                                                                                       have qq388 := @Cash.L.topD ℝ qq6 (Cash.Proof.node qq12 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq385))
                                                                                                                       have qq390 := fun (qq376 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq356 1 Cash.Proof.eps)) 2) =>
                                                                                                                         Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq10) qq382 qq384 qq387 5 _ 6 _
                                                                                                                         (Cash.L.packD _ _ qq379) qq376 qq381 qq388 (@Eq.refl Bool true)
                                                                                                                       have qq391 := Cash.L.negD _ _ _ qq371 (Cash.L.refute _ _ qq390)
                                                                                                                       have qq393 := fun (qq370 : qq356 < 0) => have qq375 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq374 qq370 :);
                                                                                                                         have qq392 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ qq375) qq391 :); (Cash.L.botD _ qq392 :)
                                                                                                                       have qq395 := fun (qq365 : Cash.L.D qq364 2) => have qq369 := (fun (qq366 : 0 ≤ qq356⁻¹) =>
                                                                                                                         have qq367 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ qq364 _ qq364
                                                                                                                         (@Cash.Proof.invOther ℝ _ qq356 qq356 _ qq364 (@Cash.Proof.normAtom ℝ _ qq356) (@Cash.Proof.normAtom ℝ _ qq356)
                                                                                                                         (@Cash.Proof.normAtom ℝ _ qq357)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq6)
                                                                                                                         (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ qq364)) qq366 :); have qq368 := (Cash.L.intersect _ 5 _
                                                                                                                         (Cash.L.packD _ _ qq367) qq365 :); (Cash.L.botD _ qq368 :) :);
                                                                                                                         (Or.elim (And.left (@Cash.Rules.inv_rule ℝ qq6 qq356)) qq369 qq393 :)
                                                                                                                       let qq397 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq357 2 Cash.Proof.eps)
                                                                                                                       have qq398 := Cash.Proof.preB qq357 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq399 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq398 rfl
                                                                                                                       let qq401 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq357 4 Cash.Proof.eps)
                                                                                                                       have qq402 := Cash.Proof.preB qq357 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq403 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq402 rfl
                                                                                                                       have qq405 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq357) (@Cash.Proof.normAtom ℝ _ _)
                                                                                                                       have qq406 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq357)
                                                                                                                       have qq407 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq406 qq399) qq403
                                                                                                                       have qq408 := Cash.Proof.preB qq357 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                                                                       have qq409 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq408 rfl
                                                                                                                       have qq410 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq357 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have qq411 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq357) qq410
                                                                                                                       have qq412 := @Cash.Proof.aj ℝ qq6 qq360 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq357 1 Cash.Proof.eps))
                                                                                                                       have qq413 := Cash.Proof.normSub qq4 _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq407 qq409) qq411 qq412
                                                                                                                       have qq415 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq357 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                       have qq416 := Cash.Proof.left1 _ _ _ _ _ qq415 (@Cash.Proof.azr ℝ qq6 qq360)
                                                                                                                       have qq417 := @Cash.Proof.cLeaf ℝ qq6 qq358 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                       have qq418 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq361)
                                                                                                                       have qq419 := @Cash.Proof.cLeaf ℝ qq6 qq358 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have qq420 := @Cash.Proof.cLeaf ℝ qq6 qq361 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                       have qq421 := Cash.Proof.both _ _ _ _ _ _ _ qq419 qq420 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                                                       have qq422 := @Cash.L.topD ℝ qq6 (Cash.Proof.node qq359 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq361))
                                                                                                                       have qq435 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 6⟩) (⟨0, 1, 6⟩) (@Cash.Proof.epsR ℝ qq6 qq358) rfl
                                                                                                                       have qq436 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 6⟩) (@Cash.Proof.epsR ℝ qq6 qq361) rfl
                                                                                                                       have qq437 := Cash.Proof.mulL _ _ _ _ _ _ qq435 qq436 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                                       have qq441 := fun (qq439 : Cash.L.D (Cash.Proof.node qq12 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq385)) 1) =>
                                                                                                                         Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq10) qq382 qq384 qq387 _ _ 6 _
                                                                                                                         (Cash.L.refute _ _ qq341) (@Cash.L.topD ℝ _ _) qq381 qq439 rfl
                                                                                                                       have qq442 := @Cash.Proof.cLeaf ℝ qq6 qq11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have qq443 := Cash.Proof.both _ _ _ _ _ _ _ qq442 qq386 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                                                       have qq444 := Cash.L.negD _ _ _ qq443 (Cash.L.refute _ _ qq441)
                                                                                                                       let qq445 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq385
                                                                                                                       have qq446 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11) qq445) Cash.Proof.Kind.ge qq444
                                                                                                                       have qq448 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq397
                                                                                                                       have qq449 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq401
                                                                                                                       let qq450 := Cash.Proof.pre (Cash.L.Lg qq397) 1 Cash.Proof.eps
                                                                                                                       have qq451 := @Cash.Proof.aLeaf ℝ qq6 qq450 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                                       have qq452 := @Cash.Proof.cLeaf ℝ qq6 qq450 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                                       let qq453 := Cash.Proof.pre (Cash.L.Lg qq401) 1 Cash.Proof.eps
                                                                                                                       have qq454 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq453)
                                                                                                                       have qq455 := Cash.L.sqLinked _ _ _ _ _ _ qq448 qq449 qq403 qq451 (Cash.Proof.left0 _ _ _ _ _ qq452 qq454)
                                                                                                                       have qq456 := @Cash.Proof.cLeaf ℝ qq6 qq453 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have qq457 := Cash.Proof.both _ _ _ _ _ _ _ qq452 qq456 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                                                       have qq458 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq450) rfl
                                                                                                                       have qq459 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq453) rfl
                                                                                                                       have qq460 := Cash.Proof.mulL _ _ _ _ _ _ qq458 qq459 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                                       have qq461 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq460 (Cash.L.negD _ _ 4 qq457
                                                                                                                         (Cash.L.packD _ _ qq455))
                                                                                                                       have qq462 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq450) (Cash.Proof.leaf
                                                                                                                         ⟨0, 1, 1⟩ qq453)) Cash.Proof.Kind.eq qq461
                                                                                                                       have qq463 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 6⟩) (⟨4, 0, 6⟩) (@Cash.Proof.epsR ℝ qq6 qq450) rfl
                                                                                                                       have qq464 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 6⟩) (⟨0, 2, 6⟩) (@Cash.Proof.epsR ℝ qq6 qq453) rfl
                                                                                                                       have qq465 := Cash.Proof.mulL _ _ _ _ _ _ qq463 qq464 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                                       have qq467 := @Cash.Proof.aLeaf ℝ qq6 qq358 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                                       have qq468 := @Cash.Proof.cLeaf ℝ qq6 qq358 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                                       have qq469 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq450)
                                                                                                                       have qq470 := Cash.L.sqLinked _ _ _ _ _ _ qq405 qq448 qq399 qq467 (Cash.Proof.left0 _ _ _ _ _ qq468 qq469)
                                                                                                                       have qq471 := @Cash.Proof.cLeaf ℝ qq6 qq450 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have qq472 := Cash.Proof.both _ _ _ _ _ _ _ qq468 qq471 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                                                       have qq473 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq358) rfl
                                                                                                                       have qq474 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq450) rfl
                                                                                                                       have qq475 := Cash.Proof.mulL _ _ _ _ _ _ qq473 qq474 (@Cash.Proof.aj ℝ _ qq359 _)
                                                                                                                       have qq476 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq475 (Cash.L.negD _ _ 4 qq472
                                                                                                                         (Cash.L.packD _ _ qq470))
                                                                                                                       have qq477 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq359 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq450)) Cash.Proof.Kind.eq qq476
                                                                                                                       have qq478 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 6⟩) (⟨8, 0, 6⟩) (@Cash.Proof.epsR ℝ qq6 qq358) rfl
                                                                                                                       have qq479 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 6⟩) (⟨0, 4, 6⟩) (@Cash.Proof.epsR ℝ qq6 qq450) rfl
                                                                                                                       have qq480 := Cash.Proof.mulL _ _ _ _ _ _ qq478 qq479 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                                       have qq481 := @Cash.Proof.aLeaf ℝ qq6 qq453 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                                       have qq482 := @Cash.Proof.cLeaf ℝ qq6 qq453 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                                       have qq483 := Cash.L.sqLinked _ _ _ _ _ _ qq449 qq362 qq409 qq481 (Cash.Proof.left0 _ _ _ _ _ qq482 qq418)
                                                                                                                       have qq484 := @Cash.Proof.cLeaf ℝ qq6 qq361 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have qq485 := Cash.Proof.both _ _ _ _ _ _ _ qq482 qq484 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                                                       have qq486 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq453) rfl
                                                                                                                       have qq487 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq361) rfl
                                                                                                                       have qq488 := Cash.Proof.mulL _ _ _ _ _ _ qq486 qq487 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                                       have qq489 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq488 (Cash.L.negD _ _ 4 qq485
                                                                                                                         (Cash.L.packD _ _ qq483))
                                                                                                                       have qq490 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq453) (Cash.Proof.leaf
                                                                                                                         ⟨0, 1, 1⟩ qq361)) Cash.Proof.Kind.eq qq489
                                                                                                                       have qq491 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 6⟩) (⟨2, 0, 6⟩) (@Cash.Proof.epsR ℝ qq6 qq453) rfl
                                                                                                                       have qq492 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 6⟩) (⟨0, 1, 6⟩) (@Cash.Proof.epsR ℝ qq6 qq361) rfl
                                                                                                                       have qq493 := Cash.Proof.mulL _ _ _ _ _ _ qq491 qq492 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                                       have qq494 := @Cash.Proof.cLeaf ℝ qq6 qq385 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have qq495 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq494
                                                                                                                       have qq496 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq419
                                                                                                                       have qq497 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq385) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq358)
                                                                                                                       have qq498 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq495 qq496 qq497) (And.right
                                                                                                                         (And.right (Cash.L.Rules.inv qq356)))
                                                                                                                       have qq499 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ qq359 qq445 _ _ _ qq417 qq386
                                                                                                                         (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) (Cash.L.packD _ _ qq498)
                                                                                                                       have qq500 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq359 qq445) Cash.Proof.Kind.eq qq499
                                                                                                                       have qq501 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq358) rfl
                                                                                                                       have qq502 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq385) rfl
                                                                                                                       have qq503 := Cash.Proof.mulL _ _ _ _ _ _ qq501 qq502 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                                       have qq504 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq490 qq493) (Cash.Proof.heqMul _ _ _ qq500 qq503)
                                                                                                                         (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                                                                       have qq505 := @Cash.Proof.aLeaf ℝ qq6 qq358 (⟨8, 0, 6⟩) (⟨0, 1, 0⟩) (⟨1, 0, 6⟩) rfl
                                                                                                                       have qq506 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 6⟩ qq358) (Cash.Proof.leaf ⟨0, 4, 6⟩ qq450)
                                                                                                                       have qq507 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 6⟩ qq358) (Cash.Proof.leaf ⟨0, 4, 6⟩ qq450))
                                                                                                                         (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq385) (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 6⟩ qq453) (Cash.Proof.leaf
                                                                                                                         ⟨0, 1, 6⟩ qq361)))
                                                                                                                       have qq508 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq505 qq506) qq507
                                                                                                                       have qq509 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq477 qq480) qq504 qq508
                                                                                                                       have qq510 := @Cash.Proof.cLeaf ℝ qq6 qq450 (⟨4, 0, 6⟩) (⟨0, 4, 6⟩) rfl
                                                                                                                       have qq511 := @Cash.Proof.cLeaf ℝ qq6 qq358 (⟨0, 1, 6⟩) (⟨1, 0, 6⟩) rfl
                                                                                                                       have qq512 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11)
                                                                                                                       have qq513 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11)
                                                                                                                       have qq514 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq511 qq512) qq510 qq513
                                                                                                                       have qq515 := @Cash.Proof.cLeaf ℝ qq6 qq453 (⟨0, 2, 6⟩) (⟨2, 0, 6⟩) rfl
                                                                                                                       have qq516 := @Cash.Proof.cLeaf ℝ qq6 qq361 (⟨1, 0, 6⟩) (⟨0, 1, 6⟩) rfl
                                                                                                                       have qq517 := Cash.Proof.both _ _ _ _ _ _ _ qq515 qq516 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                                                       have qq518 := Cash.Proof.both _ _ _ _ _ _ _ qq494 qq517 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                                                       have qq521 := fun (qq1 : ¬qq4 ≤ Inv.Scale.dust qq3) => have qq414 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq413
                                                                                                                         (@Cash.Proof.negLE ℝ _ qq4 _ qq1) :); have qq424 := (fun (qq404 : Cash.L.D qq360 6) =>
                                                                                                                         Cash.L.OrderBox.conflict _ _ _ _ _ _ qq362 qq405 qq416 (Cash.Proof.left0 _ _ _ _ _ qq417 qq418) _ _ 1 7 qq404
                                                                                                                         (Cash.L.refute _ _ qq395) (Cash.L.packD _ _ qq414) (Cash.L.negD _ _ _ qq421 qq422) (@Eq.refl Bool true) :);
                                                                                                                         have qq426 := (fun (qq400 : Cash.L.D qq401 6) => Cash.L.Product.conflict _ _ _ qq409 _ 5 _ qq400 (Cash.L.packD _ _
                                                                                                                         (Cash.Proof.hsq _ _ qq403)) (Cash.L.refute _ _ qq424) (@Eq.refl Bool true) :); have qq428 := (fun
                                                                                                                         (qq396 : Cash.L.D qq397 6) => Cash.L.Product.conflict _ _ _ qq403 _ 5 _ qq396 (Cash.L.packD _ _
                                                                                                                         (Cash.Proof.hsq _ _ qq399)) (Cash.L.refute _ _ qq426) (@Eq.refl Bool true) :); have qq430 := (fun
                                                                                                                         (qq363 : Cash.L.D qq364 6) => Cash.L.Product.conflict _ _ _ qq399 _ _ _ qq363 (Cash.L.refute _ _ qq395)
                                                                                                                         (Cash.L.refute _ _ qq428) (@Eq.refl Bool true) :); have qq432 := (fun (qq355 : Cash.L.D (Cash.Proof.node qq359
                                                                                                                         (Cash.Proof.leaf ⟨0, 1, 0⟩ qq361)) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq362 qq405 qq416
                                                                                                                         (Cash.Proof.left0 _ _ _ _ _ qq417 qq418) _ _ 1 6 (@Cash.L.topD ℝ qq6 qq360) (Cash.L.refute _ _ qq430)
                                                                                                                         (Cash.L.packD _ _ qq414) (Cash.L.negD _ _ _ qq421 qq355) (@Eq.refl Bool true) :);
                                                                                                                         have qq433 := (Cash.L.negD _ _ _ qq421 (Cash.L.refute _ _ qq432) :); have qq434 := (@Cash.L.unpackD ℝ qq6
                                                                                                                         (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq358) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq361)) Cash.Proof.Kind.gt qq433 :);
                                                                                                                         have qq438 := (Cash.Proof.hmul _ _ _ _ _ qq434 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 6⟩) rfl) qq437 :);
                                                                                                                         have qq447 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq438 qq446 (@Cash.Proof.both ℝ _ _ _ _ qq445 _ _ _
                                                                                                                         (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ qq445) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                                                                         have qq466 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq447 (Cash.Proof.heqMul _ _ _ qq462 qq465)
                                                                                                                         (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left1 ℝ _ qq445 _ _ _ _
                                                                                                                         (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ qq445 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                                                                         have qq519 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq466 qq509
                                                                                                                         (Cash.Proof.both _ _ _ _ _ _ _ qq514 qq518 qq513) :);
                                                                                                                         have qq520 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq354 qq519 qq442 :); (Cash.Proof.hfalse qq520 :)
                                                                                                                       exact Classical.byContradiction qq521))
  | .mark (.mask u) => exact (h.origin (q.m.origin u)).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                 let qq2 := t.toDial
                                                                 let qq3 := qq2.I
                                                                 let qq4 := Inv.Scale.dust qq3 ^ 64
                                                                 let qq6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                 let qq7 := qq2.n
                                                                 let qq8 : ℝ := Nat.cast qq7
                                                                 let qq9 := Cash.Proof.pre qq8 1 Cash.Proof.eps
                                                                 let qq10 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq9
                                                                 let qq11 := Cash.Proof.pre (Cash.L.Lg qq10) 1 Cash.Proof.eps
                                                                 let qq12 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq11
                                                                 have qq13 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have qq14 := Cash.Proof.left0 _ _ _ _ _ qq13 (@Cash.Proof.azl ℝ qq6 qq10)
                                                                 have qq15 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 0⟩) rfl)
                                                                 let qq17 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq9
                                                                 have qq19 := @Cash.Proof.cLeaf ℝ qq6 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq8) qq19
                                                                 have qq21 := @Cash.Proof.normSub ℝ _ 0 qq8 Cash.Proof.z qq17 qq17 (@Cash.Proof.normZero ℝ qq6) qq20 (@Cash.Proof.azl ℝ qq6 qq17)
                                                                 let qq25 : ℝ := Nat.cast qq2.N
                                                                 let qq26 := Cash.Proof.pre qq25 10000 Cash.Proof.eps
                                                                 let qq27 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq26
                                                                 let qq45 := Cash.Proof.pre qq25 1 Cash.Proof.eps
                                                                 let qq46 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq45
                                                                 let qq48 : ℝ := Nat.cast qq3.G
                                                                 let qq49 := Cash.Proof.pre qq48 10000 Cash.Proof.eps
                                                                 let qq50 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq49
                                                                 let qq68 := Cash.Proof.pre qq48 1 Cash.Proof.eps
                                                                 let qq69 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq68
                                                                 let qq71 := qq3.L
                                                                 let qq72 := Cash.Proof.pre qq71 32 Cash.Proof.eps
                                                                 let qq73 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq72
                                                                 let qq79 := Cash.Proof.pre qq71 1 Cash.Proof.eps
                                                                 let qq80 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq79
                                                                 have qq81 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                 have qq82 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                 have qq83 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                 have qq84 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl)
                                                                   (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq81 (@Cash.Proof.hpos ℝ qq6
                                                                   (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨2, 0, 0⟩) rfl) qq82 qq83
                                                                 have qq85 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                 have qq86 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                 have qq87 := Cash.L.assemble _ _ _ _ _ _ qq84 qq84 (@Cash.Proof.hpos ℝ qq6 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨8, 0, 0⟩) rfl) qq85 qq86
                                                                 have qq88 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                                                 have qq89 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                 have qq90 := Cash.L.assemble _ _ _ _ _ _ qq87 qq88 (@Cash.Proof.hpos ℝ qq6 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨15625, 0, 0⟩) rfl) qq89 (@Cash.Proof.ajs ℝ _ _ _)
                                                                 have qq91 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                                                 have qq92 := Cash.Proof.left0 _ _ _ _ _ qq91 (@Cash.Proof.azl ℝ qq6 qq80)
                                                                 have qq93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                 have qq94 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq6 (⟨1000000, 0, 0⟩) rfl) qq93 qq15
                                                                 have qq95 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                                                 have qq96 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq6 1000000) qq95
                                                                 have qq97 := @Cash.Proof.ajs ℝ qq6 qq80 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
                                                                 have qq98 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq71) qq96 qq97
                                                                 have qq99 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq98 (And.left (Dial.pay qq2))
                                                                 have qq100 := @Cash.Proof.cLeaf ℝ qq6 qq79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq101 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq80 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                   ⟨0, 1, 0⟩ qq79) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq91 qq100 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                 have qq102 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                 have qq103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ qq6 qq79) (@Eq.refl Bool true)
                                                                 have qq104 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ qq79)
                                                                 have qq105 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq102 qq103 qq104) (Cash.L.negD _ _ 5 qq101
                                                                   (Cash.L.packD _ _ qq99))
                                                                 have qq106 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq107 := @Cash.Proof.cLeaf ℝ qq6 qq79 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                                                 have qq108 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ qq79) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                   ⟨1, 0, 999999⟩ qq79) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq106 qq107 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                 have qq109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                 have qq110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq79) rfl
                                                                 have qq111 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq80
                                                                 have qq112 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ qq79) (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps)
                                                                   (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq80 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq80) qq109 qq110 qq111
                                                                 have qq113 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq6 (⟨1000000, 0, 0⟩) rfl) qq112 (Cash.L.negD _ _ _ qq108 qq105)
                                                                 have qq114 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq115 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                                                 let qq116 := Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps
                                                                 have qq117 := @Cash.Proof.cLeaf ℝ qq6 qq116 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have qq118 := Cash.Proof.both _ _ _ _ _ _ _ qq117 qq115 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                 have qq119 := Cash.Proof.both _ _ _ _ _ _ _ qq114 qq118 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                 have qq120 := @Cash.L.topD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq116) (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
                                                                 have qq122 := fun (qq78 : Cash.L.D qq80 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq80) qq90 qq92
                                                                   (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                                                                   (@Cash.Proof.azl ℝ _ _)) _ _ _ 7 qq78 qq94 qq113 (Cash.L.negD _ _ _ qq119 qq120) rfl
                                                                 have qq124 := fun (qq77 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq71 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq71 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq122) (Cash.L.refute _ _ qq122) qq77 rfl
                                                                 have qq126 := fun (qq76 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq71 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq71 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq124) (Cash.L.refute _ _ qq124) qq76 rfl
                                                                 have qq128 := fun (qq75 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq71 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq71 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq126) (Cash.L.refute _ _ qq126) qq75 rfl
                                                                 have qq130 := fun (qq74 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq71 16 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq71 _ _ _ 8 8 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq128) (Cash.L.refute _ _ qq128) qq74 rfl
                                                                 have qq132 := fun (qq70 : Cash.L.D qq73 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq72 _ _ _ (@Cash.Proof.preB ℝ _ qq71 _ _ _ 16 16
                                                                   (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq130) (Cash.L.refute _ _ qq130) qq70 rfl
                                                                 have qq133 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq71)
                                                                 have qq134 := Cash.Proof.preB qq71 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq134 rfl
                                                                 have qq136 := Cash.Proof.preB qq71 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq136 rfl
                                                                 have qq138 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq133 qq135) qq137
                                                                 have qq139 := Cash.Proof.preB qq71 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq139 rfl
                                                                 have qq141 := Cash.Proof.preB qq71 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq141 rfl
                                                                 have qq143 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq138 qq140) qq142
                                                                 have qq144 := Cash.Proof.preB qq71 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq144 rfl
                                                                 have qq146 := @Cash.Proof.cLeaf ℝ qq6 qq72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq147 := @Cash.Proof.normNeg ℝ _ (qq71 ^ 32 :) qq73 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq72) (Cash.Proof.powDouble _ _ _ _ qq143 qq145) qq146
                                                                 have qq148 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq48) qq147 (@Cash.Proof.ajs ℝ _ qq69 _)
                                                                 have qq149 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq148 (And.left (And.right (Dial.pay qq2)))
                                                                 have qq150 := @Cash.Proof.cLeaf ℝ qq6 qq72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have qq151 := @Cash.Proof.cLeaf ℝ qq6 qq68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq152 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq72) qq69 qq73 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq68) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq150 qq151
                                                                   (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                 have qq153 := @Cash.Proof.cLeaf ℝ qq6 qq68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have qq154 := @Cash.Proof.both ℝ _ qq73 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq68) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq72) qq69 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq146 qq153
                                                                   (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                 have qq155 := Cash.L.negD _ _ 6 qq154 (Cash.L.negD _ _ 5 qq152 (Cash.L.packD _ _ qq149))
                                                                 have qq156 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq72) qq69 qq73 Cash.Proof.z qq69 qq150 (@Cash.Proof.azl ℝ qq6 qq69)
                                                                 let qq157 := Cash.Proof.pre (Cash.L.Lg qq73) 1 Cash.Proof.eps
                                                                 have qq158 := @Cash.Proof.cLeaf ℝ qq6 qq157 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 let qq159 := Cash.Proof.pre (Cash.L.Lg qq69) 1 Cash.Proof.eps
                                                                 have qq160 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq159)
                                                                 have qq161 := @Cash.Proof.cLeaf ℝ qq6 qq157 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq162 := @Cash.Proof.cLeaf ℝ qq6 qq159 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have qq163 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ qq157) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq159) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq157) (Cash.Proof.leaf
                                                                   ⟨1, 0, 0⟩ qq159) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq161 qq162 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                 have qq164 := @Cash.L.topD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq157) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq159))
                                                                 have qq166 := fun (qq67 : Cash.L.D qq69 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq69)
                                                                   (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq73) qq156 (Cash.Proof.left0 _ _ _ _ _ qq158 qq160) _ _ 5 7 qq67 (Cash.L.refute _ _ qq132) qq155
                                                                   (Cash.L.negD _ _ _ qq163 qq164) (@Eq.refl Bool true)
                                                                 have qq168 := fun (qq66 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq48 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq166) (Cash.L.refute _ _ qq166) qq66 rfl
                                                                 have qq170 := fun (qq65 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq48 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq168) (Cash.L.refute _ _ qq168) qq65 rfl
                                                                 have qq172 := fun (qq64 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq48 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq170) (Cash.L.refute _ _ qq170) qq64 rfl
                                                                 have qq174 := fun (qq63 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 9 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq48 _ _ _ 8 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq172) (Cash.L.refute _ _ qq166) qq63 rfl
                                                                 have qq176 := fun (qq62 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 18 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq48 _ _ _ 9 9 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq174) (Cash.L.refute _ _ qq174) qq62 rfl
                                                                 have qq178 := fun (qq61 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 19 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq48 _ _ _ 18 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq176) (Cash.L.refute _ _ qq166) qq61 rfl
                                                                 have qq180 := fun (qq60 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 38 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq48 _ _ _ 19 19 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq178) (Cash.L.refute _ _ qq178) qq60 rfl
                                                                 have qq182 := fun (qq59 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 39 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq48 _ _ _ 38 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq180) (Cash.L.refute _ _ qq166) qq59 rfl
                                                                 have qq184 := fun (qq58 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 78 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq48 _ _ _ 39 39 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq182) (Cash.L.refute _ _ qq182) qq58 rfl
                                                                 have qq186 := fun (qq57 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 156 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq48 _ _ _ 78 78 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq184) (Cash.L.refute _ _ qq184) qq57 rfl
                                                                 have qq188 := fun (qq56 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 312 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq48 _ _ _ 156 156 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq186) (Cash.L.refute _ _ qq186) qq56 rfl
                                                                 have qq190 := fun (qq55 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 624 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq48 _ _ _ 312 312 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq188) (Cash.L.refute _ _ qq188) qq55 rfl
                                                                 have qq192 := fun (qq54 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 625 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq48 _ _ _ 624 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq190) (Cash.L.refute _ _ qq166) qq54 rfl
                                                                 have qq194 := fun (qq53 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 1250 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq48 _ _ _ 625 625 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq192) (Cash.L.refute _ _ qq192) qq53 rfl
                                                                 have qq196 := fun (qq52 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 2500 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq48 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq194) (Cash.L.refute _ _ qq194) qq52 rfl
                                                                 have qq198 := fun (qq51 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 5000 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq48 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq196) (Cash.L.refute _ _ qq196) qq51 rfl
                                                                 have qq200 := fun (qq47 : Cash.L.D qq50 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq49 _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 5000 5000
                                                                   (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq198) (Cash.L.refute _ _ qq198) qq47 rfl
                                                                 have qq201 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq48)
                                                                 have qq202 := Cash.Proof.preB qq48 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq202 rfl
                                                                 have qq204 := Cash.Proof.preB qq48 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq205 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq204 rfl
                                                                 have qq206 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq201 qq203) qq205
                                                                 have qq207 := Cash.Proof.preB qq48 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq207 rfl
                                                                 have qq209 := Cash.Proof.preB qq48 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq209 rfl
                                                                 have qq211 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq206 qq208) (@Cash.Proof.normAtom ℝ qq6 qq48) qq210
                                                                 have qq212 := Cash.Proof.preB qq48 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq213 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq212 rfl
                                                                 have qq214 := Cash.Proof.preB qq48 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq215 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq214 rfl
                                                                 have qq216 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq211 qq213) (@Cash.Proof.normAtom ℝ qq6 qq48) qq215
                                                                 have qq217 := Cash.Proof.preB qq48 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq218 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq217 rfl
                                                                 have qq219 := Cash.Proof.preB qq48 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq220 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq219 rfl
                                                                 have qq221 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq216 qq218) (@Cash.Proof.normAtom ℝ qq6 qq48) qq220
                                                                 have qq222 := Cash.Proof.preB qq48 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq223 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq222 rfl
                                                                 have qq224 := Cash.Proof.preB qq48 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq225 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq224 rfl
                                                                 have qq226 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq221 qq223) qq225
                                                                 have qq227 := Cash.Proof.preB qq48 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq227 rfl
                                                                 have qq229 := Cash.Proof.preB qq48 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq230 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq229 rfl
                                                                 have qq231 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq226 qq228) qq230
                                                                 have qq232 := Cash.Proof.preB qq48 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq233 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq232 rfl
                                                                 have qq234 := Cash.Proof.powSucc _ _ _ _ _ qq231 (@Cash.Proof.normAtom ℝ qq6 qq48) qq233
                                                                 have qq235 := Cash.Proof.preB qq48 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq236 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq235 rfl
                                                                 have qq237 := Cash.Proof.preB qq48 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq238 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq237 rfl
                                                                 have qq239 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq234 qq236) qq238
                                                                 have qq240 := Cash.Proof.preB qq48 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq241 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq240 rfl
                                                                 have qq242 := Cash.Proof.preB qq48 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq243 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq242 rfl
                                                                 have qq244 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq239 qq241) qq243
                                                                 have qq245 := @Cash.Proof.cLeaf ℝ qq6 qq49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq246 := @Cash.Proof.normNeg ℝ _ (qq48 ^ 10000 :) qq50 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq49) qq244 qq245
                                                                 have qq247 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq25) qq246 (@Cash.Proof.ajs ℝ _ qq46 _)
                                                                 have qq248 := And.left (And.right (And.right (And.right (Dial.pay qq2))))
                                                                 have qq249 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq247 qq248
                                                                 have qq250 := @Cash.Proof.cLeaf ℝ qq6 qq49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have qq251 := @Cash.Proof.cLeaf ℝ qq6 qq45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq252 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq49) qq46 qq50 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq45) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq250 qq251
                                                                   (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                 have qq253 := @Cash.Proof.cLeaf ℝ qq6 qq45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have qq254 := @Cash.Proof.both ℝ _ qq50 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq45) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq49) qq46 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq245 qq253
                                                                   (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                 have qq255 := Cash.L.negD _ _ 6 qq254 (Cash.L.negD _ _ 5 qq252 (Cash.L.packD _ _ qq249))
                                                                 have qq256 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq49) qq46 qq50 Cash.Proof.z qq46 qq250 (@Cash.Proof.azl ℝ qq6 qq46)
                                                                 let qq257 := Cash.Proof.pre (Cash.L.Lg qq50) 1 Cash.Proof.eps
                                                                 have qq258 := @Cash.Proof.cLeaf ℝ qq6 qq257 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 let qq259 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq46) 1 Cash.Proof.eps)
                                                                 have qq260 := Cash.Proof.left1 _ _ _ _ _ qq258 (@Cash.Proof.azr ℝ qq6 qq259)
                                                                 have qq261 := @Cash.L.topD ℝ qq6 (Cash.Proof.node qq259 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq257))
                                                                 have qq263 := fun (qq44 : Cash.L.D qq46 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq46)
                                                                   (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq50) qq256 qq260 _ _ 5 _ qq44 (Cash.L.refute _ _ qq200) qq255 qq261 (@Eq.refl Bool true)
                                                                 have qq265 := fun (qq43 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq25 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq263) (Cash.L.refute _ _ qq263) qq43 rfl
                                                                 have qq267 := fun (qq42 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq25 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq265) (Cash.L.refute _ _ qq265) qq42 rfl
                                                                 have qq269 := fun (qq41 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq25 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq267) (Cash.L.refute _ _ qq267) qq41 rfl
                                                                 have qq271 := fun (qq40 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 9 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq25 _ _ _ 8 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq269) (Cash.L.refute _ _ qq263) qq40 rfl
                                                                 have qq273 := fun (qq39 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 18 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq25 _ _ _ 9 9 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq271) (Cash.L.refute _ _ qq271) qq39 rfl
                                                                 have qq275 := fun (qq38 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 19 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq25 _ _ _ 18 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq273) (Cash.L.refute _ _ qq263) qq38 rfl
                                                                 have qq277 := fun (qq37 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 38 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq25 _ _ _ 19 19 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq275) (Cash.L.refute _ _ qq275) qq37 rfl
                                                                 have qq279 := fun (qq36 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 39 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq25 _ _ _ 38 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq277) (Cash.L.refute _ _ qq263) qq36 rfl
                                                                 have qq281 := fun (qq35 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 78 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq25 _ _ _ 39 39 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq279) (Cash.L.refute _ _ qq279) qq35 rfl
                                                                 have qq283 := fun (qq34 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 156 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq25 _ _ _ 78 78 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq281) (Cash.L.refute _ _ qq281) qq34 rfl
                                                                 have qq285 := fun (qq33 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 312 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq25 _ _ _ 156 156 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq283) (Cash.L.refute _ _ qq283) qq33 rfl
                                                                 have qq287 := fun (qq32 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 624 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq25 _ _ _ 312 312 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq285) (Cash.L.refute _ _ qq285) qq32 rfl
                                                                 have qq289 := fun (qq31 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 625 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq25 _ _ _ 624 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq287) (Cash.L.refute _ _ qq263) qq31 rfl
                                                                 have qq291 := fun (qq30 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 1250 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq25 _ _ _ 625 625 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq289) (Cash.L.refute _ _ qq289) qq30 rfl
                                                                 have qq293 := fun (qq29 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 2500 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq25 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq291) (Cash.L.refute _ _ qq291) qq29 rfl
                                                                 have qq295 := fun (qq28 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 5000 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.preB ℝ _ qq25 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq293) (Cash.L.refute _ _ qq293) qq28 rfl
                                                                 have qq297 := fun (qq24 : Cash.L.D qq27 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq26 _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 5000 5000
                                                                   (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq295) (Cash.L.refute _ _ qq295) qq24 rfl
                                                                 have qq298 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq25)
                                                                 have qq299 := Cash.Proof.preB qq25 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq300 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq299 rfl
                                                                 have qq301 := Cash.Proof.preB qq25 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq302 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq301 rfl
                                                                 have qq303 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq298 qq300) qq302
                                                                 have qq304 := Cash.Proof.preB qq25 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq305 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq304 rfl
                                                                 have qq306 := Cash.Proof.preB qq25 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq307 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq306 rfl
                                                                 have qq308 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq303 qq305) (@Cash.Proof.normAtom ℝ qq6 qq25) qq307
                                                                 have qq309 := Cash.Proof.preB qq25 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq310 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq309 rfl
                                                                 have qq311 := Cash.Proof.preB qq25 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq312 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq311 rfl
                                                                 have qq313 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq308 qq310) (@Cash.Proof.normAtom ℝ qq6 qq25) qq312
                                                                 have qq314 := Cash.Proof.preB qq25 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq315 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq314 rfl
                                                                 have qq316 := Cash.Proof.preB qq25 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq317 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq316 rfl
                                                                 have qq318 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq313 qq315) (@Cash.Proof.normAtom ℝ qq6 qq25) qq317
                                                                 have qq319 := Cash.Proof.preB qq25 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq320 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq319 rfl
                                                                 have qq321 := Cash.Proof.preB qq25 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq322 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq321 rfl
                                                                 have qq323 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq318 qq320) qq322
                                                                 have qq324 := Cash.Proof.preB qq25 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq325 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq324 rfl
                                                                 have qq326 := Cash.Proof.preB qq25 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq327 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq326 rfl
                                                                 have qq328 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq323 qq325) qq327
                                                                 have qq329 := Cash.Proof.preB qq25 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq330 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq329 rfl
                                                                 have qq331 := Cash.Proof.powSucc _ _ _ _ _ qq328 (@Cash.Proof.normAtom ℝ qq6 qq25) qq330
                                                                 have qq332 := Cash.Proof.preB qq25 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq333 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq332 rfl
                                                                 have qq334 := Cash.Proof.preB qq25 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq335 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq334 rfl
                                                                 have qq336 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq331 qq333) qq335
                                                                 have qq337 := Cash.Proof.preB qq25 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq338 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq337 rfl
                                                                 have qq339 := Cash.Proof.preB qq25 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq340 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq339 rfl
                                                                 have qq341 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq336 qq338) qq340
                                                                 have qq342 := @Cash.Proof.cLeaf ℝ qq6 qq26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq343 := @Cash.Proof.normNeg ℝ _ (qq25 ^ 10000 :) qq27 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq26) qq341 qq342
                                                                 have qq344 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq8) qq343 (@Cash.Proof.ajs ℝ _ qq10 _)
                                                                 have qq345 := And.right (And.right (And.right (And.right (Dial.pay qq2))))
                                                                 have qq346 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq344 (And.left qq345)
                                                                 have qq347 := @Cash.Proof.cLeaf ℝ qq6 qq26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have qq348 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq26) qq10 qq27 qq17 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq347 qq19 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                 have qq349 := @Cash.Proof.cLeaf ℝ qq6 qq9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have qq350 := Cash.Proof.both _ _ _ _ _ _ _ qq342 qq349 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                 have qq351 := Cash.L.negD _ _ 6 qq350 (Cash.L.negD _ _ 5 qq348 (Cash.L.packD _ _ qq346))
                                                                 have qq352 := Cash.Proof.left0 _ _ _ _ _ qq347 (@Cash.Proof.azl ℝ qq6 qq10)
                                                                 let qq353 := Cash.Proof.pre (Cash.L.Lg qq27) 1 Cash.Proof.eps
                                                                 have qq354 := @Cash.Proof.cLeaf ℝ qq6 qq353 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have qq355 := Cash.Proof.left1 _ _ _ _ _ qq354 (@Cash.Proof.azr ℝ qq6 qq12)
                                                                 have qq356 := @Cash.L.topD ℝ qq6 (Cash.Proof.node qq12 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq353))
                                                                 have qq358 := fun (qq23 : Cash.L.D qq10 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq10)
                                                                   (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq27) qq352 qq355 _ _ 5 _ qq23 (Cash.L.refute _ _ qq297) qq351 qq356 (@Eq.refl Bool true)
                                                                 have qq359 := @Cash.L.weaken ℝ _ qq10 1 3 rfl (Cash.L.refute _ _ qq358)
                                                                 have qq361 := fun (qq18 : qq8 = 0) => have qq22 := (@Cash.Proof.certify ℝ _ Cash.Proof.Kind.eq qq8 0 qq17 qq21 qq18 :); have qq360 := (Cash.L.intersect _ 4 3
                                                                   (Cash.L.packD _ _ qq22) (Cash.L.negD _ _ _ qq19 qq359) :); (Cash.L.botD _ qq360 :)
                                                                 have qq366 := fun (qq16 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq17) 1) => have qq365 := (fun (qq362 : 1 ≤ qq8) =>
                                                                   have qq363 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq8 _ qq10 _ _ (@Cash.Proof.normAtom ℝ qq6 qq8) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                   (@Cash.Proof.normOne ℝ _) qq106) (@Cash.Proof.ajs ℝ _ qq10 _)) qq362 :); have qq364 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq363) (@Cash.L.negD ℝ _ _ _ 1
                                                                   (@Cash.Proof.both ℝ _ _ qq17 _ qq10 _ _ _ qq106 qq349 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) qq16) :); (Cash.L.botD _ qq364 :) :);
                                                                   (Or.elim (Cash.L.Rules.natGap qq7) qq361 qq365 :)
                                                                 have qq367 := Cash.Proof.both _ _ _ _ _ _ _ qq106 qq349 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                 have qq368 := Cash.L.negD _ _ _ qq367 (Cash.L.refute _ _ qq366)
                                                                 have qq370 := fun (qq5 : Cash.L.D qq12 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq10)
                                                                   (@Cash.L.linkOne ℝ qq6 Cash.L.Rules.realLaw) qq14 (@Cash.Proof.azr ℝ qq6 qq12) _ 1 5 _ (@Cash.L.topD ℝ qq6 qq10) qq15 qq368 qq5 rfl
                                                                 have qq371 := @Cash.L.unpackD ℝ qq6 qq12 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq370)
                                                                 let qq373 := Inv.Scale.H qq3
                                                                 let qq374 := qq373⁻¹
                                                                 let qq375 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq374 64 Cash.Proof.eps)
                                                                 let qq376 := Cash.Proof.pre (Cash.L.Lg qq375) 1 Cash.Proof.eps
                                                                 let qq377 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq376
                                                                 let qq378 := Cash.Proof.pre (Real.log qq374) 1 Cash.Proof.eps
                                                                 let qq379 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq378
                                                                 let qq380 := Cash.Proof.node qq377 qq379
                                                                 have qq381 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq375
                                                                 let qq383 := Cash.Proof.pre qq374 1 Cash.Proof.eps
                                                                 let qq384 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq383
                                                                 let qq391 := Cash.Proof.pre qq373 1 Cash.Proof.eps
                                                                 have qq392 := @Cash.Proof.cLeaf ℝ qq6 qq391 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq393 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq373) qq392
                                                                 have qq394 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq391)
                                                                 have qq395 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq6) qq393 qq394
                                                                 have qq398 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq6) (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                 have qq399 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq8) qq398 (@Cash.Proof.azr ℝ qq6 qq10)
                                                                 have qq400 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq399 (@Cash.Rules.natNonneg ℝ qq6 qq7)
                                                                 have qq401 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq373 qq8 _ qq17 _ (@Cash.Proof.normAtom ℝ qq6 qq373) qq20 (@Cash.Proof.ajs ℝ _ _ qq17))
                                                                   (And.left (And.right qq345))
                                                                 have qq402 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ qq17 _ qq10 _ _ _ _ qq349 qq392 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) (Cash.L.packD _ _ qq401)
                                                                 have qq403 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq373) (@Cash.Proof.normAtom ℝ _ _)
                                                                 have qq404 := @Cash.Proof.cLeaf ℝ qq6 qq391 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have qq405 := @Cash.Proof.left1 ℝ _ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq391) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq391) Cash.Proof.z qq10 qq404 (@Cash.Proof.azr ℝ qq6 qq10)
                                                                 let qq406 := Cash.Proof.pre (Real.log qq373) 1 Cash.Proof.eps
                                                                 have qq407 := @Cash.Proof.cLeaf ℝ qq6 qq406 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have qq408 := Cash.Proof.left1 _ _ _ _ _ qq407 (@Cash.Proof.azr ℝ qq6 qq12)
                                                                 let qq409 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq406
                                                                 let qq410 := Cash.Proof.node qq12 qq409
                                                                 have qq412 := fun (qq397 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ qq391) 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                   (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq10) qq403 qq405 qq408 5 _ 6 _ (Cash.L.packD _ _ qq400) qq397 qq402 (@Cash.L.topD ℝ qq6 qq410) (@Eq.refl Bool true)
                                                                 have qq413 := Cash.L.negD _ _ _ qq392 (Cash.L.refute _ _ qq412)
                                                                 have qq415 := fun (qq390 : qq373 < 0) => have qq396 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq395 qq390 :); have qq414 := (Cash.L.intersect _ 1 6
                                                                   (Cash.L.packD _ _ qq396) qq413 :); (Cash.L.botD _ qq414 :)
                                                                 have qq417 := fun (qq385 : Cash.L.D qq384 2) => have qq389 := (fun (qq386 : 0 ≤ qq373⁻¹) => have qq387 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _
                                                                   (@Cash.Proof.normSub ℝ _ _ _ qq384 _ qq384 (@Cash.Proof.invOther ℝ _ qq373 qq373 _ qq384 (@Cash.Proof.normAtom ℝ _ qq373) (@Cash.Proof.normAtom ℝ _ qq373)
                                                                   (@Cash.Proof.normAtom ℝ _ qq374)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq6) (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ qq384)) qq386 :);
                                                                   have qq388 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ qq387) qq385 :); (Cash.L.botD _ qq388 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ qq6 qq373)) qq389 qq415 :)
                                                                 let qq419 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq374 2 Cash.Proof.eps)
                                                                 have qq420 := Cash.Proof.preB qq374 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq421 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq420 rfl
                                                                 let qq423 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq374 4 Cash.Proof.eps)
                                                                 have qq424 := Cash.Proof.preB qq374 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq425 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq424 rfl
                                                                 let qq427 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq374 8 Cash.Proof.eps)
                                                                 have qq428 := Cash.Proof.preB qq374 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq429 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq428 rfl
                                                                 let qq431 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq374 16 Cash.Proof.eps)
                                                                 have qq432 := Cash.Proof.preB qq374 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq433 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq432 rfl
                                                                 have qq434 := @Cash.L.packD ℝ _ qq431 Cash.Proof.Kind.ge (Cash.Proof.hsq _ _ qq433)
                                                                 let qq436 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq374 32 Cash.Proof.eps)
                                                                 have qq437 := Cash.Proof.preB qq374 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq438 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq437 rfl
                                                                 have qq439 := @Cash.L.packD ℝ _ qq436 Cash.Proof.Kind.ge (Cash.Proof.hsq _ _ qq438)
                                                                 have qq441 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq374)
                                                                 have qq442 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq441 qq421) qq425
                                                                 have qq443 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq442 qq429) qq433
                                                                 have qq444 := Cash.Proof.preB qq374 _ _ _ 32 32 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                 have qq445 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq444 rfl
                                                                 have qq446 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq443 qq438) qq445
                                                                 have qq447 := @Cash.Proof.cLeaf ℝ qq6 qq383 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq448 := @Cash.Proof.normNeg ℝ _ qq374 qq384 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq383) (@Cash.Proof.normAtom ℝ qq6 qq374) qq447
                                                                 have qq449 := @Cash.Proof.aj ℝ qq6 qq375 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq383)
                                                                 have qq451 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq374) (@Cash.Proof.normAtom ℝ _ _)
                                                                 have qq452 := @Cash.Proof.cLeaf ℝ qq6 qq383 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have qq453 := @Cash.Proof.left1 ℝ _ qq375 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq383) qq384 Cash.Proof.z qq375 qq452 (@Cash.Proof.azr ℝ qq6 qq375)
                                                                 have qq454 := @Cash.Proof.cLeaf ℝ qq6 qq378 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 let qq455 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq378
                                                                 have qq456 := @Cash.Proof.left1 ℝ _ qq377 qq379 qq455 Cash.Proof.z qq377 qq454 (@Cash.Proof.azr ℝ qq6 qq377)
                                                                 have qq474 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 62⟩) (⟨1, 0, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq376) (@Eq.refl Bool true)
                                                                 have qq475 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 62⟩) (⟨0, 1, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq378) rfl
                                                                 have qq476 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 62⟩ qq376) (Cash.Proof.leaf ⟨0, 1, 62⟩ qq378)
                                                                 have qq478 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq431
                                                                 have qq479 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq436
                                                                 let qq480 := Cash.Proof.pre (Cash.L.Lg qq431) 1 Cash.Proof.eps
                                                                 have qq481 := @Cash.Proof.aLeaf ℝ qq6 qq480 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                 have qq482 := @Cash.Proof.cLeaf ℝ qq6 qq480 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                 let qq483 := Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps
                                                                 have qq484 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq483)
                                                                 have qq485 := Cash.L.sqLinked _ _ _ _ _ _ qq478 qq479 qq438 qq481 (Cash.Proof.left1 _ _ _ _ _ qq482 qq484)
                                                                 have qq486 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 62⟩) (⟨0, 2, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq483) (@Eq.refl Bool true)
                                                                 have qq487 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 62⟩) (⟨4, 0, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq480) (@Eq.refl Bool true)
                                                                 have qq488 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 2, 62⟩ qq483) (Cash.Proof.leaf ⟨4, 0, 62⟩ qq480)
                                                                 have qq489 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq485)) (Cash.Proof.mulL _ _ _ _ _ _ qq486 qq487 qq488)
                                                                 have qq493 := fun (qq491 : Cash.L.D qq410 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq10) qq403 qq405 qq408 _ _ 6 _
                                                                   (Cash.L.refute _ _ qq358) (@Cash.L.topD ℝ _ _) qq402 qq491 rfl
                                                                 have qq494 := @Cash.Proof.cLeaf ℝ qq6 qq11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq495 := Cash.Proof.both _ _ _ _ _ _ _ qq494 qq407 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                 have qq496 := Cash.L.negD _ _ _ qq495 (Cash.L.refute _ _ qq493)
                                                                 let qq497 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq11
                                                                 let qq498 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq406
                                                                 have qq499 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq497 qq498) Cash.Proof.Kind.ge qq496
                                                                 have qq500 := @Cash.Proof.aLeaf ℝ qq6 qq483 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                 have qq501 := @Cash.Proof.cLeaf ℝ qq6 qq483 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                 have qq502 := @Cash.Proof.left1 ℝ _ qq377 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq483) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq483) Cash.Proof.z qq377 qq501 (@Cash.Proof.azr ℝ qq6 qq377)
                                                                 have qq503 := Cash.L.sqLinked _ _ _ _ _ _ qq479 qq381 qq445 qq500 qq502
                                                                 have qq504 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 62⟩) (⟨0, 1, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq376) rfl
                                                                 have qq505 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 62⟩) (⟨2, 0, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq483) rfl
                                                                 let qq506 := Cash.Proof.leaf ⟨0, 1, 62⟩ qq376
                                                                 let qq507 := Cash.Proof.leaf ⟨2, 0, 62⟩ qq483
                                                                 have qq508 := Cash.Proof.mulL _ _ _ _ _ _ qq504 qq505 (@Cash.Proof.aj ℝ qq6 qq506 qq507)
                                                                 have qq509 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq503)) qq508
                                                                 have qq510 := Cash.Proof.hadd _ _ _ _ _ qq499 qq509 (@Cash.Proof.left0 ℝ _ qq497 qq498 _ _ _ (@Cash.Proof.ajs ℝ _ qq497 _) (@Cash.Proof.aj ℝ _ _ qq498))
                                                                 have qq511 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq419
                                                                 have qq512 := @Cash.Proof.aLeaf ℝ qq6 qq378 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                 have qq513 := @Cash.Proof.cLeaf ℝ qq6 qq378 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                 let qq514 := Cash.Proof.pre (Cash.L.Lg qq419) 1 Cash.Proof.eps
                                                                 let qq515 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq514
                                                                 have qq516 := Cash.Proof.left0 _ _ _ _ _ qq513 (@Cash.Proof.azl ℝ qq6 qq515)
                                                                 have qq517 := Cash.L.sqLinked _ _ _ _ _ _ qq451 qq511 qq421 qq512 qq516
                                                                 have qq518 := @Cash.Proof.cLeaf ℝ qq6 qq514 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq519 := Cash.Proof.both _ _ _ _ _ _ _ qq513 qq518 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                 have qq520 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq378) rfl
                                                                 have qq521 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq514) rfl
                                                                 have qq522 := Cash.Proof.mulL _ _ _ _ _ _ qq520 qq521 (@Cash.Proof.aj ℝ _ qq455 _)
                                                                 have qq523 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq522 (Cash.L.negD _ _ 4 qq519 (Cash.L.packD _ _ qq517))
                                                                 have qq524 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq455 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq514)) Cash.Proof.Kind.eq qq523
                                                                 have qq525 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 62⟩) (⟨64, 0, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq378) rfl
                                                                 have qq526 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨64, 0, 62⟩) (⟨0, 32, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq514) rfl
                                                                 have qq527 := Cash.Proof.mulL _ _ _ _ _ _ qq525 qq526 (@Cash.Proof.aj ℝ _ _ _)
                                                                 have qq528 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq427
                                                                 let qq529 := Cash.Proof.pre (Cash.L.Lg qq427) 1 Cash.Proof.eps
                                                                 have qq530 := @Cash.Proof.aLeaf ℝ qq6 qq529 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                 have qq531 := @Cash.Proof.cLeaf ℝ qq6 qq529 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                 have qq532 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq480)
                                                                 have qq533 := Cash.L.sqLinked _ _ _ _ _ _ qq528 qq478 qq433 qq530 (Cash.Proof.left1 _ _ _ _ _ qq531 qq532)
                                                                 have qq534 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 62⟩) (⟨0, 4, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq480) rfl
                                                                 have qq535 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 62⟩) (⟨8, 0, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq529) (@Eq.refl Bool true)
                                                                 let qq536 := Cash.Proof.leaf ⟨0, 4, 62⟩ qq480
                                                                 let qq537 := Cash.Proof.leaf ⟨8, 0, 62⟩ qq529
                                                                 have qq538 := Cash.Proof.mulL _ _ _ _ _ _ qq534 qq535 (@Cash.Proof.aj ℝ qq6 qq536 qq537)
                                                                 have qq539 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq533)) qq538
                                                                 have qq540 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq524 qq527) qq539 (@Cash.Proof.right0 ℝ _ qq536 qq537 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ qq536 _ _
                                                                   (@Cash.Proof.aj ℝ _ _ qq536) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ qq537))
                                                                 let qq541 := Cash.Proof.leaf ⟨64, 0, 62⟩ qq378
                                                                 let qq542 := Cash.Proof.node qq497 qq541
                                                                 let qq543 := Cash.Proof.leaf ⟨0, 32, 62⟩ qq514
                                                                 let qq544 := Cash.Proof.node qq543 qq536
                                                                 have qq545 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq497 qq541) (@Cash.Proof.aj ℝ qq6 qq542 qq544)
                                                                 let qq546 := Cash.Proof.node qq506 qq507
                                                                 let qq547 := Cash.Proof.node qq542 qq544
                                                                 have qq548 := Cash.Proof.left1 _ _ _ _ _ qq545 (@Cash.Proof.aj ℝ qq6 qq546 qq547)
                                                                 let qq549 := Cash.Proof.node qq498 qq537
                                                                 have qq550 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq546 qq547) qq549
                                                                 have qq551 := Cash.Proof.both _ _ _ _ _ _ _ qq548 (@Cash.Proof.aj ℝ qq6 qq498 qq537) qq550
                                                                 have qq552 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq510 qq540 qq551
                                                                 have qq553 := @Cash.Proof.cLeaf ℝ qq6 qq376 (⟨1, 0, 62⟩) (⟨0, 1, 62⟩) rfl
                                                                 have qq554 := @Cash.Proof.cLeaf ℝ qq6 qq483 (⟨0, 2, 62⟩) (⟨2, 0, 62⟩) rfl
                                                                 have qq555 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 62⟩ qq376) (Cash.Proof.leaf ⟨0, 2, 62⟩ qq483) qq506 qq507 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq553 qq554
                                                                   (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                 have qq556 := @Cash.Proof.aLeaf ℝ qq6 qq378 (⟨0, 1, 62⟩) (⟨64, 0, 62⟩) (⟨1, 0, 0⟩) rfl
                                                                 let qq557 := Cash.Proof.node qq497 qq455
                                                                 have qq558 := @Cash.Proof.right1 ℝ _ qq497 qq541 (Cash.Proof.leaf ⟨0, 1, 62⟩ qq378) qq455 qq557 qq556 (@Cash.Proof.aj ℝ qq6 qq497 qq455)
                                                                 have qq559 := @Cash.Proof.cLeaf ℝ qq6 qq480 (⟨4, 0, 62⟩) (⟨0, 4, 62⟩) rfl
                                                                 have qq560 := @Cash.Proof.right1 ℝ _ qq543 qq536 (Cash.Proof.leaf ⟨4, 0, 62⟩ qq480) Cash.Proof.z qq543 qq559 (@Cash.Proof.azr ℝ qq6 qq543)
                                                                 have qq561 := Cash.Proof.both _ _ _ _ _ _ _ qq558 qq560 (@Cash.Proof.aj ℝ qq6 qq557 qq543)
                                                                 let qq562 := Cash.Proof.node qq557 qq543
                                                                 have qq563 := Cash.Proof.both _ _ _ _ _ _ _ qq555 qq561 (@Cash.Proof.azl ℝ qq6 qq562)
                                                                 have qq564 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node qq546 qq547) qq549 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 62⟩ qq376) (Cash.Proof.leaf
                                                                   ⟨0, 2, 62⟩ qq483)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 62⟩ qq378) (Cash.Proof.leaf ⟨4, 0, 62⟩ qq480))) qq562 (Cash.Proof.node qq562 qq549) qq563
                                                                   (@Cash.Proof.aj ℝ qq6 qq562 qq549)
                                                                 have qq566 := Cash.Proof.both _ _ _ _ _ _ _ qq454 qq407 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                 have qq567 := @Cash.Proof.cLeaf ℝ qq6 qq406 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq568 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq567
                                                                 have qq569 := @Cash.Proof.cLeaf ℝ qq6 qq378 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq570 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq569
                                                                 have qq571 := Cash.Proof.normSub _ _ _ _ _ qq568 qq570 (@Cash.Proof.ajs ℝ qq6 qq409 qq379)
                                                                 have qq572 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq571 (And.right (And.right (Cash.L.Rules.inv qq373)))
                                                                 have qq573 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq455 qq498) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 qq566 (Cash.L.packD _ _ qq572))
                                                                 have qq574 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq378) rfl
                                                                 have qq575 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq406) rfl
                                                                 have qq576 := Cash.Proof.mulL _ _ _ _ _ _ qq574 qq575 (@Cash.Proof.aj ℝ qq6 qq379 qq409)
                                                                 have qq577 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq423
                                                                 have qq578 := @Cash.Proof.aLeaf ℝ qq6 qq514 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                 have qq579 := @Cash.Proof.cLeaf ℝ qq6 qq514 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                 let qq580 := Cash.Proof.pre (Cash.L.Lg qq423) 1 Cash.Proof.eps
                                                                 let qq581 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq580
                                                                 have qq582 := Cash.Proof.left0 _ _ _ _ _ qq579 (@Cash.Proof.azl ℝ qq6 qq581)
                                                                 have qq583 := Cash.L.sqLinked _ _ _ _ _ _ qq511 qq577 qq425 qq578 qq582
                                                                 have qq584 := @Cash.Proof.cLeaf ℝ qq6 qq580 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq585 := Cash.Proof.both _ _ _ _ _ _ _ qq579 qq584 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                 have qq586 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq514) rfl
                                                                 have qq587 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq580) rfl
                                                                 have qq588 := Cash.Proof.mulL _ _ _ _ _ _ qq586 qq587 (@Cash.Proof.aj ℝ _ qq515 _)
                                                                 have qq589 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq588 (Cash.L.negD _ _ 4 qq585 (Cash.L.packD _ _ qq583))
                                                                 have qq590 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq515 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq580)) Cash.Proof.Kind.eq qq589
                                                                 have qq591 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 62⟩) (⟨32, 0, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq514) rfl
                                                                 have qq592 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 62⟩) (⟨0, 16, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq580) rfl
                                                                 have qq593 := Cash.Proof.mulL _ _ _ _ _ _ qq591 qq592 (@Cash.Proof.aj ℝ _ _ _)
                                                                 have qq594 := @Cash.Proof.aLeaf ℝ qq6 qq580 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                 have qq595 := @Cash.Proof.cLeaf ℝ qq6 qq580 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                 have qq596 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq529)
                                                                 have qq597 := Cash.L.sqLinked _ _ _ _ _ _ qq577 qq528 qq429 qq594 (Cash.Proof.left0 _ _ _ _ _ qq595 qq596)
                                                                 have qq598 := @Cash.Proof.cLeaf ℝ qq6 qq529 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq599 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq580) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq529) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq580) (Cash.Proof.leaf
                                                                   ⟨0, 1, 0⟩ qq529) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq595 qq598 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                 have qq600 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq580) rfl
                                                                 have qq601 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq529) rfl
                                                                 let qq602 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq529
                                                                 have qq603 := Cash.Proof.mulL _ _ _ _ _ _ qq600 qq601 (@Cash.Proof.aj ℝ qq6 qq581 qq602)
                                                                 have qq604 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq603 (Cash.L.negD _ _ 4 qq599 (Cash.L.packD _ _ qq597))
                                                                 have qq605 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq581 qq602) Cash.Proof.Kind.eq qq604
                                                                 have qq606 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 62⟩) (⟨16, 0, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq580) rfl
                                                                 have qq607 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16, 0, 62⟩) (⟨0, 8, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq529) rfl
                                                                 have qq608 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨16, 0, 62⟩ qq580) (Cash.Proof.leaf ⟨0, 8, 62⟩ qq529)
                                                                 have qq609 := Cash.Proof.heqMul _ _ _ qq605 (Cash.Proof.mulL _ _ _ _ _ _ qq606 qq607 qq608)
                                                                 have qq610 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq590 qq593) qq609 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                                   (@Cash.Proof.cLeaf ℝ _ qq580 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                 have qq611 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq573 qq576) qq610 (@Cash.Proof.both ℝ _ qq379 qq409 _ _ _ _ _ (@Cash.Proof.aj ℝ _ qq379 _)
                                                                   (@Cash.Proof.aj ℝ _ qq409 _) (@Cash.Proof.aj ℝ _ _ _))
                                                                 have qq612 := @Cash.Proof.left1 ℝ _ qq497 qq455 qq379 Cash.Proof.z qq497 qq569 (@Cash.Proof.azr ℝ qq6 qq497)
                                                                 have qq613 := @Cash.Proof.cLeaf ℝ qq6 qq514 (⟨0, 32, 62⟩) (⟨32, 0, 62⟩) rfl
                                                                 have qq614 := @Cash.Proof.both ℝ _ qq557 qq543 qq379 (Cash.Proof.leaf ⟨32, 0, 62⟩ qq514) qq497 Cash.Proof.z qq497 qq612 qq613 (@Cash.Proof.azr ℝ qq6 qq497)
                                                                 have qq615 := @Cash.Proof.cLeaf ℝ qq6 qq529 (⟨8, 0, 62⟩) (⟨0, 8, 62⟩) rfl
                                                                 have qq616 := @Cash.Proof.both ℝ _ qq498 qq537 qq409 (Cash.Proof.leaf ⟨0, 8, 62⟩ qq529) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq567 qq615 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                 have qq617 := Cash.Proof.both _ _ _ _ _ _ _ qq614 qq616 (@Cash.Proof.azr ℝ qq6 qq497)
                                                                 have qq620 := fun (qq1 : ¬qq4 ≤ Inv.Scale.dust qq3) => have qq450 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub qq4 _ _ _ _ qq446 qq448 qq449)
                                                                   (@Cash.Proof.negLE ℝ _ qq4 _ qq1) :); have qq458 := (fun (qq440 : Cash.L.D qq375 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq381 qq451 qq453 qq456 _ _ 1 _ qq440
                                                                   (Cash.L.refute _ _ qq417) (Cash.L.packD _ _ qq450) (@Cash.L.topD ℝ qq6 qq380) (@Eq.refl Bool true) :); have qq460 := (fun (qq435 : Cash.L.D qq436 6) =>
                                                                   Cash.L.Product.conflict _ _ _ qq445 _ 5 _ qq435 qq439 (Cash.L.refute _ _ qq458) (@Eq.refl Bool true) :); have qq462 := (fun (qq430 : Cash.L.D qq431 6) =>
                                                                   Cash.L.Product.conflict _ _ _ qq438 _ 5 _ qq430 qq434 (Cash.L.refute _ _ qq460) (@Eq.refl Bool true) :); have qq464 := (fun (qq426 : Cash.L.D qq427 6) =>
                                                                   Cash.L.Product.conflict _ _ _ qq433 _ 5 _ qq426 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ qq429)) (Cash.L.refute _ _ qq462) (@Eq.refl Bool true) :); have qq466 := (fun
                                                                   (qq422 : Cash.L.D qq423 6) => Cash.L.Product.conflict _ _ _ qq429 _ 5 _ qq422 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ qq425)) (Cash.L.refute _ _ qq464)
                                                                   (@Eq.refl Bool true) :); have qq468 := (fun (qq418 : Cash.L.D qq419 6) => Cash.L.Product.conflict _ _ _ qq425 _ 5 _ qq418 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ qq421))
                                                                   (Cash.L.refute _ _ qq466) (@Eq.refl Bool true) :); have qq470 := (fun (qq382 : Cash.L.D qq384 6) => Cash.L.Product.conflict _ _ _ qq421 _ _ _ qq382 (Cash.L.refute _ _ qq417)
                                                                   (Cash.L.refute _ _ qq468) (@Eq.refl Bool true) :); have qq472 := (fun (qq372 : Cash.L.D qq380 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq381 qq451 qq453 qq456 _ _ 1 _
                                                                   (@Cash.L.topD ℝ qq6 qq375) (Cash.L.refute _ _ qq470) (Cash.L.packD _ _ qq450) qq372 (@Eq.refl Bool true) :); have qq473 := (@Cash.L.unpackD ℝ qq6 qq380 Cash.Proof.Kind.gt
                                                                   (Cash.L.refute _ _ qq472) :); have qq477 := (Cash.Proof.hmul _ _ _ _ _ qq473 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 62⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq474 qq475 qq476) :);
                                                                   have qq490 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq477 qq489 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)
                                                                   (@Cash.Proof.aj ℝ _ _ _)) :); have qq565 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq490 qq552 qq564 :);
                                                                   have qq618 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq565 qq611 qq617 :);
                                                                   have qq619 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq371 qq618 qq494 :); (Cash.Proof.hfalse qq619 :)
                                                                 exact Classical.byContradiction qq620))
  | .mark (.gate _) => exact False.elim hp
