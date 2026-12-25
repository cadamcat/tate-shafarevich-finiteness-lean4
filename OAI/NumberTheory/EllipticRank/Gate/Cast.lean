-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Gate.Script

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv

/-- Non-gate slots carry ordinary packets. -/
def Script.plain (t : Script) (r : Shard) : (t.cat r).Slot → Prop
  | .key (.mark (.gate _)) => False
  | _ => True

/-- Packet supplies (at gate keys these refer to an ordinary base input,
not the decorated gate symbol) and prices for the coupon lots. -/
structure Cast (t : Script) (r : Shard) where
  packet (s : (t.cat r).Slot) : t.Packet ((t.cat r).Sym s)
  score : t.J → ℝ

namespace Cast

variable {t : Script} {r : Shard} (x : Cast t r)

abbrev rate (s : (t.cat r).Slot) := t.Pe r (x.packet s)
abbrev cost (s : (t.cat r).Slot) := t.Ph r (x.packet s)

/-- Awarded coupons. -/
abbrev award (j : t.J) := t.request r j (x.score j)

/-- Coupons in our offered palette: awards and pads. -/
inductive Accept (x : Cast t r) : Coupon (t.cat r) t.roll → Prop
  | award (j) : Accept x (x.award j)
  | pad (a : Shape (t.g r)) (h : a.vol ≤ t.I.M) : Accept x (.pad _ _ a)

/-- Numeric prerequisites, allowing admission to Inventory. -/
structure Meets : Prop where
  rate_nn (s) : 0 ≤ x.rate s
  cost_nn (s) : 0 ≤ x.cost s
  rate_le (s) : x.rate s ≤ (t.I.M : ℝ)^4
  cost_le (s) : x.cost s ≤ (t.I.M : ℝ)^4
  nil (a) : x.rate (.key (.nil a)) = 0 ∧ x.cost (.key (.nil a)) = 0
  score_le (j) : |x.score j| ≤ (t.I.M : ℝ)^5

theorem _root_.OAI.NumberTheory.EllipticRank.Gate.Dial.G_large (d : Dial) : 10^6 ≤ (d.I.G : ℝ) := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q5 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast d.I.G) 1 RankCircuits.Cash.Proof.eps
   let q6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5
   let q7 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q6) 1 RankCircuits.Cash.Proof.eps
   let q8 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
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
   have q34 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q20 q30 q31 q32 q33 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
   have q36 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q35 (@RankCircuits.Cash.Proof.azl ℝ q4 q6)
   let q39 := d.I.L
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
   let q56 := RankCircuits.Cash.Proof.pre q39 1 RankCircuits.Cash.Proof.eps
   let q57 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q56
   have q58 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q57
   let q60 : ℝ := Nat.cast d.I.l
   let q61 := RankCircuits.Cash.Proof.pre q60 32 RankCircuits.Cash.Proof.eps
   let q62 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q61
   have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q60 _ _ _ 16 16 q13) rfl
   let q65 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q60 16 RankCircuits.Cash.Proof.eps)
   have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q60 _ _ _ 8 8 q13) rfl
   let q68 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q60 8 RankCircuits.Cash.Proof.eps)
   have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q60 _ _ _ 4 4 q13) rfl
   let q71 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q60 4 RankCircuits.Cash.Proof.eps)
   have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q60 _ _ _ 2 2 q13) rfl
   let q74 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q60 2 RankCircuits.Cash.Proof.eps)
   have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q60 _ _ _ 1 1 q13) rfl
   let q77 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q60 1 RankCircuits.Cash.Proof.eps)
   have q78 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q77
   let q80 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast d.I.J) 1 RankCircuits.Cash.Proof.eps
   let q81 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q80
   have q82 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q81
   have q83 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q35 (@RankCircuits.Cash.Proof.azl ℝ q4 q81)
   have q84 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
   have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) q13 rfl
   have q86 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
   have q87 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q84 q85 (RankCircuits.Cash.L.packD _ _ q86)
   have q88 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999⟩) rfl
   have q89 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast d.I.J)
   have q90 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 10)
   have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q13 rfl
   have q92 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q90 q91
   have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q13 rfl
   have q94 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q92 (@RankCircuits.Cash.Proof.normNat ℝ q4 10) q93
   have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q13 rfl
   have q96 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q94 q95
   have q97 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 10 6) q96
   have q98 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
   have q99 := @RankCircuits.Cash.Proof.ajs ℝ q4 q81 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps)
   have q100 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q89 (RankCircuits.Cash.Proof.normNeg _ _ _ q97 q98) q99
   have q101 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (10 ^ 6 :) d.I.J (Scale.large d.I)
   have q102 := RankCircuits.Cash.Proof.certify _ _ _ _ q100 q101
   have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q104 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
   have q105 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q35 q103 q104
   have q106 := RankCircuits.Cash.L.negD _ _ 5 q105 (RankCircuits.Cash.L.packD _ _ q102)
   have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q13 rfl
   have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q80) rfl
   have q109 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q107 q108 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q110 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q88 q109 q106
   have q111 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q112 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q80 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
   have q113 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q111 q112 q104
   have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) q13 rfl
   have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q80) rfl
   have q116 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) q81
   have q117 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q114 q115 q116
   have q118 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q84 q117 (RankCircuits.Cash.L.negD _ _ _ q113 q110)
   have q119 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨6, 0, 0⟩) rfl
   have q120 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) q120 rfl
   have q122 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) q122 rfl
   let q124 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q81) 1 RankCircuits.Cash.Proof.eps
   have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q124) (@Eq.refl Bool true)
   let q126 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q124
   have q127 := @RankCircuits.Cash.Proof.aj ℝ q4 q126 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q128 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q125 q123 q127
   have q129 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q126 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q130 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q121 q128 q129
   have q131 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q132 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q124 (⟨0, 1, 5⟩) (⟨1, 0, 5⟩) rfl
   have q133 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q134 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q132 q133 q104
   have q135 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q131 q134 q104
   let q136 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q124) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q137 := RankCircuits.Cash.L.negD _ _ _ q135 (@RankCircuits.Cash.L.topD ℝ q4 q136)
   have q138 := RankCircuits.Cash.L.posScaleD _ _ _ 7 q119 q130 q137
   have q140 := fun (q79 : RankCircuits.Cash.L.D q81 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q82 q34 q83 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) _ _ _ _ q79 q87 q118 q138 rfl
   have q141 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge d.I.J d.I.l (Scale.J_le d.I)
   have q142 := RankCircuits.Cash.Proof.certify _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q60 _ q77 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q60) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q81 _ q89 q103)
     (@RankCircuits.Cash.Proof.aj ℝ _ q77 _)) q141
   have q143 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q144 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q143 (@RankCircuits.Cash.Proof.azr ℝ q4 q77)
   have q145 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q124 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q146 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q77) 1 RankCircuits.Cash.Proof.eps
   let q147 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q146
   have q148 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q145 (@RankCircuits.Cash.Proof.azl ℝ q4 q147)
   have q149 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q124 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q150 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q146 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q151 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q149 q150 q104
   let q152 := RankCircuits.Cash.Proof.node q126 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q146)
   have q153 := RankCircuits.Cash.L.negD _ _ _ q151 (@RankCircuits.Cash.L.topD ℝ q4 q152)
   have q155 := fun (q76 : RankCircuits.Cash.L.D q77 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q78 q82 q144 q148 _ _ 5 7 q76 (RankCircuits.Cash.L.refute _ _ q140) (RankCircuits.Cash.L.packD _ _ q142) q153 (@Eq.refl Bool true)
   have q157 := fun (q73 : RankCircuits.Cash.L.D q74 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q75 _ _ _ (RankCircuits.Cash.L.refute _ _ q155) (RankCircuits.Cash.L.refute _ _ q155) q73 rfl
   have q159 := fun (q70 : RankCircuits.Cash.L.D q71 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q72 _ _ _ (RankCircuits.Cash.L.refute _ _ q157) (RankCircuits.Cash.L.refute _ _ q157) q70 rfl
   have q161 := fun (q67 : RankCircuits.Cash.L.D q68 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q69 _ _ _ (RankCircuits.Cash.L.refute _ _ q159) (RankCircuits.Cash.L.refute _ _ q159) q67 rfl
   have q163 := fun (q64 : RankCircuits.Cash.L.D q65 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q66 _ _ _ (RankCircuits.Cash.L.refute _ _ q161) (RankCircuits.Cash.L.refute _ _ q161) q64 rfl
   have q165 := fun (q59 : RankCircuits.Cash.L.D q62 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q63 _ _ _ (RankCircuits.Cash.L.refute _ _ q163) (RankCircuits.Cash.L.refute _ _ q163) q59 rfl
   have q166 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q60)
   have q167 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q166 q75
   have q168 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q167 q72
   have q169 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q168 q69
   have q170 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q169 q66
   have q171 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q170 q63
   have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q173 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q39) (RankCircuits.Cash.Proof.normNeg _ _ _ q171 q172) (@RankCircuits.Cash.Proof.ajs ℝ _ q57 _)
   have q174 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q173 (Scale.l_le d.I)
   have q175 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q177 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q175 q176 q104
   have q178 := RankCircuits.Cash.L.negD _ _ 5 q177 (RankCircuits.Cash.L.packD _ _ q174)
   have q179 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q180 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q172 q179 q104
   have q181 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q62
   have q182 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q61) q57 q62 RankCircuits.Cash.Proof.z q57 q175 (@RankCircuits.Cash.Proof.azl ℝ q4 q57)
   let q183 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q62) 1 RankCircuits.Cash.Proof.eps
   have q184 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q183 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q185 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q57) 1 RankCircuits.Cash.Proof.eps
   let q186 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q185
   have q187 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q184 (@RankCircuits.Cash.Proof.azr ℝ q4 q186)
   let q188 := RankCircuits.Cash.Proof.node q186 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q183)
   have q190 := fun (q55 : RankCircuits.Cash.L.D q57 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q58 q181 q182 q187 _ _ 5 _ q55 (RankCircuits.Cash.L.refute _ _ q165) (RankCircuits.Cash.L.negD _ _ 6 q180 q178)
     (@RankCircuits.Cash.L.topD ℝ q4 q188) (@Eq.refl Bool true)
   have q192 := fun (q52 : RankCircuits.Cash.L.D q53 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q54 _ _ _ (RankCircuits.Cash.L.refute _ _ q190) (RankCircuits.Cash.L.refute _ _ q190) q52 rfl
   have q194 := fun (q49 : RankCircuits.Cash.L.D q50 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q51 _ _ _ (RankCircuits.Cash.L.refute _ _ q192) (RankCircuits.Cash.L.refute _ _ q192) q49 rfl
   have q196 := fun (q46 : RankCircuits.Cash.L.D q47 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q48 _ _ _ (RankCircuits.Cash.L.refute _ _ q194) (RankCircuits.Cash.L.refute _ _ q194) q46 rfl
   have q198 := fun (q43 : RankCircuits.Cash.L.D q44 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q45 _ _ _ (RankCircuits.Cash.L.refute _ _ q196) (RankCircuits.Cash.L.refute _ _ q196) q43 rfl
   have q200 := fun (q38 : RankCircuits.Cash.L.D q41 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q42 _ _ _ (RankCircuits.Cash.L.refute _ _ q198) (RankCircuits.Cash.L.refute _ _ q198) q38 rfl
   have q201 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast d.I.G)
   have q202 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q39)
   have q203 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q202 q54
   have q204 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q203 q51
   have q205 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q204 q48
   have q206 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q205 q45
   have q207 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q206 q42
   have q208 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q209 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q201 (RankCircuits.Cash.Proof.normNeg _ _ _ q207 q208) (@RankCircuits.Cash.Proof.ajs ℝ _ q6 _)
   have q210 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q209 (Scale.L_le d.I)
   have q211 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q212 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q213 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q211 q212 q104
   have q214 := RankCircuits.Cash.L.negD _ _ 5 q213 (RankCircuits.Cash.L.packD _ _ q210)
   have q215 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q41
   have q216 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q217 := @RankCircuits.Cash.Proof.left1 ℝ _ q41 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5) q6 RankCircuits.Cash.Proof.z q41 q216 (@RankCircuits.Cash.Proof.azr ℝ q4 q41)
   have q218 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q219 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q41) 1 RankCircuits.Cash.Proof.eps
   let q220 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q219
   have q221 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q218 (@RankCircuits.Cash.Proof.azr ℝ q4 q220)
   let q222 := RankCircuits.Cash.Proof.node q220 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
   have q224 := fun (q37 : RankCircuits.Cash.L.D q6 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q215 q9 q217 q221 _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q200) q37 q214 (@RankCircuits.Cash.L.topD ℝ q4 q222) (@Eq.refl Bool true)
   have q225 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q226 := RankCircuits.Cash.L.posScaleD _ _ _ _ q84 q85 q225
   have q227 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 10)
   have q228 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q227 q91
   have q229 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q228 (@RankCircuits.Cash.Proof.normNat ℝ q4 10) q93
   have q230 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q229 q95
   have q231 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q230 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q6 _ q201 q212) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q5) rfl
   have q234 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q107 q233 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q236 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
   have q237 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q111 q236 q104
   have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q5) rfl
   have q239 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) q6
   have q240 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q114 q238 q239
   have q242 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) rfl
   have q243 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q242 q123 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q244 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
   have q245 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q244 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q246 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q121 q243 q245
   have q247 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 5⟩) (⟨1, 0, 5⟩) rfl
   have q248 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q247 q133 q104
   have q249 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q131 q248 q104
   have q254 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
   have q255 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q256 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
   have q257 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q255 q256
   have q258 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q10 q257)
   have q259 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q13 rfl
   have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q122 rfl
   have q261 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q259 q260 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q262 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q254 q261 q258
   have q263 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q262
   have q264 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨340152327881867948309379, 0, 2083324999999⟩) rfl
   have q265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨340152327881867948309379, 0, 2083324999999⟩) (⟨340152327881867948309379, 0, 2083324999999⟩) q13 rfl
   have q266 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨340152327881867948309379, 0, 2083324999999⟩) (⟨0, 19629442795944564, 83332⟩) q122 rfl
   have q267 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q265 q266 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q268 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q263 q264 q267
   have q271 := fun (q269 : RankCircuits.Cash.L.D q188 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q58 q181 q182 q187 _ _ 5 _ (@RankCircuits.Cash.L.topD ℝ q4 q57) (RankCircuits.Cash.L.refute _ _ q165)
     (RankCircuits.Cash.L.negD _ _ 6 q180 q178) q269 rfl
   have q272 := @RankCircuits.Cash.L.unpackD ℝ q4 q188 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q271)
   have q273 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨16, 0, 2⟩) rfl
   have q274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 2⟩) (⟨16, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q185) (@Eq.refl Bool true)
   have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 2⟩) (⟨0, 16, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q183) (@Eq.refl Bool true)
   have q276 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 2⟩ q185) (RankCircuits.Cash.Proof.leaf ⟨0, 16, 2⟩ q183)
   have q277 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q274 q275 q276
   have q278 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q272 q273 q277
   have q279 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q44
   let q280 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q44) 1 RankCircuits.Cash.Proof.eps
   have q281 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q280 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q282 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q280 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q283 := @RankCircuits.Cash.Proof.left1 ℝ _ q220 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q280) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q280) RankCircuits.Cash.Proof.z q220 q282 (@RankCircuits.Cash.Proof.azr ℝ q4 q220)
   have q284 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q279 q215 q42 q281 q283
   have q285 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q284)
   have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q219) rfl
   have q287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 5⟩) (⟨0, 1, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q280) (@Eq.refl Bool true)
   let q288 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q219
   have q289 := @RankCircuits.Cash.Proof.aj ℝ q4 q288 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 2⟩ q280)
   have q290 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q286 q287 q289
   have q291 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q278 (RankCircuits.Cash.Proof.heqMul _ _ _ q285 q290) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q288 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q288)
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q292 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q268 q291 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q293 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q74
   have q294 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q146 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q295 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q146 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q296 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q74) 1 RankCircuits.Cash.Proof.eps
   let q297 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q296
   have q298 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q295 (@RankCircuits.Cash.Proof.azr ℝ q4 q297)
   have q299 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q78 q293 q75 q294 q298
   have q300 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q299)
   have q301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 2⟩) (⟨256, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q296) (@Eq.refl Bool true)
   have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨256, 0, 2⟩) (⟨0, 512, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q146) rfl
   let q303 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 2⟩ q296
   let q304 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 2⟩ q146
   have q305 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q301 q302 (@RankCircuits.Cash.Proof.aj ℝ q4 q303 q304)
   have q306 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 83332⟩) rfl
   have q307 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) q307 rfl
   have q309 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q309 rfl
   have q311 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 193493, 0⟩)
     (⟨193493, 0, 0⟩) rfl
   have q312 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨83333, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q313 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q311 q312
   have q314 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q10 q24 q12 q26 q308 q310 q313 (@Eq.refl Bool true)
   have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 83332⟩) (⟨1, 0, 0⟩) q120 rfl
   have q316 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 193493, 0⟩) (⟨1, 0, 83332⟩) (⟨0, 193493, 83332⟩) q122 rfl
   have q317 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q315 q316 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q318 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q306 q317 (RankCircuits.Cash.L.packD _ _ q314)
   have q319 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 193493, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q318
   have q320 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1023, 0, 0⟩) rfl
   have q321 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1023, 0, 0⟩) (⟨1023, 0, 0⟩) q120 rfl
   have q322 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 193493, 83332⟩) (⟨1023, 0, 0⟩) (⟨0, 197943339, 83332⟩) q122 rfl
   have q323 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q321 q322 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q324 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q319 q320 q323
   have q325 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q300 q305) q324 (@RankCircuits.Cash.Proof.both ℝ _ q303 q304 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q303 _)
     (@RankCircuits.Cash.Proof.aj ℝ _ q304 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q326 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
   have q327 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q53
   have q328 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q185 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q329 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q185 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q330 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q53) 1 RankCircuits.Cash.Proof.eps
   let q331 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q330
   have q332 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q329 (@RankCircuits.Cash.Proof.azl ℝ q4 q331)
   have q333 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q58 q327 q54 q328 q332
   have q334 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q330 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q335 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q329 q334 q104
   have q336 := RankCircuits.Cash.L.negD _ _ 4 q335 (RankCircuits.Cash.L.packD _ _ q333)
   have q337 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q185) rfl
   have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q330) rfl
   let q339 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q330
   have q340 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q337 q338 (@RankCircuits.Cash.Proof.aj ℝ q4 q186 q339)
   have q341 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q326 q340 q336
   have q342 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q186 q339) RankCircuits.Cash.Proof.Kind.eq q341
   have q343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 2⟩) (⟨0, 16, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q185) rfl
   have q344 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 2⟩) (⟨8, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q330) rfl
   let q345 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 2⟩ q185
   let q346 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 2⟩ q330
   have q347 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q343 q344 (@RankCircuits.Cash.Proof.aj ℝ q4 q345 q346)
   have q348 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q47
   let q349 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q47) 1 RankCircuits.Cash.Proof.eps
   have q350 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q349 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q351 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q349 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q352 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q280)
   have q353 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q351 q352
   have q354 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q348 q279 q45 q350 q353
   have q355 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q354)
   have q356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q280) rfl
   have q357 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 2⟩) (⟨0, 2, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q349) (@Eq.refl Bool true)
   let q358 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 2⟩ q280
   let q359 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 2⟩ q349
   have q360 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q356 q357 (@RankCircuits.Cash.Proof.aj ℝ q4 q358 q359)
   have q361 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q65
   let q362 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q65) 1 RankCircuits.Cash.Proof.eps
   have q363 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q362 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q364 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q362 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q365 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q183)
   have q366 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q364 q365
   have q367 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q361 q181 q63 q363 q366
   have q368 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q367)
   have q369 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 2⟩) (⟨16, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q183) rfl
   have q370 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 2⟩) (⟨0, 32, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q362) (@Eq.refl Bool true)
   let q371 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 2⟩ q183
   let q372 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 2⟩ q362
   have q373 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q369 q370 (@RankCircuits.Cash.Proof.aj ℝ q4 q371 q372)
   have q374 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q355 q360) (RankCircuits.Cash.Proof.heqMul _ _ _ q368 q373) (@RankCircuits.Cash.Proof.both ℝ _ q358 q359 q371 q372 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q358 q371) (@RankCircuits.Cash.Proof.aj ℝ _ q359 q372) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q375 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q71
   have q376 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q68
   let q377 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q71) 1 RankCircuits.Cash.Proof.eps
   have q378 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q377 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q379 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q377 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q380 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q68) 1 RankCircuits.Cash.Proof.eps
   let q381 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q380
   have q382 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q379 (@RankCircuits.Cash.Proof.azr ℝ q4 q381)
   have q383 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q375 q376 q69 q378 q382
   have q384 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q383)
   have q385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 2⟩) (⟨64, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q380) (@Eq.refl Bool true)
   have q386 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 2⟩) (⟨0, 128, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q377) (@Eq.refl Bool true)
   let q387 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 2⟩ q380
   let q388 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 2⟩ q377
   have q389 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q385 q386 (@RankCircuits.Cash.Proof.aj ℝ q4 q387 q388)
   have q390 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q374 (RankCircuits.Cash.Proof.heqMul _ _ _ q384 q389) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q387 q388 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q387)
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ q388) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q391 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q342 q347) q390 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q345 q346 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q346 _) (@RankCircuits.Cash.Proof.aj ℝ _ q345 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q392 := RankCircuits.Cash.Proof.node q303 (RankCircuits.Cash.Proof.leaf ⟨1023, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q393 := RankCircuits.Cash.Proof.node q346 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q358 q371) q387)
   let q394 := RankCircuits.Cash.Proof.node q392 q393
   have q395 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q392 q393) (@RankCircuits.Cash.Proof.aj ℝ q4 q345 q394)
   have q396 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 197943339, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q372
   let q397 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 197943339, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q372
   have q398 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q396 (@RankCircuits.Cash.Proof.aj ℝ q4 q359 q397)
   let q399 := RankCircuits.Cash.Proof.node q388 q304
   let q400 := RankCircuits.Cash.Proof.node q359 q397
   have q401 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q304 q388) q398 (@RankCircuits.Cash.Proof.aj ℝ q4 q399 q400)
   have q402 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q345 q394) (RankCircuits.Cash.Proof.node q399 q400)
   have q403 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q395 q401 q402
   have q404 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q325 q391 q403
   have q405 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q280 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
   have q406 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q183 (⟨0, 16, 2⟩) (⟨16, 0, 2⟩) rfl
   have q407 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 2⟩ q280) (RankCircuits.Cash.Proof.leaf
     ⟨0, 16, 2⟩ q183) q358 q371 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q405 q406 q104
   have q408 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q407 (@RankCircuits.Cash.Proof.azl ℝ q4 q387)
   have q409 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q408 (@RankCircuits.Cash.Proof.aj ℝ q4 q346 q387)
   let q410 := RankCircuits.Cash.Proof.node q346 q387
   have q411 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q409 (@RankCircuits.Cash.Proof.aj ℝ q4 q392 q410)
   have q412 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q185 (⟨16, 0, 2⟩) (⟨0, 16, 2⟩) rfl
   have q413 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨16, 0, 2⟩ q185) q288 q345 RankCircuits.Cash.Proof.z q288 q412 (@RankCircuits.Cash.Proof.azl ℝ q4 q288)
   have q414 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨340152327881867948309379, 0, 2083324999999⟩ RankCircuits.Cash.Proof.eps) q288
   have q415 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q413 q414
   have q416 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨340152327881867948309379, 0, 2083324999999⟩ RankCircuits.Cash.Proof.eps) q288) (RankCircuits.Cash.Proof.node q392 q410)
   have q417 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q415 q411 q416
   have q418 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 19629442795944564, 83332⟩)
     (⟨0, 197943339, 83332⟩) (⟨0, 19629442993887903, 83332⟩) rfl
   have q419 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 19629442993887903, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q372
   have q420 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q418 q419
   let q421 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 19629442993887903, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q372
   have q422 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q420 (@RankCircuits.Cash.Proof.aj ℝ q4 q359 q421)
   have q423 := @RankCircuits.Cash.Proof.aj ℝ q4 q399 (RankCircuits.Cash.Proof.node q359 q421)
   have q424 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q422 q423
   have q425 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q417 q424 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q426 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q292 q404 q425
   have q427 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q296 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q428 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q296 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q429 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q377)
   have q430 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q428 q429
   have q431 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q293 q375 q72 q427 q430
   have q432 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q377 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q433 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q296) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q377) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q296) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q377) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q428 q432 q104
   have q434 := RankCircuits.Cash.L.negD _ _ 4 q433 (RankCircuits.Cash.L.packD _ _ q431)
   have q435 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q296) rfl
   have q436 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q377) rfl
   let q437 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q377
   have q438 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q435 q436 (@RankCircuits.Cash.Proof.aj ℝ q4 q297 q437)
   have q439 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q326 q438 q434
   have q440 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q297 q437) RankCircuits.Cash.Proof.Kind.eq q439
   have q441 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 2⟩) (⟨0, 256, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q296) rfl
   have q442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 256, 2⟩) (⟨128, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q377) rfl
   let q443 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 2⟩ q296
   let q444 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 2⟩ q377
   have q445 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q441 q442 (@RankCircuits.Cash.Proof.aj ℝ q4 q443 q444)
   have q447 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
   have q448 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
   have q449 := @RankCircuits.Cash.Proof.left1 ℝ _ q126 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q126 q448 (@RankCircuits.Cash.Proof.azr ℝ q4 q126)
   have q450 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q447 q449 (@RankCircuits.Cash.Proof.azl ℝ q4 q126)
   have q453 := fun (q446 : RankCircuits.Cash.L.D q136 1) => have q451 := (RankCircuits.Cash.L.posScaleD _ _ _ 2 q119 q130 (@RankCircuits.Cash.L.negD ℝ _ q136 _ 1 q135 q446) :);
     (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q82 q34 q83 q450 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q4 q81) q87 q118 q451 (@Eq.refl Bool true) :)
   have q454 := RankCircuits.Cash.L.negD _ _ _ q135 (RankCircuits.Cash.L.refute _ _ q453)
   have q455 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q124) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) RankCircuits.Cash.Proof.Kind.ge q454
   have q456 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1024, 0, 0⟩) rfl
   have q457 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) q120 rfl
   have q458 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨1024, 0, 0⟩) (⟨512, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q124) rfl
   have q459 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) q122 rfl
   have q460 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q458 q459 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q461 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨512, 0, 2⟩ q124) (RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q462 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q457 q460 q461
   have q463 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q455 q456 q462
   have q466 := fun (q464 : RankCircuits.Cash.L.D q152 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q78 q82 q144 q148 _ _ 5 2 (@RankCircuits.Cash.L.topD ℝ q4 q77) (RankCircuits.Cash.L.refute _ _ q140)
     (RankCircuits.Cash.L.packD _ _ q142) (@RankCircuits.Cash.L.negD ℝ _ q152 _ 1 q151 q464) rfl
   have q467 := RankCircuits.Cash.L.negD _ _ _ q151 (RankCircuits.Cash.L.refute _ _ q466)
   have q468 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q124) q147) RankCircuits.Cash.Proof.Kind.ge q467
   have q469 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨512, 0, 2⟩) rfl
   have q470 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 2⟩) (⟨0, 512, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q124) rfl
   have q471 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 2⟩) (⟨512, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q146) rfl
   have q472 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q470 q471 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q473 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q468 q469 q472
   have q474 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q124 (⟨512, 0, 2⟩) (⟨0, 512, 2⟩) rfl
   let q475 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 2⟩ q146
   have q476 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q474 (@RankCircuits.Cash.Proof.azl ℝ q4 q475)
   have q477 := @RankCircuits.Cash.Proof.aj ℝ q4 q475 (RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q478 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q476 q477
   have q479 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q475 (RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q480 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q478 q479
   have q481 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q463 q473 q480
   have q482 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q440 q445) q481 (@RankCircuits.Cash.Proof.both ℝ _ q443 q444 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q443 _)
     (@RankCircuits.Cash.Proof.right0 ℝ _ q475 _ q444 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q444 q475) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q483 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q50
   have q484 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q330 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q485 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q330 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q486 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q50) 1 RankCircuits.Cash.Proof.eps
   let q487 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q486
   have q488 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q485 (@RankCircuits.Cash.Proof.azl ℝ q4 q487)
   have q489 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q327 q483 q51 q484 q488
   have q490 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q486 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q491 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q485 q490 q104
   have q492 := RankCircuits.Cash.L.negD _ _ 4 q491 (RankCircuits.Cash.L.packD _ _ q489)
   have q493 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q330) rfl
   have q494 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q486) rfl
   have q495 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q493 q494 (@RankCircuits.Cash.Proof.aj ℝ _ q331 _)
   have q496 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q326 q495 q492
   have q497 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q331 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q486)) RankCircuits.Cash.Proof.Kind.eq q496
   have q498 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 2⟩) (⟨0, 8, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q330) rfl
   have q499 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 2⟩) (⟨4, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q486) rfl
   have q500 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q498 q499 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q501 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q486 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q502 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q486 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q503 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q349)
   have q504 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q502 q503
   have q505 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q483 q348 q48 q501 q504
   have q506 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q349 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q507 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q486) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q349) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q486) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q349) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q502 q506 q104
   have q508 := RankCircuits.Cash.L.negD _ _ 4 q507 (RankCircuits.Cash.L.packD _ _ q505)
   have q509 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q486) rfl
   have q510 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q349) rfl
   let q511 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q349
   have q512 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q509 q510 (@RankCircuits.Cash.Proof.aj ℝ q4 q487 q511)
   have q513 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q326 q512 q508
   have q514 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q487 q511) RankCircuits.Cash.Proof.Kind.eq q513
   have q515 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 2⟩) (⟨0, 4, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q486) rfl
   have q516 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 2⟩) (⟨2, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q349) rfl
   let q517 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 2⟩ q349
   have q518 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 2⟩ q486) q517
   have q519 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q515 q516 q518
   have q520 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q497 q500) (RankCircuits.Cash.Proof.heqMul _ _ _ q514 q519) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ q517 _
     (@RankCircuits.Cash.Proof.right0 ℝ _ _ q517 _ _ q517 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q486 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q517)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q517))
   have q523 := fun (q521 : RankCircuits.Cash.L.D q222 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q215 q9 q217 q221 _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q200) (@RankCircuits.Cash.L.topD ℝ q4 q6) q214 q521 rfl
   have q524 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q219 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q525 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q524 q218 q104
   have q526 := RankCircuits.Cash.L.negD _ _ _ q525 (RankCircuits.Cash.L.refute _ _ q523)
   have q527 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q219) q244) RankCircuits.Cash.Proof.Kind.ge q526
   have q528 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 5⟩) rfl
   have q529 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q219) rfl
   have q530 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) rfl
   have q531 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q529 q530 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q532 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q527 q528 q531
   have q533 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q520 q532 (@RankCircuits.Cash.Proof.both ℝ _ _ q517 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ q517 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q534 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
   have q535 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q536 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q537 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q535 q536
   have q538 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q10 q537)
   have q539 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q535 q133 q104
   have q540 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q13 rfl
   have q541 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q122 rfl
   have q542 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q540 q541 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q543 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q534 q542 (RankCircuits.Cash.L.negD _ _ 1 q539 q538)
   have q544 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
     (⟨50000000, 0, 34657358⟩) rfl
   have q545 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q111 q544 q104
   have q546 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q545 q543)
   have q547 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨340152327881867948309379, 0, 2083324999999⟩) (⟨0, 340152327881867948309379, 2083324999999⟩) q13 rfl
   have q548 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨340152327881867948309379, 0, 2083324999999⟩) (⟨19629443079137562, 0, 83332⟩) q122 rfl
   have q549 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q547 q548 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q550 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q546 q264 q549
   have q551 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q380 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q552 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q380 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q553 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q362)
   have q554 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q552 q553
   have q555 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q376 q361 q66 q551 q554
   have q556 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q362 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q557 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q380) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q362) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q380) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q362) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q552 q556 q104
   have q558 := RankCircuits.Cash.L.negD _ _ 4 q557 (RankCircuits.Cash.L.packD _ _ q555)
   have q559 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q380) rfl
   have q560 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q362) rfl
   let q561 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q362
   have q562 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q559 q560 (@RankCircuits.Cash.Proof.aj ℝ q4 q381 q561)
   have q563 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q326 q562 q558
   have q564 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q381 q561) RankCircuits.Cash.Proof.Kind.eq q563
   have q565 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 2⟩) (⟨0, 64, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q380) rfl
   have q566 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 2⟩) (⟨32, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q362) rfl
   let q567 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 2⟩ q380
   let q568 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 2⟩ q362
   have q569 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q565 q566 (@RankCircuits.Cash.Proof.aj ℝ q4 q567 q568)
   have q570 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q550 (RankCircuits.Cash.Proof.heqMul _ _ _ q564 q569) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q567 q568 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q567)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q568) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q571 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q533 q570 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q567 _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q567) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q572 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1024, 0⟩)
     (⟨19629443079137562, 0, 83332⟩) (⟨19629442993804570, 0, 83332⟩) rfl
   have q573 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨19629442993804570, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q568
   have q574 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q572 q573
   let q575 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q7
   let q576 := RankCircuits.Cash.Proof.node q517 q575
   let q577 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨19629442993804570, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q568
   have q578 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q574 (@RankCircuits.Cash.Proof.aj ℝ q4 q576 q577)
   let q579 := RankCircuits.Cash.Proof.node q444 q475
   let q580 := RankCircuits.Cash.Proof.node q576 q577
   have q581 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q578 (@RankCircuits.Cash.Proof.aj ℝ q4 q579 q580)
   let q582 := RankCircuits.Cash.Proof.node q443 (RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q583 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 8, 2⟩ q330) q567
   let q584 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 340152327881867948309379, 2083324999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q219)
   let q585 := RankCircuits.Cash.Proof.node q582 q583
   have q586 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q582 q583) (@RankCircuits.Cash.Proof.aj ℝ q4 q584 q585)
   have q587 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q584 q585) (RankCircuits.Cash.Proof.node q579 q580)
   have q588 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q586 q581 q587
   have q589 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q482 q571 q588
   have q590 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨340152327881867948309379, 0, 2083324999999⟩) (⟨0, 340152327881867948309379, 2083324999999⟩) rfl
   have q591 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q219 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
   have q592 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q590 q591 q104
   have q593 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q296 (⟨256, 0, 2⟩) (⟨0, 256, 2⟩) rfl
   have q594 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1023, 0, 0⟩) (⟨0, 1024, 0⟩)
     (⟨0, 1, 0⟩) rfl
   have q595 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q596 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q593 q594 q595
   have q597 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q330 (⟨8, 0, 2⟩) (⟨0, 8, 2⟩) rfl
   have q598 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q380 (⟨64, 0, 2⟩) (⟨0, 64, 2⟩) rfl
   have q599 := @RankCircuits.Cash.Proof.both ℝ _ q346 q387 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 2⟩ q330) q567 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q597 q598 q104
   have q600 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q601 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q596 q599 q600
   have q602 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q592 q601 q595
   have q603 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q377 (⟨0, 128, 2⟩) (⟨128, 0, 2⟩) rfl
   have q604 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q146 (⟨0, 512, 2⟩) (⟨512, 0, 2⟩) rfl
   have q605 := @RankCircuits.Cash.Proof.both ℝ _ q388 q304 q444 q475 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q603 q604 q104
   have q606 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q349 (⟨0, 2, 2⟩) (⟨2, 0, 2⟩) rfl
   have q607 := @RankCircuits.Cash.Proof.right0 ℝ _ q517 q575 q359 RankCircuits.Cash.Proof.z q575 q606 (@RankCircuits.Cash.Proof.azl ℝ q4 q575)
   have q608 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 19629442993887903, 83332⟩)
     (⟨19629442993804570, 0, 83332⟩) (⟨0, 1, 0⟩) rfl
   have q609 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q362 (⟨0, 32, 2⟩) (⟨32, 0, 2⟩) rfl
   have q610 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q611 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q608 q609 q610
   have q612 := @RankCircuits.Cash.Proof.aj ℝ q4 q575 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q613 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q607 q611 q612
   have q614 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.node q575 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q615 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q605 q613 q614
   have q616 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q602 q615 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q617 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q426 q589 q616
   have q619 := fun (q1 : (@Not (@LE.le ℝ _ (10 ^ 6) (Nat.cast d.I.G)) :)) => have q232 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q231 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
     have q235 := (RankCircuits.Cash.L.posScaleD _ _ _ 1 q88 q234 (RankCircuits.Cash.L.packD _ _ q232) :); have q241 := (RankCircuits.Cash.L.posScaleD _ _ _ 2 q84 q240 (RankCircuits.Cash.L.negD _ _ _ q237 q235) :); have q252 := (fun
     (q3 : RankCircuits.Cash.L.D q8 6) => have q250 := (RankCircuits.Cash.L.posScaleD _ _ _ 5 q119 q246 (RankCircuits.Cash.L.negD _ _ _ q249 q3) :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q9 q34 q36
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _))
     (@RankCircuits.Cash.Proof.azl ℝ _ _)) _ _ _ _ (RankCircuits.Cash.L.refute _ _ q224) q226 q241 q250 rfl :) :); have q253 := (@RankCircuits.Cash.L.unpackD ℝ q4 q8 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q252) :);
     have q618 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q253 q617 q249 :); (RankCircuits.Cash.Proof.hfalse q618 :)
   exact Classical.byContradiction q619)

/-- The offered palette. -/
abbrev palette (m : x.Meets) : Palette where
  g := t.g r
  C := t.cat r
  K := t.clock
  s := t.I
  rate := x.rate
  cost := x.cost
  roll := t.roll
  accept := x.Accept
  pads := Accept.pad
  wt_nn _ := by
    change 0 ≤ OAI.NumberTheory.RankCircuits.DeskTheory.wt t.K
    unfold OAI.NumberTheory.RankCircuits.DeskTheory.wt
    positivity
  wt_le := by
    change ∑ _ : t.retain, _ ≤ _
    simpa [Theater.clock] using t.wt_le
  vol_le
    | .mark _ => by
      change ((t.S r).prod (t.S r)).vol ≤ _
      rw [Shape.vol_prod, Stage.vol]
      rw [← two_mul]
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q3 := t.toStage
       let q4 := q3.ratio
       let q5 := q3.toDial
       let q6 := 2 * (q4 * Dial.width q5)
       let q7 := q5.I
       let q8 : ℝ := Nat.cast q7.M
       let q10 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       let q11 : ℝ := Nat.cast q7.G
       let q12 := RankCircuits.Cash.Proof.pre q11 1 RankCircuits.Cash.Proof.eps
       let q13 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12
       let q14 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q13) 1 RankCircuits.Cash.Proof.eps
       let q15 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
       let q16 : ℝ := Nat.cast q5.k
       let q17 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q5.n)⁻¹ 1 RankCircuits.Cash.Proof.eps
       let q18 := RankCircuits.Cash.Proof.pre q16 1 (RankCircuits.Cash.Proof.pre (Real.log 2) 1 q17)
       let q19 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18
       let q20 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q19) 1 RankCircuits.Cash.Proof.eps
       let q21 := RankCircuits.Cash.Proof.node q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
       have q22 := @RankCircuits.Cash.L.linkAtom ℝ q10 RankCircuits.Cash.L.Rules.realLaw q13
       have q23 := @RankCircuits.Cash.L.linkAtom ℝ q10 RankCircuits.Cash.L.Rules.realLaw q19
       have q25 := @RankCircuits.Cash.L.linkOne ℝ q10 RankCircuits.Cash.L.Rules.realLaw
       have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q27 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q26 (@RankCircuits.Cash.Proof.azl ℝ q10 q19)
       have q28 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨1, 0, 0⟩) rfl
       have q29 := @RankCircuits.Cash.Proof.normAtom ℝ q10 (Real.log 2)
       have q30 := @RankCircuits.Cash.Proof.epsL ℝ q10 (RankCircuits.Cash.Proof.pre (Real.log 2) 1 RankCircuits.Cash.Proof.eps)
       have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q16 _ _ _ 1 q30) (@Eq.refl Bool true)
       have q32 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q16) q29 q31
       have q33 := @RankCircuits.Cash.Proof.preL ℝ _ (Real.log 2) RankCircuits.Cash.Proof.eps q17 q17 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q17)
       have q34 := @RankCircuits.Cash.Proof.preL ℝ _ q16 (RankCircuits.Cash.Proof.pre (Real.log 2) 1 RankCircuits.Cash.Proof.eps) q17 (RankCircuits.Cash.Proof.pre (Real.log 2) 1 q17) 1 q33
       have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 (@Eq.refl Bool true)
       have q36 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q32 (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q35
       have q37 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ _) q36
       have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q39 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q10) q38
       have q40 := @RankCircuits.Cash.Proof.ajs ℝ q10 q19 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q37 q39 q40
       have q42 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q41 (Dial.width_ge q5)
       have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q44 := @RankCircuits.Cash.Proof.azl ℝ q10 RankCircuits.Cash.Proof.z
       have q45 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q26 q43 q44
       have q46 := RankCircuits.Cash.L.negD _ _ 5 q45 (RankCircuits.Cash.L.packD _ _ q42)
       have q47 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q48 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q38 q47 q44
       have q50 := fun (q24 : RankCircuits.Cash.L.D q19 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q23 q25 q27 (@RankCircuits.Cash.Proof.azr ℝ _ _) _ 1 5 _ q24 (RankCircuits.Cash.L.packD _ _ q28)
         (RankCircuits.Cash.L.negD _ _ 6 q48 q46) (@RankCircuits.Cash.L.topD ℝ _ _) rfl
       have q51 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q11 _ q13 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q11) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q19 _ q37 q43)
         (@RankCircuits.Cash.Proof.ajs ℝ _ q13 _)) (Dial.width_le q5)
       have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q53 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18) q13 q19 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q47 q52 q44
       have q54 := RankCircuits.Cash.L.negD _ _ 5 q53 (RankCircuits.Cash.L.packD _ _ q51)
       have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q56 := @RankCircuits.Cash.Proof.both ℝ _ q19 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18) q13 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q43 q55 q44
       have q58 := fun (q9 : RankCircuits.Cash.L.D q21 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q22 q23 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q13 q19 _ q13 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q18 _ _ rfl)
         (@RankCircuits.Cash.Proof.azl ℝ _ q13)) (@RankCircuits.Cash.Proof.left1 ℝ _ q15 _ _ _ q15 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q20 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q15)) _ _ 5 _ (@RankCircuits.Cash.L.topD ℝ q10 q13)
         (RankCircuits.Cash.L.refute _ _ q50) (RankCircuits.Cash.L.negD _ _ 6 q56 q54) q9 rfl
       have q59 := @RankCircuits.Cash.L.unpackD ℝ q10 q21 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q58)
       have q60 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨100000000, 0, 69314718⟩) rfl
       have q61 := @RankCircuits.Cash.L.linkAtom ℝ q10 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
       have q62 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q63 := @RankCircuits.Cash.Proof.azr ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
       have q64 := RankCircuits.Cash.L.log2Upper _ _ q61 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q62 q63)
       have q65 := @RankCircuits.Cash.Proof.epsL ℝ q10 RankCircuits.Cash.Proof.eps
       have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q65 rfl
       have q67 := @RankCircuits.Cash.Proof.epsR ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
       have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q67 rfl
       have q69 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q66 q68 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q70 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q60 q69 (RankCircuits.Cash.L.packD _ _ q64)
       have q71 := @RankCircuits.Cash.L.unpackD ℝ q10 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
         (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q70
       have q72 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨247183323229204160021619, 0, 4166649999999⟩) rfl
       have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨247183323229204160021619, 0, 4166649999999⟩) (⟨247183323229204160021619, 0, 4166649999999⟩) q65 rfl
       have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨247183323229204160021619, 0, 4166649999999⟩) (⟨0, 7132202995130202, 83332⟩) q67 rfl
       have q75 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q73 q74 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q76 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q71 q72 q75
       have q77 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q14 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
       let q78 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 2 RankCircuits.Cash.Proof.eps)
       have q79 := @RankCircuits.Cash.L.linkAtom ℝ q10 RankCircuits.Cash.L.Rules.realLaw q78
       have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 1 1 q65) rfl
       have q81 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q14 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       let q82 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q78) 1 RankCircuits.Cash.Proof.eps
       let q83 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q82
       have q84 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q81 (@RankCircuits.Cash.Proof.azr ℝ q10 q83)
       have q85 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q22 q79 q80 q77 q84
       have q86 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q85)
       have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q82) (@Eq.refl Bool true)
       have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q14) (@Eq.refl Bool true)
       let q89 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q82
       have q90 := @RankCircuits.Cash.Proof.aj ℝ q10 q89 (RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q14)
       have q91 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q87 q88 q90
       let q93 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q15 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
       have q94 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨8, 0, 0⟩) rfl
       have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q65 rfl
       have q96 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
         (⟨6, 0, 0⟩) rfl
       have q97 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨4, 0, 0⟩) rfl
       have q98 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨2, 0, 0⟩) rfl
       have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q65 rfl
       have q100 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
         (⟨3, 0, 0⟩) rfl
       have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q65 rfl
       have q102 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
         (⟨2, 0, 0⟩) rfl
       have q103 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q61 q61 q98 q98 q101 q102
       have q104 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q103 q61 q97 q98 q99 q100
       have q105 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q104 q104 q94 q94 q95 q96
       have q106 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨125, 0, 0⟩) rfl
       have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨125, 0, 0⟩) (⟨125, 0, 0⟩) (⟨15625, 0, 0⟩) q65 rfl
       have q108 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
         (⟨6, 0, 0⟩) rfl
       have q109 := @RankCircuits.Cash.L.linkAtom ℝ q10 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)
       have q110 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨25, 0, 0⟩) rfl
       have q111 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨5, 0, 0⟩) rfl
       have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨5, 0, 0⟩) (⟨125, 0, 0⟩) q65 rfl
       have q113 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
         (⟨3, 0, 0⟩) rfl
       have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨25, 0, 0⟩) q65 rfl
       have q115 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
         (⟨2, 0, 0⟩) rfl
       have q116 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q109 q109 q111 q111 q114 q115
       have q117 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q116 q109 q110 q111 q112 q113
       have q118 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q117 q117 q106 q106 q107 q108
       have q119 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨64, 0, 0⟩) rfl
       have q120 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨15625, 0, 0⟩) rfl
       have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q65 rfl
       have q122 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q105 q118 q119 q120 q121 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q123 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 RankCircuits.Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
       have q124 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q123 (@RankCircuits.Cash.Proof.azl ℝ q10 q13)
       have q125 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨1000000, 0, 0⟩) rfl
       have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) q65 rfl
       have q127 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q125 q126 (RankCircuits.Cash.L.packD _ _ q28)
       have q128 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨1, 0, 999999⟩) rfl
       have q129 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q10 10)
       have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q65 rfl
       have q131 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q129 q130
       have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q65 rfl
       have q133 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q131 (@RankCircuits.Cash.Proof.normNat ℝ q10 10) q132
       have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q65 rfl
       have q135 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q133 q134
       have q136 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 RankCircuits.Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
       have q137 := @RankCircuits.Cash.Proof.ajs ℝ q10 q13 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps)
       have q138 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q11) (RankCircuits.Cash.Proof.normNeg _ _ _ q135 q136) q137
       have q139 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q138 (Dial.G_large q5)
       have q140 := RankCircuits.Cash.L.negD _ _ 5 (@RankCircuits.Cash.Proof.both ℝ _ _ q13 _ _ _ _ _ q123 q52 q44) (RankCircuits.Cash.L.packD _ _ q139)
       have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q65 rfl
       have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q12) (@Eq.refl Bool true)
       have q143 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ q12)
       have q144 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q141 q142 q143
       have q145 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q128 q144 q140
       have q146 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q12 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
       have q147 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ q12) (RankCircuits.Cash.Proof.leaf
         ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ q12) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q38 q146 q44
       have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) q65 rfl
       have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q12) rfl
       have q150 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) q13
       have q151 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ q12) (RankCircuits.Cash.Proof.leaf
         ⟨1000000, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) q13 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
         ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) q13) q148 q149 q150
       have q152 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q125 q151 (RankCircuits.Cash.L.negD _ _ _ q147 q145)
       have q153 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
       have q154 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
       have q155 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q154 (@RankCircuits.Cash.Proof.azr ℝ q10 q15)
       have q156 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q155 q153 (@RankCircuits.Cash.Proof.azr ℝ q10 q15)
       have q158 := fun (q92 : RankCircuits.Cash.L.D q93 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q22 q122 q124 q156 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q10 q13) q127 q152 q92 (@Eq.refl Bool true)
       have q159 := @RankCircuits.Cash.L.unpackD ℝ q10 q93 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q158)
       have q160 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨62, 0, 0⟩) rfl
       have q161 := @RankCircuits.Cash.Proof.epsR ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
       have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨62, 0, 0⟩) (⟨0, 372, 0⟩) q161 rfl
       have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨62, 0, 0⟩) (⟨62, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q14) rfl
       have q164 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨62, 0, 0⟩) (⟨0, 372, 0⟩) q67 rfl
       let q165 := RankCircuits.Cash.Proof.leaf ⟨62, 0, 0⟩ q14
       have q166 := @RankCircuits.Cash.Proof.aj ℝ q10 q165 (RankCircuits.Cash.Proof.leaf ⟨0, 372, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
       have q167 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q163 q164 q166
       have q168 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q165 (RankCircuits.Cash.Proof.leaf ⟨0, 372, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 372, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
       have q169 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q167 q162 q168
       have q170 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q159 q160 q169
       have q171 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q14 (⟨0, 64, 0⟩) (⟨62, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       let q172 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q14
       have q173 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q171 (@RankCircuits.Cash.Proof.aj ℝ q10 q89 q172)
       let q174 := RankCircuits.Cash.Proof.node q89 q172
       have q175 := @RankCircuits.Cash.Proof.aj ℝ q10 q174 (RankCircuits.Cash.Proof.leaf ⟨0, 372, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
       have q176 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q173 q175
       have q177 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q174 (RankCircuits.Cash.Proof.leaf ⟨0, 372, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 372, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
       have q178 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q176 q177
       have q179 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q86 q91) q170 q178
       have q180 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
         (⟨0, 7132202995130202, 83332⟩) (⟨0, 372, 0⟩) (⟨0, 7132203026130078, 83332⟩) rfl
       have q181 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨247183323229204160021619, 0, 4166649999999⟩ RankCircuits.Cash.Proof.eps) q174
       let q182 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨247183323229204160021619, 0, 4166649999999⟩ RankCircuits.Cash.Proof.eps) q174
       have q183 := @RankCircuits.Cash.Proof.aj ℝ q10 q182 (RankCircuits.Cash.Proof.leaf ⟨0, 7132203026130078, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
       have q184 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q181 q180 q183
       have q185 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q182 (RankCircuits.Cash.Proof.leaf ⟨0, 7132203026130078, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 372, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
       have q186 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q184 q185
       have q187 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q76 q179 q186
       have q188 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨50000000, 0, 34657358⟩) rfl
       have q189 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
       have q190 := @RankCircuits.Cash.Proof.azl ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
       have q191 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q189 q190
       have q192 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q61 q191)
       have q193 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q194 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q189 q193 q44
       have q195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q65 rfl
       have q196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q67 rfl
       have q197 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q195 q196 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q198 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q188 q197 (RankCircuits.Cash.L.negD _ _ 1 q194 q192)
       have q199 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
         (⟨50000000, 0, 34657358⟩) rfl
       have q200 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q38 q199 q44
       have q201 := @RankCircuits.Cash.L.unpackD ℝ q10 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
         (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q200 q198)
       have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨247183323229204160021619, 0, 4166649999999⟩) (⟨0, 247183323229204160021619, 4166649999999⟩) q65 rfl
       have q203 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨247183323229204160021619, 0, 4166649999999⟩) (⟨7132203098026141, 0, 83332⟩) q67 rfl
       have q204 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q202 q203 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q205 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q201 q72 q204
       let q206 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 16 RankCircuits.Cash.Proof.eps)
       have q207 := @RankCircuits.Cash.L.linkAtom ℝ q10 RankCircuits.Cash.L.Rules.realLaw q206
       let q208 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 32 RankCircuits.Cash.Proof.eps)
       have q209 := @RankCircuits.Cash.L.linkAtom ℝ q10 RankCircuits.Cash.L.Rules.realLaw q208
       have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 16 16 q65) rfl
       let q211 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q206) 1 RankCircuits.Cash.Proof.eps
       have q212 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q211 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
       have q213 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q211 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       let q214 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q208) 1 RankCircuits.Cash.Proof.eps
       let q215 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q214
       have q216 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q213 (@RankCircuits.Cash.Proof.azr ℝ q10 q215)
       have q217 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q207 q209 q210 q212 q216
       have q218 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q217)
       have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q214) (@Eq.refl Bool true)
       have q220 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q211) (@Eq.refl Bool true)
       let q221 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q211
       have q222 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q214) q221
       have q223 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q219 q220 q222
       have q224 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨1, 0, 1⟩) rfl
       have q225 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q82 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
       let q226 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 4 RankCircuits.Cash.Proof.eps)
       have q227 := @RankCircuits.Cash.L.linkAtom ℝ q10 RankCircuits.Cash.L.Rules.realLaw q226
       have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 2 2 q65) rfl
       have q229 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q82 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       let q230 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q226) 1 RankCircuits.Cash.Proof.eps
       let q231 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q230
       have q232 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q229 (@RankCircuits.Cash.Proof.azl ℝ q10 q231)
       have q233 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q79 q227 q228 q225 q232
       have q234 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q230 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q235 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q229 q234 q44
       have q236 := RankCircuits.Cash.L.negD _ _ 4 q235 (RankCircuits.Cash.L.packD _ _ q233)
       have q237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q82) rfl
       have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q230) rfl
       let q239 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q230
       have q240 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q237 q238 (@RankCircuits.Cash.Proof.aj ℝ q10 q83 q239)
       have q241 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q224 q240 q236
       have q242 := @RankCircuits.Cash.L.unpackD ℝ q10 (RankCircuits.Cash.Proof.node q83 q239) RankCircuits.Cash.Proof.Kind.eq q241
       have q243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q82) rfl
       have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q230) rfl
       let q245 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q82
       let q246 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q230
       have q247 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q243 q244 (@RankCircuits.Cash.Proof.aj ℝ q10 q245 q246)
       have q248 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q218 q223) (RankCircuits.Cash.Proof.heqMul _ _ _ q242 q247) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q221 _ _ _
         (@RankCircuits.Cash.Proof.right1 ℝ _ q245 q246 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q246) (@RankCircuits.Cash.Proof.aj ℝ _ q245 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q221))
       have q249 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q205 q248 (@RankCircuits.Cash.Proof.right0 ℝ _ _ q221 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ q245 _ _ _ _
         (@RankCircuits.Cash.Proof.aj ℝ _ _ q245) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q221))
       have q250 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q214 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
       let q251 := RankCircuits.Cash.Proof.pre q11 64 RankCircuits.Cash.Proof.eps
       let q252 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q251
       have q253 := @RankCircuits.Cash.L.linkAtom ℝ q10 RankCircuits.Cash.L.Rules.realLaw q252
       have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 32 32 q65) rfl
       have q255 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q214 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       let q256 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q252) 1 RankCircuits.Cash.Proof.eps
       let q257 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q256
       have q258 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q255 (@RankCircuits.Cash.Proof.azl ℝ q10 q257)
       have q259 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q209 q253 q254 q250 q258
       have q260 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q256 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q261 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q255 q260 q44
       have q262 := RankCircuits.Cash.L.negD _ _ 4 q261 (RankCircuits.Cash.L.packD _ _ q259)
       have q263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q214) rfl
       have q264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q256) rfl
       let q265 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q256
       have q266 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q263 q264 (@RankCircuits.Cash.Proof.aj ℝ q10 q215 q265)
       have q267 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q224 q266 q262
       have q268 := @RankCircuits.Cash.L.unpackD ℝ q10 (RankCircuits.Cash.Proof.node q215 q265) RankCircuits.Cash.Proof.Kind.eq q267
       have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q214) rfl
       have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q256) rfl
       let q271 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q214
       have q272 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q269 q270 (@RankCircuits.Cash.Proof.aj ℝ q10 q271 q257)
       let q274 := RankCircuits.Cash.Proof.pre q4 1 q18
       let q275 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q274
       let q276 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q275) 1 RankCircuits.Cash.Proof.eps
       let q277 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q276
       let q278 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q274
       let q279 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q278) 1 RankCircuits.Cash.Proof.eps
       let q280 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q279
       let q281 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q277) q280
       have q282 := @RankCircuits.Cash.L.linkAtom ℝ q10 RankCircuits.Cash.L.Rules.realLaw q278
       have q283 := @RankCircuits.Cash.L.linkAtom ℝ q10 RankCircuits.Cash.L.Rules.realLaw q275
       have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q274) rfl
       have q285 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q280
       have q286 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q279 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q287 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q276
       have q288 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q62 (@RankCircuits.Cash.Proof.azl ℝ q10 q287)
       have q289 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q288 q286 (@RankCircuits.Cash.Proof.azr ℝ q10 q287)
       have q290 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q61 q282 q283 q284 q285 q289
       have q291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q274) rfl
       let q294 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
       let q295 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q294
       have q296 := @RankCircuits.Cash.L.linkAtom ℝ q10 RankCircuits.Cash.L.Rules.realLaw q295
       have q297 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q26 (@RankCircuits.Cash.Proof.azl ℝ q10 q295)
       have q298 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q4 _ q295 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4) q39 (@RankCircuits.Cash.Proof.ajs ℝ _ q295 _))
         (Stage.ratio_ge q3)
       have q299 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q294 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q300 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q295 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
         ⟨0, 1, 0⟩ q294) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q26 q299 q44
       have q301 := RankCircuits.Cash.L.negD _ _ 5 q300 (RankCircuits.Cash.L.packD _ _ q298)
       have q302 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q294 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q303 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q294) (RankCircuits.Cash.Proof.leaf
         ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q295 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q38 q302 q44
       have q305 := fun (q293 : RankCircuits.Cash.L.D q295 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q296 q25 q297 (@RankCircuits.Cash.Proof.azr ℝ _ _) _ 1 5 _ q293 (RankCircuits.Cash.L.packD _ _ q28)
         (RankCircuits.Cash.L.negD _ _ 6 q303 q301) (@RankCircuits.Cash.L.topD ℝ _ _) rfl
       have q306 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q18)
       have q307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q306 rfl
       have q309 := fun (q292 : RankCircuits.Cash.L.D q278 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q307 _ _ _ (RankCircuits.Cash.L.refute _ _ q305) (RankCircuits.Cash.L.refute _ _ q50) q292 (@Eq.refl Bool true)
       have q310 := @RankCircuits.Cash.L.weaken ℝ _ q278 1 3 rfl (RankCircuits.Cash.L.refute _ _ q309)
       have q311 := RankCircuits.Cash.L.posScaleD _ _ _ _ q98 q291 q310
       have q312 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q279 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q313 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q276 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q314 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q193 q313 q44
       have q315 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q314 q312 q44
       have q317 := fun (q273 : RankCircuits.Cash.L.D q281 3) => RankCircuits.Cash.L.orClash _ _ _ _ q290 q311 (RankCircuits.Cash.L.negD _ _ _ q315 q273)
       have q318 := @RankCircuits.Cash.L.unpackD ℝ q10 q281 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q317)
       let q320 := RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps
       let q321 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q320
       let q322 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q321) 1 RankCircuits.Cash.Proof.eps
       let q323 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q322
       have q324 := @RankCircuits.Cash.L.linkAtom ℝ q10 RankCircuits.Cash.L.Rules.realLaw q321
       let q329 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 8 RankCircuits.Cash.Proof.eps)
       have q334 := fun (q332 : RankCircuits.Cash.L.D q13 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q22 q122 q124 q156 _ _ _ _ q332 q127 q152 (@RankCircuits.Cash.L.topD ℝ q10 q93) rfl
       have q336 := fun (q331 : RankCircuits.Cash.L.D q78 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q80 _ _ _ (RankCircuits.Cash.L.refute _ _ q334) (RankCircuits.Cash.L.refute _ _ q334) q331 rfl
       have q338 := fun (q330 : RankCircuits.Cash.L.D q226 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q228 _ _ _ (RankCircuits.Cash.L.refute _ _ q336) (RankCircuits.Cash.L.refute _ _ q336) q330 rfl
       have q339 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 4 4 q65) rfl
       have q341 := fun (q328 : RankCircuits.Cash.L.D q329 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q339 _ _ _ (RankCircuits.Cash.L.refute _ _ q338) (RankCircuits.Cash.L.refute _ _ q338) q328 (@Eq.refl Bool true)
       have q342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 8 8 q65) rfl
       have q344 := fun (q327 : RankCircuits.Cash.L.D q206 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q342 _ _ _ (RankCircuits.Cash.L.refute _ _ q341) (RankCircuits.Cash.L.refute _ _ q341) q327 (@Eq.refl Bool true)
       have q346 := fun (q326 : RankCircuits.Cash.L.D q208 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q210 _ _ _ (RankCircuits.Cash.L.refute _ _ q344) (RankCircuits.Cash.L.refute _ _ q344) q326 rfl
       have q348 := fun (q325 : RankCircuits.Cash.L.D q252 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q254 _ _ _ (RankCircuits.Cash.L.refute _ _ q346) (RankCircuits.Cash.L.refute _ _ q346) q325 rfl
       have q349 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q11)
       have q350 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q349 q80
       have q351 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q350 q228
       have q352 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q351 q339
       have q353 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q352 q342
       have q354 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q353 q210
       have q355 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q354 q254
       have q356 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q251 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q357 := @RankCircuits.Cash.Proof.normNeg ℝ _ (q11 ^ 64 :) q252 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q251) q355 q356
       have q358 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q8) q357 (@RankCircuits.Cash.Proof.ajs ℝ _ q321 _)
       have q359 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q358 (Scale.G_le q7)
       have q360 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q251 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q361 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q320 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q362 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q251) q321 q252 (RankCircuits.Cash.Proof.leaf
         ⟨0, 1, 0⟩ q320) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q360 q361 q44
       have q363 := RankCircuits.Cash.L.negD _ _ 5 q362 (RankCircuits.Cash.L.packD _ _ q359)
       have q364 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q320 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q365 := @RankCircuits.Cash.Proof.left1 ℝ _ q252 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q320) q321 RankCircuits.Cash.Proof.z q252 q364 (@RankCircuits.Cash.Proof.azr ℝ q10 q252)
       have q366 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q322 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q367 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q322
       have q368 := @RankCircuits.Cash.Proof.left1 ℝ _ q257 q323 q367 RankCircuits.Cash.Proof.z q257 q366 (@RankCircuits.Cash.Proof.azr ℝ q10 q257)
       have q370 := fun (q319 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q257 q323) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q253 q324 q365 q368 _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q348)
         (@RankCircuits.Cash.L.topD ℝ q10 q321) q363 q319 (@Eq.refl Bool true)
       have q371 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q260 q366 q44
       have q372 := RankCircuits.Cash.L.negD _ _ _ q371 (RankCircuits.Cash.L.refute _ _ q370)
       let q373 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q256
       have q374 := @RankCircuits.Cash.L.unpackD ℝ q10 (RankCircuits.Cash.Proof.node q373 q367) RankCircuits.Cash.Proof.Kind.ge q372
       let q375 := RankCircuits.Cash.Proof.node q277 q367
       have q376 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q10 q277 q367) (@RankCircuits.Cash.Proof.aj ℝ q10 q373 q375)
       let q377 := RankCircuits.Cash.Proof.node q373 q375
       have q378 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q377
       have q379 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q376 q378
       have q380 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q377) q280
       have q381 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q379 q380
       have q382 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q318 q374 q381
       have q383 := @RankCircuits.Cash.Proof.right0 ℝ _ q373 q375 q257 RankCircuits.Cash.Proof.z q375 q260 (@RankCircuits.Cash.Proof.azl ℝ q10 q375)
       have q384 := @RankCircuits.Cash.Proof.ajs ℝ q10 q271 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
       let q385 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q271
       have q386 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q384 q383 (@RankCircuits.Cash.Proof.aj ℝ q10 q385 q375)
       have q387 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q385 q375) q280
       have q388 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q386 q387
       have q389 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q268 q272) q382 q388
       have q390 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
         (⟨7132203098026141, 0, 83332⟩) (⟨1, 0, 0⟩) (⟨7132203098109474, 0, 83332⟩) rfl
       have q391 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q214 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q392 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q214) q246 q271 RankCircuits.Cash.Proof.z q246 q391 (@RankCircuits.Cash.Proof.azl ℝ q10 q246)
       have q393 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨7132203098109474, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q246
       have q394 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q390 q392 q393
       let q395 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨7132203098109474, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q246
       have q396 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q394 (@RankCircuits.Cash.Proof.aj ℝ q10 q395 q375)
       let q397 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 247183323229204160021619, 4166649999999⟩ RankCircuits.Cash.Proof.eps) q245
       let q398 := RankCircuits.Cash.Proof.node q395 q375
       have q399 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q396 (@RankCircuits.Cash.Proof.aj ℝ q10 q397 q398)
       have q400 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q397 q398) (RankCircuits.Cash.Proof.node q221 q280)
       have q401 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q399 (@RankCircuits.Cash.Proof.aj ℝ q10 q221 q280) q400
       have q402 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q249 q389 q401
       have q403 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 RankCircuits.Cash.Proof.eps (⟨247183323229204160021619, 0, 4166649999999⟩) (⟨0, 247183323229204160021619, 4166649999999⟩) rfl
       have q404 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q82 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
       have q405 := @RankCircuits.Cash.Proof.left0 ℝ _ q89 q172 q245 RankCircuits.Cash.Proof.z q172 q404 (@RankCircuits.Cash.Proof.azl ℝ q10 q172)
       have q406 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨247183323229204160021619, 0, 4166649999999⟩ RankCircuits.Cash.Proof.eps) q174 (RankCircuits.Cash.Proof.leaf
         ⟨0, 247183323229204160021619, 4166649999999⟩ RankCircuits.Cash.Proof.eps) q245 RankCircuits.Cash.Proof.z q172 q172 q403 q405 (@RankCircuits.Cash.Proof.azl ℝ q10 q172)
       have q407 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
         (⟨0, 7132203026130078, 83332⟩) (⟨7132203098109474, 0, 83332⟩) (⟨71979396, 0, 83332⟩) rfl
       have q408 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨71979396, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q246
       have q409 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q407 q408
       let q410 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨71979396, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q246
       have q411 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q409 (@RankCircuits.Cash.Proof.aj ℝ q10 q410 q375)
       let q412 := RankCircuits.Cash.Proof.node q410 q375
       have q413 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q406 q411 (@RankCircuits.Cash.Proof.aj ℝ q10 q172 q412)
       have q414 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 372, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q221
       let q415 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 372, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q221
       have q416 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q414 (@RankCircuits.Cash.Proof.aj ℝ q10 q415 q280)
       have q417 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q172 q412) (RankCircuits.Cash.Proof.node q415 q280)
       have q418 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q413 q416 q417
       have q419 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q187 q402 q418
       have q420 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨1, 0, 193492⟩) rfl
       have q421 := @RankCircuits.Cash.Proof.epsL ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
       have q422 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) q421 rfl
       have q423 := @RankCircuits.Cash.Proof.epsL ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
       have q424 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q423 rfl
       have q425 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 193493, 0⟩)
         (⟨193493, 0, 0⟩) rfl
       have q426 := @RankCircuits.Cash.Proof.azl ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨83333, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
       have q427 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q425 q426
       have q428 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q61 q109 q98 q111 q422 q424 q427 (@Eq.refl Bool true)
       have q429 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨83333, 0, 0⟩)
         (⟨0, 83333, 0⟩) rfl
       have q430 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q425 q429 q44
       have q431 := RankCircuits.Cash.L.negD _ _ 1 q430 (RankCircuits.Cash.L.packD _ _ q428)
       have q432 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 193492⟩) (⟨1, 0, 0⟩) q67 rfl
       have q433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193492⟩) (⟨0, 83333, 193492⟩) q161 rfl
       have q434 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q432 q433 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q435 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q420 q434 q431
       have q436 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 83333, 193492⟩)
         (⟨83333, 0, 193492⟩) rfl
       have q437 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q193 q436 q44
       have q438 := @RankCircuits.Cash.L.unpackD ℝ q10 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨83333, 0, 193492⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q437 q435)
       have q439 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨71979396, 0, 83332⟩) rfl
       have q440 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨71979396, 0, 83332⟩) (⟨0, 71979396, 83332⟩) q67 rfl
       have q441 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 193492⟩) (⟨71979396, 0, 83332⟩) (⟨372, 0, 0⟩) q161 rfl
       have q442 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q440 q441 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q443 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q438 q439 q442
       have q444 := @RankCircuits.Cash.L.linkAtom ℝ q10 RankCircuits.Cash.L.Rules.realLaw q329
       have q445 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q230 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
       have q446 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q230 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       let q447 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q329) 1 RankCircuits.Cash.Proof.eps
       let q448 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q447
       have q449 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q446 (@RankCircuits.Cash.Proof.azl ℝ q10 q448)
       have q450 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q227 q444 q339 q445 q449
       have q451 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q447 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q452 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q446 q451 q44
       have q453 := RankCircuits.Cash.L.negD _ _ 4 q452 (RankCircuits.Cash.L.packD _ _ q450)
       have q454 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q230) rfl
       have q455 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q447) rfl
       have q456 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q454 q455 (@RankCircuits.Cash.Proof.aj ℝ _ q231 _)
       have q457 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q224 q456 q453
       have q458 := @RankCircuits.Cash.L.unpackD ℝ q10 (RankCircuits.Cash.Proof.node q231 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q447)) RankCircuits.Cash.Proof.Kind.eq q457
       have q459 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q230) rfl
       have q460 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q447) rfl
       have q461 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q459 q460 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q462 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q443 (RankCircuits.Cash.Proof.heqMul _ _ _ q458 q461) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
         (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have q463 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q447 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
       have q464 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q447 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q465 := @RankCircuits.Cash.Proof.azl ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q211)
       have q466 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q464 q465
       have q467 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q444 q207 q342 q463 q466
       have q468 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q211 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q469 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q447) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q211) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q447) (RankCircuits.Cash.Proof.leaf
         ⟨0, 1, 0⟩ q211) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q464 q468 q44
       have q470 := RankCircuits.Cash.L.negD _ _ 4 q469 (RankCircuits.Cash.L.packD _ _ q467)
       have q471 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q447) rfl
       have q472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q211) rfl
       let q473 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q211
       have q474 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q471 q472 (@RankCircuits.Cash.Proof.aj ℝ q10 q448 q473)
       have q475 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q224 q474 q470
       have q476 := @RankCircuits.Cash.L.unpackD ℝ q10 (RankCircuits.Cash.Proof.node q448 q473) RankCircuits.Cash.Proof.Kind.eq q475
       have q477 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q447) rfl
       have q478 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q211) rfl
       let q479 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q211
       have q480 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q447) q479
       have q481 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q477 q478 q480
       have q482 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q447 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
       have q483 := @RankCircuits.Cash.Proof.azr ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨372, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
       have q484 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q482 q483
       have q485 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨372, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q479
       have q486 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q484 q485
       have q487 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 71979396, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q230)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨372, 0, 0⟩ (RankCircuits.Cash.Proof.pre
         (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q479)
       have q488 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q486 q487
       have q489 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q462 (RankCircuits.Cash.Proof.heqMul _ _ _ q476 q481) q488
       let q491 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q295) 1 RankCircuits.Cash.Proof.eps
       let q492 := RankCircuits.Cash.Proof.node q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q491)
       have q493 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q11 q4 q13 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q11) (@RankCircuits.Cash.Proof.normNeg ℝ _ q4 q295 _
         (@RankCircuits.Cash.Proof.normAtom ℝ _ q4) q299) (@RankCircuits.Cash.Proof.ajs ℝ _ q13 _)) (Stage.ratio_le q3)
       have q494 := RankCircuits.Cash.L.negD _ _ 5 (@RankCircuits.Cash.Proof.both ℝ _ _ q13 q295 _ _ _ _ q302 q52 q44) (RankCircuits.Cash.L.packD _ _ q493)
       have q495 := RankCircuits.Cash.L.negD _ _ 6 (@RankCircuits.Cash.Proof.both ℝ _ q295 _ _ q13 _ _ _ q299 q55 q44) q494
       have q496 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q302 (@RankCircuits.Cash.Proof.azl ℝ q10 q13)
       have q497 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q491 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q498 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q497 (@RankCircuits.Cash.Proof.azr ℝ q10 q15)
       have q500 := fun (q490 : RankCircuits.Cash.L.D q492 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q22 q296 q496 q498 _ _ 5 _ (@RankCircuits.Cash.L.topD ℝ q10 q13) (RankCircuits.Cash.L.refute _ _ q305) q495 q490
         (@Eq.refl Bool true)
       have q501 := @RankCircuits.Cash.L.unpackD ℝ q10 q492 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q500)
       let q503 := RankCircuits.Cash.Proof.node q287 q323
       have q504 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q366 (@RankCircuits.Cash.Proof.azr ℝ q10 q287)
       have q505 := RankCircuits.Cash.L.posScaleD _ _ _ _ q98 q291 (@RankCircuits.Cash.L.topD ℝ q10 q278)
       have q508 := fun (q506 : RankCircuits.Cash.L.D q321 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q253 q324 q365 q368 _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q348) q506 q363 (@RankCircuits.Cash.L.topD ℝ _ _) rfl
       have q509 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q4) (@Eq.trans ℝ _ _ q19 (@RankCircuits.Cash.Rules.div_rule ℝ _ _ _) (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ _ _ q19 q32
         (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q35)) q307
       have q510 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q10 2) q509 q284
       have q511 := RankCircuits.Cash.Proof.normSub q6 _ _ _ _ q510 (@RankCircuits.Cash.Proof.normNeg ℝ _ q8 q321 _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q8) q361) (@RankCircuits.Cash.Proof.aj ℝ _ q275 _)
       have q513 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q274) rfl
       have q514 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q320) (@Eq.refl Bool true)
       have q515 := @RankCircuits.Cash.Proof.aj ℝ q10 q278 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q320)
       have q516 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q513 q514 q515
       have q518 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q320) rfl
       have q519 := @RankCircuits.Cash.Proof.aj ℝ q10 q275 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q320)
       have q520 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q291 q518 q519
       let q527 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20
       let q528 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q491
       let q529 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q527 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q279)) q528
       have q530 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q531 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q20) q280 q527 RankCircuits.Cash.Proof.z q280 q530 (@RankCircuits.Cash.Proof.azl ℝ q10 q280)
       have q532 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q531 q497 (@RankCircuits.Cash.Proof.azr ℝ q10 q280)
       have q533 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q296 q23 q282 q307 (@RankCircuits.Cash.Proof.ajs ℝ q10 q528 q527) q532
       have q534 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q491 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q535 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q536 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q535 q286 q44
       have q537 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q536 q534 q44
       have q539 := fun (q526 : RankCircuits.Cash.L.D q529 3) => RankCircuits.Cash.L.orClash _ _ _ _ q533 q310 (RankCircuits.Cash.L.negD _ _ _ q537 q526)
       have q540 := @RankCircuits.Cash.L.unpackD ℝ q10 q529 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q539)
       have q543 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q14 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q544 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q322 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q545 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q313 q544 q44
       have q546 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨71979396, 0, 83332⟩)
         (⟨0, 71979396, 83332⟩) rfl
       have q547 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q230 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
       have q548 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q546 q547 q44
       have q549 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q548 q545 q44
       let q550 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14
       have q551 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q543 q549 (@RankCircuits.Cash.Proof.azr ℝ q10 q550)
       have q552 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 372, 0⟩)
         (⟨372, 0, 0⟩) rfl
       have q553 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q211 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
       have q554 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 372, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q221 (RankCircuits.Cash.Proof.leaf ⟨372, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q479 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q552 q553 q44
       have q555 := @RankCircuits.Cash.Proof.right1 ℝ _ q527 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q279) q280 RankCircuits.Cash.Proof.z q527 q312 (@RankCircuits.Cash.Proof.azr ℝ q10 q527)
       have q556 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q554 q555 (@RankCircuits.Cash.Proof.azl ℝ q10 q527)
       have q557 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q551 q556 (@RankCircuits.Cash.Proof.aj ℝ q10 q550 q527)
       have q560 := fun (q1 : ¬q6 ≤ q8) => have q512 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q511 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q517 := (RankCircuits.Cash.L.posScaleD _ _ _ 1 q224 q516
         (RankCircuits.Cash.L.packD _ _ q512) :); have q521 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q98 q520 q517 :); have q523 := (fun (q502 : RankCircuits.Cash.L.D q503 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q283 q324
         (@RankCircuits.Cash.Proof.left1 ℝ _ q275 _ q321 _ q275 q364 (@RankCircuits.Cash.Proof.azr ℝ _ q275)) q504 _ _ _ _ q505 (RankCircuits.Cash.L.refute _ _ q508) q521 q502 rfl :);
         have q524 := (@RankCircuits.Cash.L.unpackD ℝ q10 q503 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q523) :); have q525 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q501 q524
         (@RankCircuits.Cash.Proof.left0 ℝ _ q15 _ q503 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q15 q503) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q541 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q525 q540
         (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q529 _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ q528 _ _ _ q497 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
         have q542 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q489 q541 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q15 q503 _ _ _
         (@RankCircuits.Cash.Proof.aj ℝ _ _ q503) (@RankCircuits.Cash.Proof.aj ℝ _ q15 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
         have q558 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q419 q542 q557 :); have q559 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q59 q558
         (@RankCircuits.Cash.Proof.both ℝ _ q15 _ q550 q527 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q14 _ _ (@Eq.refl Bool true)) q530 q44) :); (RankCircuits.Cash.Proof.hfalse q559 :)
       exact Classical.byContradiction q560)
    | .win j => (t.demand j).src_le
    | .nil a => a.property
  rate_nn := m.rate_nn
  cost_nn := m.cost_nn
  rate_le := m.rate_le
  cost_le := m.cost_le
  zero a h := by
    let b := t.adjust .one a
    let u : t.Stub := ⟨b.code, by rw [Shape.vol_code]; exact h⟩
    exact ⟨.nil u, ⟨b.codeIso.symm⟩,m.nil u⟩
  src_le h := by cases h with
    | award j => exact (t.demand j).src_le
    | pad a h => exact h
  noise_le h := by cases h with
    | award j => exact (t.demand j).noise_le
    | pad => exact Nat.zero_le _
  S_le h := by cases h with
    | award j => exact m.score_le j
    | pad => simp
