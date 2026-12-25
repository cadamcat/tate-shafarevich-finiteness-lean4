-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Proceeds
public import OAI.NumberTheory.EllipticRank.Inv.Execute.File
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Hold

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Wallet.Sound
variable {w : P.Wallet} (hw : Sound E w)
include hw

open scoped BigOperators

/-- Fair coin: padding ask equals half full entropy. -/
theorem ask_pad {α} (b : Bundle P.W α) (h : w.Has b.slots) :
    2 * (Coupon.pad P.C P.roll α).ask P.supply w.q b = w.q.full b := by
  let c := P.supply.ctx (Bundle.nil P.C).ctx
  have has : w.Has (b.slots.prod c.toSlotList) := h.fresh _
  suffices e : (Coupon.pad P.C P.roll α).ask P.supply w.q b =
      𝔼 t, if P.roll.bit t then w.q.full b else 0 by
    rw [e,P.roll.fair (fun f => if f then w.q.full b else 0)]
    simp
  refine Finset.expect_congr rfl (fun t _ => ?_)
  change w.q.ent (b.ctx.prod c)
    (fun u j => ((if P.roll.bit t then LinearMap.fst _ _ _ else 0) :
      (α.prod (.empty _)).Hom α) (u.1 j,u.2 j)) = _
  split
  · exact (hw.cold_same (Block.Same.tap_fst (c := b.ctx) 1 id c)).trans (hw.noop _ _ _ has)
  · exact (hw.cold_same (Block.Same.tap_noop (c := b.ctx.prod c)
      1 (fun _ => (0 : α.Label)) (fun _ _ => rfl))).trans
        ((hw.core _ has).zero none)

theorem face_pad {α} (b : Bundle P.W α) (h : w.Has b.slots) :
    -(2 * P.s.L * we b) ≤ w.face (.pad P.C P.roll α) b := by
  unfold Wallet.face
  rw [show (Coupon.pad P.C P.roll α).S = 0 from rfl]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := P.s.L
   let q4 := wr b
   let q5 := we b
   let q6 := Coupon.ask (Coupon.pad P.C P.roll α) (supply P) w.q b
   let q7 := 1 + Scale.disc P.s
   let q8 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q9 := @RankCircuits.Cash.Proof.azl ℝ q8 RankCircuits.Cash.Proof.z
   have q10 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q8) q9
   let q11 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   have q12 := @RankCircuits.Cash.Proof.azr ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
   have q13 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) q10 q12
   have q14 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q13 (@we_nn P α b)
   have q15 := Grains.Proof.pos (⟨2, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q11) rfl
   have q17 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q14 q15 q16
   let q18 := Db.full w.q b - wr b
   have q19 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (Db.full w.q b)
   let q20 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q4) q21
   have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q19 q22 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (Db.full w.q b) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q26 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q24 q25 q9
   have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 (|q18|)) (RankCircuits.Cash.Proof.normNeg _ _ _ q23 q26) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q28 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q8 q18)
   have q29 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q27 (And.left q28)
   let q30 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
   have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q30) (@Eq.refl Bool true)
   have q32 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q8 2) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6) q31
   have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q30 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q19 (RankCircuits.Cash.Proof.normNeg _ _ _ q32 q33) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q35 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q34 (ask_pad hw _ h)
   have q36 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q29 q35 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
   have q37 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q38 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q37
   have q39 := Grains.Proof.lower _ _ _ q38 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q40 := Grains.Proof.pre_pos _ 1 _ q39 Grains.Proof.eps_pos
   let q41 := RankCircuits.Cash.Proof.pre |q18| 1 RankCircuits.Cash.Proof.eps
   let q42 : ℝ := Nat.cast P.s.l
   have q43 := RankCircuits.Cash.Proof.preR q42 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q41)
   have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 (@Eq.refl Bool true)
   have q45 := @RankCircuits.Cash.Proof.preR ℝ _ q42 q30 RankCircuits.Cash.Proof.eps q30 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q30)
   have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q45 (@Eq.refl Bool true)
   let q47 := RankCircuits.Cash.Proof.pre q42 1 q41
   let q48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47
   let q49 := RankCircuits.Cash.Proof.pre q42 1 q30
   let q50 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q49
   have q51 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q44 q46 (@RankCircuits.Cash.Proof.ajs ℝ q8 q48 q50)
   have q52 := RankCircuits.Cash.Proof.preR q42 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q20)
   have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 rfl
   let q54 := RankCircuits.Cash.Proof.pre q42 1 q20
   have q55 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q54) (RankCircuits.Cash.Proof.node q50 q48)
   have q56 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q53 q51 q55
   have q57 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q36 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) q56
   have q58 := Grains.Proof.lower _ _ _ q39 (@Grains.Proof.head q42 q3 32 _ (@Grains.Proof.tail _ q42 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q59 := Grains.Proof.pre_pos _ 1 _ q58 Grains.Proof.eps_pos
   have q60 := @RankCircuits.Cash.Proof.epsL ℝ q8 (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps)
   have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q60 rfl
   have q62 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q8 2) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q3) q61
   have q63 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q11)
   have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q63 rfl
   have q65 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q62 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) q64
   let q66 := RankCircuits.Cash.Proof.pre q3 1 q11
   have q67 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q66 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q63 rfl
   have q69 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q20)
   have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
   let q71 := RankCircuits.Cash.Proof.pre q3 1 q20
   let q72 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66
   have q73 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71) q72
   have q74 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q70 q68 q73
   have q75 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q76 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) q75
   have q77 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
   have q78 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q4) q76 q77
   have q79 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q3) q78 q74
   have q80 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q8 2) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q3) q61
   have q81 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q30)
   have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q81 rfl
   have q83 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q80 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6) q82
   let q84 := RankCircuits.Cash.Proof.pre q3 1 q30
   have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q84 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q86 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q79 (RankCircuits.Cash.Proof.normNeg _ _ _ q83 q85) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q72 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q72))
   have q87 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q86 q10 (@RankCircuits.Cash.Proof.azr ℝ _ _)
   let q88 := RankCircuits.Cash.Proof.pre q7⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q89 := RankCircuits.Cash.Proof.preL q6 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q88)
   have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 1 q89) (@Eq.refl Bool true)
   have q91 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q88)
   have q92 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q20 q88 (RankCircuits.Cash.Proof.pre q4 1 q88) 1 q91
   have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 (@Eq.refl Bool true)
   let q94 := RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q6 1 q88)
   let q95 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q94
   let q96 := RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q4 1 q88)
   let q97 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q96
   have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q90 q93 (@RankCircuits.Cash.Proof.aj ℝ q8 q95 q97)
   have q99 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q88)
   have q100 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q11 q88 (RankCircuits.Cash.Proof.pre q5 1 q88) 1 q99
   have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q100 (@Eq.refl Bool true)
   let q102 := RankCircuits.Cash.Proof.node q95 q97
   let q103 := RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q5 1 q88)
   let q104 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q103
   have q105 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q98 q101 (@RankCircuits.Cash.Proof.aj ℝ q8 q102 q104)
   have q106 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q87 (@RankCircuits.Cash.Proof.normAtom ℝ q8 (q7⁻¹)) q105
   have q107 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q7) q106
   have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q94 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q110 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q111 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q94
   let q112 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q96
   have q113 := @RankCircuits.Cash.Proof.both ℝ _ q95 q97 q111 q112 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q109 q110 q9
   have q114 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q113 q108 q9
   have q115 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q65 q67) (RankCircuits.Cash.Proof.normNeg _ _ _ q107 q114) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q118 := q42⁻¹
   let q119 := RankCircuits.Cash.Proof.pre q118 1 RankCircuits.Cash.Proof.eps
   let q120 := RankCircuits.Cash.Proof.pre q42 1 RankCircuits.Cash.Proof.eps
   have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q120) rfl
   have q122 := RankCircuits.Cash.Proof.preR q42 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q119)
   have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q122 rfl
   let q124 := RankCircuits.Cash.Proof.pre q42 1 q119
   have q125 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q120) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q124)
   have q126 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q121 q123 q125
   have q128 := RankCircuits.Cash.Proof.preL q42 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q119)
   have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q128 rfl
   let q130 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q124
   have q131 := @RankCircuits.Cash.Proof.ajs ℝ q8 q130 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q132 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q42) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q118) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) q129 q131
   have q133 := @RankCircuits.Cash.Proof.epsL ℝ q8 RankCircuits.Cash.Proof.eps
   have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q133 rfl
   have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q124) (@Eq.refl Bool true)
   have q136 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q130
   have q137 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q130 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q130 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q130) q134 q135 q136
   have q139 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q140 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q139 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q141 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q120 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q143 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q141 q142 q9
   have q145 := fun (q117 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q119))) =>
     have q127 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q117 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) q126 :); have q138 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q127
     (RankCircuits.Cash.Proof.heqMul _ _ _ q132 q137) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q130 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q124 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q144 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q138 q140 q143 :); (RankCircuits.Cash.Proof.hfalse q144 :)
   have q146 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q147 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q119 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q148 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q146 q147 q9
   have q149 := @RankCircuits.Cash.Proof.preR ℝ _ q118 q88 RankCircuits.Cash.Proof.eps q88 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q88)
   let q150 := RankCircuits.Cash.Proof.pre q118 1 q88
   have q151 := @RankCircuits.Cash.Proof.preL ℝ _ q6 q88 q119 q150 1 q149
   have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 1 q151) rfl
   have q153 := @RankCircuits.Cash.Proof.preL ℝ _ q3 (RankCircuits.Cash.Proof.pre q4 1 q88) q119 (RankCircuits.Cash.Proof.pre q4 1 q150) 1 (RankCircuits.Cash.Proof.preL q4 _ _ _ 1 q149)
   have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q153 (@Eq.refl Bool true)
   let q155 := RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q6 1 q150)
   let q156 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q155
   let q157 := RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q4 1 q150)
   let q158 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q157
   have q159 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q152 q154 (@RankCircuits.Cash.Proof.ajs ℝ q8 q156 q158)
   have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q94) (@Eq.refl Bool true)
   have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q96) (@Eq.refl Bool true)
   have q162 := @RankCircuits.Cash.Proof.mulL ℝ _ q111 q112 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q111 q112 (RankCircuits.Cash.Proof.node q111 q112) q160 q161 (@RankCircuits.Cash.Proof.aj ℝ q8 q111 q112)
   have q163 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q111 q112) (RankCircuits.Cash.Proof.node q158 q156)
   have q164 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q162 q159 q163
   have q165 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q119)
   have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 1 q165) (@Eq.refl Bool true)
   have q167 := @RankCircuits.Cash.Proof.preL ℝ _ q3 (RankCircuits.Cash.Proof.pre q5 1 q88) q119 (RankCircuits.Cash.Proof.pre q5 1 q150) 1 (RankCircuits.Cash.Proof.preL q5 _ _ _ 1 q149)
   have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q167 (@Eq.refl Bool true)
   let q169 := RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q5 1 q119)
   let q170 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q169
   let q171 := RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q5 1 q150)
   let q172 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q171
   have q173 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q166 q168 (@RankCircuits.Cash.Proof.aj ℝ q8 q170 q172)
   have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q66) (@Eq.refl Bool true)
   have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q103) (@Eq.refl Bool true)
   let q176 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q66
   let q177 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q103
   have q178 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q174 q175 (@RankCircuits.Cash.Proof.aj ℝ q8 q176 q177)
   have q179 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.node q176 q177) (RankCircuits.Cash.Proof.node q170 q172)
   have q180 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q178 q173 q179
   let q181 := RankCircuits.Cash.Proof.node q170 q112
   have q182 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q112 q170) (@RankCircuits.Cash.Proof.aj ℝ q8 q111 q181)
   let q183 := RankCircuits.Cash.Proof.node q111 q181
   have q184 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q182 (@RankCircuits.Cash.Proof.aj ℝ q8 q183 q172)
   let q185 := RankCircuits.Cash.Proof.node q158 q177
   have q186 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q158 q177) (@RankCircuits.Cash.Proof.aj ℝ q8 q185 q156)
   let q187 := RankCircuits.Cash.Proof.node q185 q156
   have q188 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q186 (@RankCircuits.Cash.Proof.aj ℝ q8 q176 q187)
   have q189 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q183 q172) (RankCircuits.Cash.Proof.node q176 q187)
   have q190 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q184 q188 q189
   have q191 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q164 q180 q190
   have q193 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q8) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q118) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q88) rfl
   have q195 := RankCircuits.Cash.Proof.preL q118 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q88)
   have q196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q195 (@Eq.refl Bool true)
   let q197 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q88
   let q198 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q150
   have q199 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q194 q196 (@RankCircuits.Cash.Proof.aj ℝ q8 q197 q198)
   have q200 := @RankCircuits.Cash.Proof.ajs ℝ q8 q197 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q201 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q197) q198
   have q202 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q200 q201
   have q203 := Grains.Proof.invert _ _ _ _ _ q193 (@RankCircuits.Cash.Proof.normAtom ℝ q8 (q7⁻¹)) (Grains.Proof.of_neg_false _ _ q148 q145) q199 q202
   have q204 := RankCircuits.Cash.Proof.preR q6 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q88)
   have q205 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q88 q30 (RankCircuits.Cash.Proof.pre q6 1 q88) 1 q204
   have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q205 (@Eq.refl Bool true)
   have q207 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q88)
   have q208 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q88 q20 (RankCircuits.Cash.Proof.pre q4 1 q88) 1 q207
   have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q208 (@Eq.refl Bool true)
   have q210 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q84) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71) q197 q95 q97 q102 q206 q209 (@RankCircuits.Cash.Proof.aj ℝ q8 q95 q97)
   have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q84) (@Eq.refl Bool true)
   have q212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q71) (@Eq.refl Bool true)
   let q213 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q84
   let q214 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q71
   have q215 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q211 q212 (@RankCircuits.Cash.Proof.aj ℝ q8 q213 q214)
   let q216 := RankCircuits.Cash.Proof.node q213 q214
   have q217 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q215 q210 (@RankCircuits.Cash.Proof.ajs ℝ q8 q216 q102)
   have q218 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q66) (@Eq.refl Bool true)
   have q219 := RankCircuits.Cash.Proof.preR q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q88)
   have q220 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q88 q11 (RankCircuits.Cash.Proof.pre q5 1 q88) 1 q219
   have q221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q220 (@Eq.refl Bool true)
   let q222 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q66
   have q223 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q218 q221 (@RankCircuits.Cash.Proof.aj ℝ q8 q222 q104)
   have q224 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q217 q223 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q225 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q150 RankCircuits.Cash.Proof.eps q150 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q150)
   have q226 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q150 q30 (RankCircuits.Cash.Proof.pre q6 1 q150) 1 q225
   have q227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q226 (@Eq.refl Bool true)
   have q228 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q150)
   have q229 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q150 q20 (RankCircuits.Cash.Proof.pre q4 1 q150) 1 q228
   have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q229 (@Eq.refl Bool true)
   let q231 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q155
   let q232 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q157
   have q233 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q227 q230 (@RankCircuits.Cash.Proof.ajs ℝ q8 q231 q232)
   have q234 := RankCircuits.Cash.Proof.preR q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q150)
   have q235 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q150 q11 (RankCircuits.Cash.Proof.pre q5 1 q150) 1 q234
   have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q235 (@Eq.refl Bool true)
   let q237 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q171
   have q238 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.node q232 q231) q237
   have q239 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q233 q236 q238
   let q240 := RankCircuits.Cash.Proof.node q237 q213
   have q241 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q213 q237) (@RankCircuits.Cash.Proof.aj ℝ q8 q240 q214)
   let q242 := RankCircuits.Cash.Proof.node q240 q214
   have q243 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q241 (@RankCircuits.Cash.Proof.aj ℝ q8 q102 q242)
   let q244 := RankCircuits.Cash.Proof.node q232 q104
   have q245 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q104 q232) (@RankCircuits.Cash.Proof.aj ℝ q8 q244 q231)
   let q246 := RankCircuits.Cash.Proof.node q244 q231
   have q247 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q245 (@RankCircuits.Cash.Proof.aj ℝ q8 q222 q246)
   have q248 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q102 q242) (RankCircuits.Cash.Proof.node q222 q246)
   have q249 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q243 q247 q248
   have q250 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q224 q239 q249
   have q251 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q94 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q252 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q96 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q253 := @RankCircuits.Cash.Proof.left1 ℝ _ q170 q112 q97 RankCircuits.Cash.Proof.z q170 q252 (@RankCircuits.Cash.Proof.azr ℝ q8 q170)
   have q254 := @RankCircuits.Cash.Proof.both ℝ _ q111 q181 q95 q97 RankCircuits.Cash.Proof.z q170 q170 q251 q253 (@RankCircuits.Cash.Proof.azl ℝ q8 q170)
   have q255 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q171 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q256 := @RankCircuits.Cash.Proof.right0 ℝ _ q237 q213 q172 RankCircuits.Cash.Proof.z q213 q255 (@RankCircuits.Cash.Proof.azl ℝ q8 q213)
   have q257 := @RankCircuits.Cash.Proof.right0 ℝ _ q240 q214 q172 q213 q216 q256 (@RankCircuits.Cash.Proof.aj ℝ q8 q213 q214)
   have q258 := @RankCircuits.Cash.Proof.both ℝ _ q183 q172 q102 q242 q170 q216 (RankCircuits.Cash.Proof.node q170 q216) q254 q257 (@RankCircuits.Cash.Proof.aj ℝ q8 q170 q216)
   have q259 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q66 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q260 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q157 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q261 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q262 := @RankCircuits.Cash.Proof.both ℝ _ q158 q177 q232 q104 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q260 q261 q9
   have q263 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q155 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q264 := @RankCircuits.Cash.Proof.both ℝ _ q185 q156 q244 q231 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q262 q263 q9
   have q265 := @RankCircuits.Cash.Proof.both ℝ _ q176 q187 q222 q246 q72 RankCircuits.Cash.Proof.z q72 q259 q264 (@RankCircuits.Cash.Proof.azr ℝ q8 q72)
   have q266 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q258 q265 (@RankCircuits.Cash.Proof.aj ℝ _ _ q72)
   have q268 := @RankCircuits.Cash.Proof.preR ℝ _ q42 q84 RankCircuits.Cash.Proof.eps q84 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q84)
   have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q268 (@Eq.refl Bool true)
   have q270 := @RankCircuits.Cash.Proof.preR ℝ _ q42 q71 RankCircuits.Cash.Proof.eps q71 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q71)
   have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q270 (@Eq.refl Bool true)
   let q272 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q42 1 q84)
   let q273 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q42 1 q71)
   have q274 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q269 q271 (@RankCircuits.Cash.Proof.aj ℝ q8 q272 q273)
   have q275 := @RankCircuits.Cash.Proof.preR ℝ _ q42 q169 RankCircuits.Cash.Proof.eps q169 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q169)
   have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q275 (@Eq.refl Bool true)
   let q277 := RankCircuits.Cash.Proof.pre q42 1 q169
   let q278 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q277
   let q279 := RankCircuits.Cash.Proof.node q272 q273
   have q280 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q276 q274 (@RankCircuits.Cash.Proof.ajs ℝ q8 q278 q279)
   have q281 := RankCircuits.Cash.Proof.preR q42 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q66)
   have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q281 rfl
   let q283 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q42 1 q66)
   have q284 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q279 q278) q283
   have q285 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q280 q282 q284
   have q287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q66) rfl
   have q288 := RankCircuits.Cash.Proof.preR q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q119)
   have q289 := RankCircuits.Cash.Proof.preL q42 _ _ _ 1 (RankCircuits.Cash.Proof.preR q3 _ _ _ 1 q288)
   have q290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q289 (@Eq.refl Bool true)
   have q291 := @RankCircuits.Cash.Proof.ajs ℝ q8 q176 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q277)
   have q292 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q287 q290 q291
   have q294 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q42 _ _ _ 1 q69) rfl
   have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR q42 _ _ _ 1 q81) rfl
   have q296 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q294 q295 (@RankCircuits.Cash.Proof.ajs ℝ q8 q273 q272)
   have q297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q63 rfl
   have q298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q42 _ _ _ 1 q63) rfl
   have q299 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q297 q298 (@RankCircuits.Cash.Proof.aj ℝ q8 q176 q283)
   have q300 := @RankCircuits.Cash.Proof.aj ℝ q8 q279 (RankCircuits.Cash.Proof.node q176 q283)
   have q301 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q296 q299 q300
   have q303 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q304 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q49 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q305 := @RankCircuits.Cash.Proof.left0 ℝ _ q50 q48 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q49) RankCircuits.Cash.Proof.z q48 q304 (@RankCircuits.Cash.Proof.azl ℝ q8 q48)
   have q306 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q303 q305 (@RankCircuits.Cash.Proof.azl ℝ q8 q48)
   let q307 := RankCircuits.Cash.Proof.pre q42 1 q11
   have q308 := @RankCircuits.Cash.Proof.aj ℝ q8 q48 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q11) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q307))
   have q309 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q306 q308
   have q311 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q312 := @RankCircuits.Cash.Proof.normNeg ℝ _ (|q18|) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q41) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q41) (@RankCircuits.Cash.Proof.normAtom ℝ q8 (|q18|)) q311
   have q313 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
   have q314 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) q312 q313
   have q315 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q314 (full_range hw _ h)
   have q316 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q43 rfl
   have q317 := RankCircuits.Cash.Proof.preR q42 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q11)
   have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q317 rfl
   have q319 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q307)
   have q320 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q316 q318 q319
   have q321 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q315 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) q320
   have q323 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q11 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q325 := fun (q1 : ¬-(2 * q3 * we b) ≤ (q3 * (q4 - q5) - 2 * q3 * q6 - 0) / q7) => have q116 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q115 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q192 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q116 (Grains.Proof.of_neg_false _ _ q148 q145) q191 :); have q267 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q192
     (RankCircuits.Cash.Proof.heqMul _ _ _ q203 q250) q266 :); have q286 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q267 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) q285 :);
     have q293 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q286 (RankCircuits.Cash.Proof.heqMul _ _ _ q132 q292) (@RankCircuits.Cash.Proof.both ℝ _ _ q283 _ q176 q279 _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q279 q278 _ _ q279 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q277 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q279)) (@RankCircuits.Cash.Proof.ajs ℝ _ q283 q176)
     (@RankCircuits.Cash.Proof.aj ℝ _ q279 _)) :); have q302 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q59 rfl) q293 q301 :);
     have q310 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q57 q302 q309 :); have q322 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q310 q321
     (@RankCircuits.Cash.Proof.both ℝ _ q48 _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q47 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q307 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q324 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q17 q322 q323 :);
     (RankCircuits.Cash.Proof.hfalse q324 :)
   exact Classical.byContradiction q325)

end Wallet.Sound

namespace Bill

variable {w : P.Wallet} (hw : Sound E w) (b : P.Bill)

/-- Change target but keep coupons. -/
@[implicit_reducible] def on (b : P.Bill) (a : Bundle P.W b.ticket.src) : P.Bill :=
  {b with target := a}

include hw in
/-- Replacing target loses at most weighted discrepancy in claim,
by ask substitution and the discount built into claims. -/
theorem recover (a : Bundle P.W b.ticket.src)
    (h : w.Has (a.slots.prod b.target.slots)) {i : ℕ} (hi : i ≤ P.s.l^2) :
    b.claim w ≤ (b.on a).claim w + P.weight i * w.delta a b.target := by
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (weight_low hi) (hw.delta_nn a _ h)))
  rw [claim,claim]
  change _ ≤ (P.s.L * (wr a - we a) -
    2 * P.s.L * b.ticket.ask P.supply w.q a - b.ticket.S - b.fee) / _ + _
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := P.s.L
   let q3 := b.target
   let q4 := Coupon.ask (ticket b) (supply P) w.q q3
   let q5 := (ticket b).S
   let q6 := 1 + Scale.disc P.s
   let q7 := we a
   have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q9 := Coupon.ask (ticket b) (supply P) w.q a
   let q10 := (q2 * (wr a - q7) - 2 * q2 * q9 - q5 - fee b) / q6 + q2 / q6 * delta w a q3
   let q11 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q12 := @RankCircuits.Cash.Proof.azl ℝ q11 RankCircuits.Cash.Proof.z
   have q13 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q11) q12
   let q14 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
   have q15 := @RankCircuits.Cash.Proof.azr ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14)
   have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q7) q13 q15
   have q17 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q16 (@we_nn P ((ticket b).src) a)
   have q18 := Grains.Proof.pos (⟨9, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9, 0, 0⟩) (⟨9, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q14) rfl
   have q20 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q17 q18 q19
   let q21 := RankCircuits.Cash.Proof.pre (we q3) 1 RankCircuits.Cash.Proof.eps
   have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9, 0, 0⟩) (⟨9, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q21) rfl
   have q23 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q13 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@we_nn P
     ((Coupon.pi b.coupons.slot).src) q3)
   have q24 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q23 q18 q22
   have q25 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q26 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q25
   have q27 := Grains.Proof.lower _ _ _ q26 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q28 := Grains.Proof.lower _ _ _ q27 (@Grains.Proof.head _ q2 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q29 := Grains.Proof.pre_pos _ 1 _ q28 Grains.Proof.eps_pos
   have q30 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q21)
   have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q30 rfl
   let q32 := RankCircuits.Cash.Proof.pre (wr q3) 1 RankCircuits.Cash.Proof.eps
   have q33 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q32)
   have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
   let q35 := RankCircuits.Cash.Proof.pre q2 1 q21
   let q36 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35
   let q37 := RankCircuits.Cash.Proof.pre q2 1 q32
   let q38 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q37
   have q39 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q31 q34 (@RankCircuits.Cash.Proof.aj ℝ q11 q36 q38)
   have q40 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2) (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q21 _ _ rfl)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q39
   have q41 := @RankCircuits.Cash.Proof.epsL ℝ q11 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
   have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q41 rfl
   have q43 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q11 2) (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2) q42
   let q44 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q45 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q44)
   have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q45 (@Eq.refl Bool true)
   have q47 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q43 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q4) q46
   let q48 := RankCircuits.Cash.Proof.pre q2 1 q44
   have q49 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q48 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q50 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q40 (RankCircuits.Cash.Proof.normNeg _ _ _ q47 q49) (@RankCircuits.Cash.Proof.left0 ℝ _ q36 q38 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q36 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q38))
   let q51 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q53 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q5) q52
   have q54 := @RankCircuits.Cash.Proof.ajs ℝ q11 q38 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51)
   let q55 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q48
   have q56 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q55 q36) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51) q38)
   have q57 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q50 q53 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q54 q56)
   have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre (fee b) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q59 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 (fee b)) q58
   have q60 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q57 q59 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q55 q36 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q36 _)
     (@RankCircuits.Cash.Proof.aj ℝ _ q55 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q61 := q6⁻¹
   have q62 := @RankCircuits.Cash.Proof.preR ℝ _ q61 q44 RankCircuits.Cash.Proof.eps q44 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q44)
   let q63 := RankCircuits.Cash.Proof.pre q61 1 RankCircuits.Cash.Proof.eps
   let q64 := RankCircuits.Cash.Proof.pre q61 1 q44
   have q65 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q44 q63 q64 1 q62
   have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q65 (@Eq.refl Bool true)
   have q67 := RankCircuits.Cash.Proof.preR q61 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q21)
   have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q67) (@Eq.refl Bool true)
   have q69 := @RankCircuits.Cash.Proof.preL ℝ _ (fee b) RankCircuits.Cash.Proof.eps q63 q63 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q63)
   have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q69 (@Eq.refl Bool true)
   let q71 := RankCircuits.Cash.Proof.pre q61 1 q21
   let q72 := RankCircuits.Cash.Proof.pre q2 1 q71
   let q73 := RankCircuits.Cash.Proof.pre (fee b) 1 q63
   let q74 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q73
   have q75 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q72) q74
   have q76 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q68 q70 q75
   have q77 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q66 q76 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q78 := RankCircuits.Cash.Proof.preR q61 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q32)
   have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q78) (@Eq.refl Bool true)
   have q80 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q63)
   have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q80 (@Eq.refl Bool true)
   let q82 := RankCircuits.Cash.Proof.pre q5 1 q63
   let q83 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q82
   let q84 := RankCircuits.Cash.Proof.pre q61 1 q32
   let q85 := RankCircuits.Cash.Proof.pre q2 1 q84
   have q86 := @RankCircuits.Cash.Proof.ajs ℝ q11 q83 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q85)
   have q87 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q81 q79 q86
   have q88 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q77 q87 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q89 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q60 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q61) q88
   have q90 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q6) q89
   let q91 := RankCircuits.Cash.Proof.pre (wr a) 1 RankCircuits.Cash.Proof.eps
   have q92 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q91)
   have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
   have q94 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q14)
   have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q94 rfl
   let q96 := RankCircuits.Cash.Proof.pre q2 1 q14
   have q97 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q91)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q96)
   have q98 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q93 q95 q97
   have q99 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q100 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q7) q99
   have q101 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q91) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
   have q102 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 (wr a)) q100 q101
   have q103 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2) q102 q98
   have q104 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q11 2) (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2) q42
   let q105 := RankCircuits.Cash.Proof.pre q9 1 RankCircuits.Cash.Proof.eps
   have q106 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q105)
   have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q106 (@Eq.refl Bool true)
   have q108 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q104 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q9) q107
   let q109 := RankCircuits.Cash.Proof.pre q2 1 q105
   have q110 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q109 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q111 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q103 (RankCircuits.Cash.Proof.normNeg _ _ _ q108 q110) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q112 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q111 q53 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q113 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q112 q59 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q114 := RankCircuits.Cash.Proof.preL (wr a) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q63)
   have q115 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q91 q63 (RankCircuits.Cash.Proof.pre (wr a) 1 q63) 1 q114
   have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q115 (@Eq.refl Bool true)
   let q117 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre (wr a) 1 q63)
   let q118 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q117
   have q119 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q70 q116 (@RankCircuits.Cash.Proof.aj ℝ q11 q74 q118)
   have q120 := RankCircuits.Cash.Proof.preL q9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q63)
   have q121 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q105 q63 (RankCircuits.Cash.Proof.pre q9 1 q63) 1 q120
   have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q121 (@Eq.refl Bool true)
   let q123 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 1 q63)
   let q124 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q123
   have q125 := @RankCircuits.Cash.Proof.aj ℝ q11 q124 (RankCircuits.Cash.Proof.node q74 q118)
   have q126 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q122 q119 q125
   have q127 := RankCircuits.Cash.Proof.preL q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q63)
   have q128 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q14 q63 (RankCircuits.Cash.Proof.pre q7 1 q63) 1 q127
   have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q128 (@Eq.refl Bool true)
   let q130 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q7 1 q63)
   have q131 := @RankCircuits.Cash.Proof.ajs ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q130) q83
   have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q129 q81 q131
   have q133 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q126 q132 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q134 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q113 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q61) q133
   have q135 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q6) q134
   have q136 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q63)
   have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q136 rfl
   have q138 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q11 q61) q137
   have q139 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q11 q2 q6) q138
   have q140 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q91 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q141 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 (wr a)) q140
   have q142 := @RankCircuits.Cash.Proof.normAtom ℝ q11 (Db.diff w.q a q3)
   let q143 := RankCircuits.Cash.Proof.pre (Db.diff w.q a q3) 1 RankCircuits.Cash.Proof.eps
   have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q143) (@Eq.refl Bool true)
   have q145 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q11 2) q142 q144
   let q146 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q143
   let q147 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q91
   have q148 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q145 q141 (@RankCircuits.Cash.Proof.ajs ℝ q11 q146 q147)
   have q149 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q150 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 (wr q3)) q149
   let q151 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32
   let q152 := RankCircuits.Cash.Proof.node q146 q151
   have q153 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q11 q146 q151) (@RankCircuits.Cash.Proof.aj ℝ q11 q147 q152)
   have q154 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q148 q150 q153
   have q155 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q7) (@RankCircuits.Cash.Proof.normAtom ℝ q11 (we q3)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q21) rfl
   have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q14) rfl
   have q158 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q156 q157 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q159 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q11 10) q155 q158
   have q160 := @RankCircuits.Cash.Proof.ajs ℝ q11 q152 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q14)
   let q161 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q21
   have q162 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q147 q161) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q14) q152)
   have q163 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q11 q147 q161) q160 q162
   have q164 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q154 q159 q163
   have q165 := @RankCircuits.Cash.Proof.preR ℝ _ (wr a) q63 RankCircuits.Cash.Proof.eps q63 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q63)
   have q166 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q63 q91 (RankCircuits.Cash.Proof.pre (wr a) 1 q63) 1 q165
   have q167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q166 (@Eq.refl Bool true)
   have q168 := RankCircuits.Cash.Proof.preL q61 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q21)
   have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q168) (@Eq.refl Bool true)
   let q170 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q72
   have q171 := @RankCircuits.Cash.Proof.ajs ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q117) q170
   have q172 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q167 q169 q171
   have q173 := RankCircuits.Cash.Proof.preL q61 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q143)
   let q174 := RankCircuits.Cash.Proof.pre q61 1 q143
   have q175 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q63 q143 q174 1 q173
   have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q175 (@Eq.refl Bool true)
   have q177 := RankCircuits.Cash.Proof.preL q61 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q32)
   have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q177) (@Eq.refl Bool true)
   let q179 := RankCircuits.Cash.Proof.pre q2 1 q174
   let q180 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q179
   let q181 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q85
   have q182 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q176 q178 (@RankCircuits.Cash.Proof.aj ℝ q11 q180 q181)
   have q183 := RankCircuits.Cash.Proof.preR q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q63)
   have q184 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q63 q14 (RankCircuits.Cash.Proof.pre q7 1 q63) 1 q183
   have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q184 (@Eq.refl Bool true)
   let q186 := RankCircuits.Cash.Proof.node q180 q181
   have q187 := @RankCircuits.Cash.Proof.ajs ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q130) q186
   have q188 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q185 q182 q187
   have q189 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q172 q188 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q190 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q139 q164 q189
   have q191 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q117 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q192 := @RankCircuits.Cash.Proof.left1 ℝ _ q74 q118 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q117) RankCircuits.Cash.Proof.z q74 q191 (@RankCircuits.Cash.Proof.azr ℝ q11 q74)
   let q193 := RankCircuits.Cash.Proof.node q170 q124
   have q194 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q11 q124 q170) q192 (@RankCircuits.Cash.Proof.aj ℝ q11 q193 q74)
   have q195 := @RankCircuits.Cash.Proof.aLeaf ℝ q11 q130 (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨9, 0, 0⟩) rfl
   let q196 := RankCircuits.Cash.Proof.node q186 q83
   let q197 := RankCircuits.Cash.Proof.leaf ⟨9, 0, 0⟩ q130
   have q198 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q11 q83 q186) q195 (@RankCircuits.Cash.Proof.aj ℝ q11 q196 q197)
   have q199 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q193 q74) (RankCircuits.Cash.Proof.node q196 q197)
   have q200 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q194 q198 q199
   have q201 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q135 q190 q200
   have q202 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q130 (⟨9, 0, 0⟩) (⟨0, 9, 0⟩) rfl
   have q203 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q204 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q179 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q205 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q206 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q179
   have q207 := @RankCircuits.Cash.Proof.both ℝ _ q180 q181 q206 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q85) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q204 q205 q12
   have q208 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q207 q203 q12
   have q209 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q208 q202 q12
   have q210 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q211 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q72 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q212 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q123 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q213 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q123
   have q214 := @RankCircuits.Cash.Proof.both ℝ _ q170 q124 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q72) q213 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q211 q212 q12
   have q215 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q214 q210 q12
   have q216 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q215 q209 q12
   have q217 := RankCircuits.Cash.Proof.normNeg q10 _ _ q201 q216
   have q218 := @RankCircuits.Cash.Proof.aLeaf ℝ q11 q72 (⟨0, 1, 0⟩) (⟨0, 10, 0⟩) (⟨0, 11, 0⟩) rfl
   let q219 := RankCircuits.Cash.Proof.leaf ⟨0, 11, 0⟩ q72
   have q220 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q218 (@RankCircuits.Cash.Proof.aj ℝ q11 q219 q213)
   let q221 := RankCircuits.Cash.Proof.node q219 q213
   have q222 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q220 q210 (@RankCircuits.Cash.Proof.azr ℝ q11 q221)
   let q223 := RankCircuits.Cash.Proof.pre q2 1 q64
   let q224 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q223
   have q225 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q222 (@RankCircuits.Cash.Proof.aj ℝ q11 q221 q224)
   have q226 := @RankCircuits.Cash.Proof.aLeaf ℝ q11 q85 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q227 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q85
   have q228 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q226 (@RankCircuits.Cash.Proof.aj ℝ q11 q206 q227)
   let q229 := RankCircuits.Cash.Proof.node q206 q227
   have q230 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q228 q203 (@RankCircuits.Cash.Proof.azr ℝ q11 q229)
   let q231 := RankCircuits.Cash.Proof.leaf ⟨0, 9, 0⟩ q130
   have q232 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q230 (@RankCircuits.Cash.Proof.aj ℝ q11 q229 q231)
   have q233 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q225 q232 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q234 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q90 q217 q233
   let q237 : ℝ := Nat.cast P.s.l
   let q238 := q237⁻¹
   let q239 := RankCircuits.Cash.Proof.pre q238 1 RankCircuits.Cash.Proof.eps
   have q240 := Grains.Proof.pre_pos _ 1 _ q27 Grains.Proof.eps_pos
   let q241 := RankCircuits.Cash.Proof.pre q237 1 RankCircuits.Cash.Proof.eps
   have q242 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q241) rfl
   have q243 := RankCircuits.Cash.Proof.preR q237 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q239)
   have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q243 rfl
   let q245 := RankCircuits.Cash.Proof.pre q237 1 q239
   have q246 := @RankCircuits.Cash.Proof.ajs ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q241) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q245)
   have q247 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q242 q244 q246
   have q249 := RankCircuits.Cash.Proof.preL q237 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q239)
   have q250 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q249 rfl
   let q251 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q245
   have q252 := @RankCircuits.Cash.Proof.ajs ℝ q11 q251 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q253 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q237) (@RankCircuits.Cash.Proof.normAtom ℝ q11 q238) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q240 rfl) q250 q252
   have q254 := @RankCircuits.Cash.Proof.epsL ℝ q11 RankCircuits.Cash.Proof.eps
   have q255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q254 rfl
   have q256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q245) (@Eq.refl Bool true)
   have q257 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q251
   have q258 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q251 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q251 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q251) q255 q256 q257
   have q260 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q261 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q260 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q240 rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q262 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q263 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q241 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q264 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q262 q263 q12
   have q266 := fun (q236 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q239))) =>
     have q248 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q236 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q240 rfl) q247 :); have q259 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q248
     (RankCircuits.Cash.Proof.heqMul _ _ _ q253 q258) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q251 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q251 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q245 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q265 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q259 q261 q264 :);
     (RankCircuits.Cash.Proof.hfalse q265 :)
   have q267 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q268 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q239 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q269 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q267 q268 q12
   have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 11, 0⟩) (⟨1, 0, 0⟩) (⟨0, 11, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q72) (@Eq.refl Bool true)
   have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q123) (@Eq.refl Bool true)
   have q272 := @RankCircuits.Cash.Proof.mulL ℝ _ q219 q213 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q219 q213 q221 q270 q271 (@RankCircuits.Cash.Proof.aj ℝ q11 q219 q213)
   have q273 := @RankCircuits.Cash.Proof.preR ℝ _ q238 q71 RankCircuits.Cash.Proof.eps q71 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q71)
   have q274 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q71 q239 (RankCircuits.Cash.Proof.pre q238 1 q71) 1 q273
   have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 11, 0⟩) (⟨1, 0, 0⟩) (⟨0, 11, 0⟩) q274 (@Eq.refl Bool true)
   have q276 := RankCircuits.Cash.Proof.preR q238 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q63)
   let q277 := RankCircuits.Cash.Proof.pre q238 1 q63
   have q278 := @RankCircuits.Cash.Proof.preL ℝ _ q9 q63 q239 q277 1 q276
   have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q278) (@Eq.refl Bool true)
   have q280 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q275 q279 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q281 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q238 1 q71)
   let q282 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 1 q277)
   have q283 := @RankCircuits.Cash.Proof.aj ℝ q11 q221 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 11, 0⟩ q281) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q282))
   have q284 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q272 q280 q283
   have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q223) (@Eq.refl Bool true)
   have q286 := @RankCircuits.Cash.Proof.preR ℝ _ q238 q64 RankCircuits.Cash.Proof.eps q64 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q64)
   have q287 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q64 q239 (RankCircuits.Cash.Proof.pre q238 1 q64) 1 q286
   have q288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q287 (@Eq.refl Bool true)
   let q289 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q238 1 q64)
   have q290 := @RankCircuits.Cash.Proof.ajs ℝ q11 q224 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q289)
   have q291 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q285 q288 q290
   have q292 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q284 q291 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q179) (@Eq.refl Bool true)
   have q294 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q85) (@Eq.refl Bool true)
   have q295 := @RankCircuits.Cash.Proof.mulL ℝ _ q206 q227 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q206 q227 q229 q293 q294 (@RankCircuits.Cash.Proof.aj ℝ q11 q206 q227)
   have q296 := @RankCircuits.Cash.Proof.preR ℝ _ q238 q174 RankCircuits.Cash.Proof.eps q174 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q174)
   have q297 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q174 q239 (RankCircuits.Cash.Proof.pre q238 1 q174) 1 q296
   have q298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q297 (@Eq.refl Bool true)
   have q299 := @RankCircuits.Cash.Proof.preR ℝ _ q238 q84 RankCircuits.Cash.Proof.eps q84 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q84)
   have q300 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q84 q239 (RankCircuits.Cash.Proof.pre q238 1 q84) 1 q299
   have q301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q300 (@Eq.refl Bool true)
   have q302 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q298 q301 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   let q303 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q238 1 q84)
   let q304 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q238 1 q174)
   have q305 := @RankCircuits.Cash.Proof.ajs ℝ q11 q229 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q303) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q304))
   have q306 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q295 q302 q305
   have q307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 9, 0⟩) (⟨1, 0, 0⟩) (⟨0, 9, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q130) (@Eq.refl Bool true)
   have q308 := @RankCircuits.Cash.Proof.preL ℝ _ q2 (RankCircuits.Cash.Proof.pre q7 1 q63) q239 (RankCircuits.Cash.Proof.pre q7 1 q277) 1 (RankCircuits.Cash.Proof.preL q7 _ _ _ 1 q276)
   have q309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 9, 0⟩) (⟨1, 0, 0⟩) (⟨0, 9, 0⟩) q308 (@Eq.refl Bool true)
   let q310 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q7 1 q277)
   have q311 := @RankCircuits.Cash.Proof.aj ℝ q11 q231 (RankCircuits.Cash.Proof.leaf ⟨0, 9, 0⟩ q310)
   have q312 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q307 q309 q311
   have q313 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q306 q312 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q314 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q292 q313 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q316 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q11) (@RankCircuits.Cash.Proof.normAtom ℝ q11 q238) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q63) rfl
   have q318 := RankCircuits.Cash.Proof.preL q238 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q63)
   have q319 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q318 (@Eq.refl Bool true)
   let q320 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q63
   let q321 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q277
   have q322 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q317 q319 (@RankCircuits.Cash.Proof.ajs ℝ q11 q320 q321)
   have q323 := @RankCircuits.Cash.Proof.ajs ℝ q11 (RankCircuits.Cash.Proof.node q321 q320) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q324 := Grains.Proof.invert _ _ _ _ _ q316 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q61) (Grains.Proof.of_neg_false _ _ q269 q266) q322 q323
   have q325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q48) (@Eq.refl Bool true)
   have q326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨11, 0, 0⟩) (⟨0, 11, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q35) (@Eq.refl Bool true)
   have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q109) (@Eq.refl Bool true)
   let q328 := RankCircuits.Cash.Proof.leaf ⟨0, 11, 0⟩ q35
   let q329 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q109
   have q330 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q326 q327 (@RankCircuits.Cash.Proof.aj ℝ q11 q328 q329)
   let q331 := RankCircuits.Cash.Proof.node q328 q329
   have q332 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q325 q330 (@RankCircuits.Cash.Proof.aj ℝ q11 q55 q331)
   have q333 := RankCircuits.Cash.Proof.preL q61 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q44)
   have q334 := @RankCircuits.Cash.Proof.preL ℝ _ q238 q63 q44 q64 1 q333
   have q335 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q277 q44 (RankCircuits.Cash.Proof.pre q238 1 q64) 1 q334
   have q336 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q335 (@Eq.refl Bool true)
   have q337 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q333) rfl
   have q338 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q289) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q223)
   have q339 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q336 q337 q338
   have q340 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q277 q21 (RankCircuits.Cash.Proof.pre q238 1 q71) 1 (RankCircuits.Cash.Proof.preL q238 _ _ _ 1 q168)
   have q341 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 0⟩) (⟨11, 0, 0⟩) q340 (@Eq.refl Bool true)
   have q342 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q277 RankCircuits.Cash.Proof.eps q277 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q277)
   have q343 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q277 q105 (RankCircuits.Cash.Proof.pre q9 1 q277) 1 q342
   have q344 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q343 (@Eq.refl Bool true)
   have q345 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨11, 0, 0⟩ q281) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q282)
   have q346 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q341 q344 q345
   have q347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 0⟩) (⟨11, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q168) rfl
   have q348 := RankCircuits.Cash.Proof.preR q9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q63)
   have q349 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q63 q105 (RankCircuits.Cash.Proof.pre q9 1 q63) 1 q348
   have q350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q349 (@Eq.refl Bool true)
   have q351 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨11, 0, 0⟩ q72) q124
   have q352 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q347 q350 q351
   have q353 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q346 q352 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q354 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q339 q353 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q355 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q332 q354 (@RankCircuits.Cash.Proof.both ℝ _ q55 q331 _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ q55 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q55 _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ q331 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q331 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9, 0, 0⟩) (⟨0, 9, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q96) (@Eq.refl Bool true)
   have q357 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q37) (@Eq.refl Bool true)
   let q358 := RankCircuits.Cash.Proof.pre q2 1 q143
   have q359 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q358) (@Eq.refl Bool true)
   let q360 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q358
   let q361 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q37
   have q362 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q359 q357 (@RankCircuits.Cash.Proof.aj ℝ q11 q360 q361)
   let q363 := RankCircuits.Cash.Proof.leaf ⟨0, 9, 0⟩ q96
   let q364 := RankCircuits.Cash.Proof.node q360 q361
   have q365 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q356 q362 (@RankCircuits.Cash.Proof.aj ℝ q11 q363 q364)
   have q366 := RankCircuits.Cash.Proof.preR q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q277)
   have q367 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q277 q14 (RankCircuits.Cash.Proof.pre q7 1 q277) 1 q366
   have q368 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9, 0, 0⟩) (⟨9, 0, 0⟩) q367 (@Eq.refl Bool true)
   have q369 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9, 0, 0⟩) (⟨9, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 q63 q14 _ 1 q183) rfl
   have q370 := @RankCircuits.Cash.Proof.ajs ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨9, 0, 0⟩ q310) q197
   have q371 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q368 q369 q370
   have q372 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q277 q143 (RankCircuits.Cash.Proof.pre q238 1 q174) 1 (RankCircuits.Cash.Proof.preL q238 _ _ _ 1 q173)
   have q373 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q372 (@Eq.refl Bool true)
   have q374 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q277 q32 (RankCircuits.Cash.Proof.pre q238 1 q84) 1 (RankCircuits.Cash.Proof.preL q238 _ _ _ 1 q177)
   have q375 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q374 (@Eq.refl Bool true)
   let q376 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q304
   let q377 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q303
   have q378 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q373 q375 (@RankCircuits.Cash.Proof.ajs ℝ q11 q376 q377)
   have q379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q173) rfl
   have q380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q177) rfl
   let q381 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q85
   have q382 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q379 q380 (@RankCircuits.Cash.Proof.aj ℝ q11 q180 q381)
   have q383 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q377 q376) (RankCircuits.Cash.Proof.node q180 q381)
   have q384 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q378 q382 q383
   have q385 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q371 q384 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q386 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q365 q385 (@RankCircuits.Cash.Proof.both ℝ _ q363 q364 _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q363 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q363 _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.right1 ℝ _ q197 _ q364 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q364 _) (@RankCircuits.Cash.Proof.aj ℝ _ q197 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q387 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q355 q386 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q388 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q72 (⟨0, 11, 0⟩) (⟨11, 0, 0⟩) rfl
   have q389 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q123 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q390 := @RankCircuits.Cash.Proof.both ℝ _ q219 q213 (RankCircuits.Cash.Proof.leaf ⟨11, 0, 0⟩ q72) q124 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q388 q389 q12
   have q391 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q390 (@RankCircuits.Cash.Proof.azl ℝ q11 q55)
   have q392 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q281 (⟨0, 11, 0⟩) (⟨11, 0, 0⟩) rfl
   have q393 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q282 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q394 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 11, 0⟩ q281) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q282) (RankCircuits.Cash.Proof.leaf ⟨11, 0, 0⟩ q281) (RankCircuits.Cash.Proof.leaf
     ⟨0, 2, 0⟩ q282) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q392 q393 q12
   have q395 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q391 q394 (@RankCircuits.Cash.Proof.azr ℝ q11 q55)
   have q396 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q223 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q397 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q289 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q398 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q289) q331 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q289) RankCircuits.Cash.Proof.z q331 q397 (@RankCircuits.Cash.Proof.azl ℝ q11 q331)
   have q399 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q398 q396 (@RankCircuits.Cash.Proof.azr ℝ q11 q331)
   have q400 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q395 q399 (@RankCircuits.Cash.Proof.aj ℝ q11 q55 q331)
   have q401 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q303 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q402 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q304 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q403 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q303) (RankCircuits.Cash.Proof.leaf
     ⟨0, 2, 0⟩ q304) q377 q376 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q401 q402 q12
   have q404 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q179 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q405 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q85 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q406 := @RankCircuits.Cash.Proof.both ℝ _ q206 q227 q180 q381 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q404 q405 q12
   have q407 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.node q180 q381) q363 q229 RankCircuits.Cash.Proof.z q363 q406 (@RankCircuits.Cash.Proof.azl ℝ q11 q363)
   have q408 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q403 q407 (@RankCircuits.Cash.Proof.azl ℝ q11 q363)
   have q409 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q130 (⟨0, 9, 0⟩) (⟨9, 0, 0⟩) rfl
   have q410 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q310 (⟨0, 9, 0⟩) (⟨9, 0, 0⟩) rfl
   have q411 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨9, 0, 0⟩ q310) q364 (RankCircuits.Cash.Proof.leaf ⟨0, 9, 0⟩ q310) RankCircuits.Cash.Proof.z q364 q410 (@RankCircuits.Cash.Proof.azl ℝ q11 q364)
   have q412 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q409 q411 (@RankCircuits.Cash.Proof.azl ℝ q11 q364)
   have q413 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q408 q412 (@RankCircuits.Cash.Proof.aj ℝ q11 q363 q364)
   have q414 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q400 q413 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q416 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 9, 0⟩) (⟨0, 9, 0⟩) q94 rfl
   have q417 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q143)
   have q418 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q417 rfl
   have q419 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q33 rfl
   have q420 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q143) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q32) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
     (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)) q360 q361 q364 q418 q419 (@RankCircuits.Cash.Proof.aj ℝ q11 q360 q361)
   have q421 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q416 q420 (@RankCircuits.Cash.Proof.aj ℝ q11 q363 q364)
   have q422 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q45 rfl
   have q423 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 11, 0⟩) (⟨0, 11, 0⟩) q30 rfl
   have q424 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q106 rfl
   have q425 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 11, 0⟩ q21) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q105) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
     (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)) q328 q329 q331 q423 q424 (@RankCircuits.Cash.Proof.aj ℝ q11 q328 q329)
   have q426 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q422 q425 (@RankCircuits.Cash.Proof.aj ℝ q11 q55 q331)
   have q427 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q55 q331) (RankCircuits.Cash.Proof.node q363 q364)
   have q428 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q426 q421 q427
   have q430 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q4) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ q151 _ q142 q150
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q151)) (@RankCircuits.Cash.Proof.normAtom ℝ q11 (we q3)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q431 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q432 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q105
   have q433 := @RankCircuits.Cash.Proof.normNeg ℝ _ q9 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q105) q432 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q9) q431
   let q434 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21
   let q435 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44
   let q436 := RankCircuits.Cash.Proof.node q434 q432
   have q437 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q11 q434 q432) (@RankCircuits.Cash.Proof.aj ℝ q11 q435 q436)
   have q438 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q435 q436) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q143) q151)
   have q439 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q437 q438
   have q440 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q430 q433 q439
   have q441 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q440 (Sound.ask hw _ _ _ h)
   have q442 := Grains.Proof.pos (⟨2, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q443 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q44) rfl
   have q444 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q21) rfl
   have q445 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q105) (@Eq.refl Bool true)
   let q446 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q21
   let q447 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q105
   have q448 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q444 q445 (@RankCircuits.Cash.Proof.aj ℝ q11 q446 q447)
   let q449 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q44
   let q450 := RankCircuits.Cash.Proof.node q446 q447
   have q451 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q443 q448 (@RankCircuits.Cash.Proof.aj ℝ q11 q449 q450)
   have q452 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q143) (@Eq.refl Bool true)
   have q453 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q32) rfl
   let q454 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q32
   have q455 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q452 q453 (@RankCircuits.Cash.Proof.aj ℝ q11 q146 q454)
   have q456 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q449 q450) (RankCircuits.Cash.Proof.node q146 q454)
   have q457 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q451 q455 q456
   have q458 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q441 q442 q457
   have q459 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q44 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q460 := @RankCircuits.Cash.Proof.aLeaf ℝ q11 q21 (⟨0, 11, 0⟩) (⟨2, 0, 0⟩) (⟨0, 9, 0⟩) rfl
   have q461 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q105 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let q462 := RankCircuits.Cash.Proof.leaf ⟨0, 9, 0⟩ q21
   have q463 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q460 q461 (@RankCircuits.Cash.Proof.azr ℝ q11 q462)
   have q464 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q459 q463 (@RankCircuits.Cash.Proof.azl ℝ q11 q462)
   have q465 := @RankCircuits.Cash.Proof.azr ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 9, 0⟩ q14)
   have q466 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q143 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q467 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q32 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q468 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q143) (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ q32) q146 q454 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q466 q467 q12
   have q469 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q468 q465
   have q470 := @RankCircuits.Cash.Proof.aj ℝ q11 q462 (RankCircuits.Cash.Proof.leaf ⟨0, 9, 0⟩ q14)
   have q471 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q464 q469 q470
   have q474 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q14 (⟨9, 0, 0⟩) (⟨0, 9, 0⟩) rfl
   have q476 := fun (q1 : ¬(q2 * (wr q3 - we q3) - 2 * q2 * q4 - q5 - fee b) / q6 ≤ q10) => have q235 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q234 (@RankCircuits.Cash.Proof.negLE ℝ _ _ q10 q1) :);
     have q315 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q235 (Grains.Proof.of_neg_false _ _ q269 q266) q314 :); have q415 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q315
     (RankCircuits.Cash.Proof.heqMul _ _ _ q324 q387) q414 :); have q429 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q29 rfl) q415 q428 :);
     have q472 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q429 q458 q471 :); have q473 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q24 q472
     (@RankCircuits.Cash.Proof.right0 ℝ _ q462 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q21 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
     have q475 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q20 q473 q474 :); (RankCircuits.Cash.Proof.hfalse q475 :)
   exact Classical.byContradiction q476)

end Bill

/-- Total face value at most joint claim plus fees. -/
theorem Wallet.Sound.batch {w : P.Wallet} (hw : Sound E w)
    {ι : Type} [Fintype ι] (d : ι → Coupon P.C P.roll)
    (ok : ∀ j, P.accept (d j)) (a : ∀ j, Bundle P.W (d j).src)
    (h : w.Has (Bundle.pi a).slots) :
    ∑ j, w.face (d j) (a j) ≤
      (Bill.batch d ok a).claim w + (Fintype.card ι * P.s.dust +
        (Coupon.pi d).src.vol / (P.s.G : ℝ)^64) := by
  refine le_trans ?_ (add_le_add (Bill.bid_batch d ok a hw h) le_rfl)
  have fee : ∑ j, P.s.fee (d j).src.vol =
      Fintype.card ι * P.s.dust + (Coupon.pi d).src.vol / (P.s.G : ℝ)^64 := by
    simp [Scale.fee,Shape.vol_pi,finsum_eq_sum_of_fintype,
      Finset.sum_add_distrib,← Finset.sum_div]
  rw [← fee,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => ?_)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Shape.vol (d j).src
   have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
   have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q8 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q6 q7) Grains.Proof.eps_pos
   let q9 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q10 := @RankCircuits.Cash.Proof.certify _ q9 RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@Shape.vol_nonneg P.g ((d j).src))
   have q11 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q12 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q11)
   have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q11))
   have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q11)))
   have q15 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q11)))
   have q16 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q11)))
   have q17 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q14 q15) (Grains.Proof.head _ _ _ _ q16)
   have q18 := Grains.Proof.pre_pos _ 1 _ q17 Grains.Proof.eps_pos
   let q19 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   let q20 := Scale.H P.s
   have q21 := RankCircuits.Cash.Proof.preR q20 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q19)
   have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
   have q23 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q10 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q18 rfl) q22
   let q24 := P.s.L
   have q25 := @RankCircuits.Cash.Proof.epsL ℝ q9 (RankCircuits.Cash.Proof.pre (wr (a j)) 1 RankCircuits.Cash.Proof.eps)
   have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q24 _ _ _ 1 q25) rfl
   have q27 := @RankCircuits.Cash.Proof.epsL ℝ q9 (RankCircuits.Cash.Proof.pre (we (a j)) 1 RankCircuits.Cash.Proof.eps)
   have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q24 _ _ _ 1 q27) rfl
   have q29 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q24 1 (RankCircuits.Cash.Proof.pre (wr (a j)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
     (RankCircuits.Cash.Proof.pre q24 1 (RankCircuits.Cash.Proof.pre (we (a j)) 1 RankCircuits.Cash.Proof.eps)))
   have q30 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q26 q28 q29
   have q31 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 q24) (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q30
   let q32 := Coupon.ask (d j) (supply P) w.q (a j)
   have q33 := @RankCircuits.Cash.Proof.epsL ℝ q9 (RankCircuits.Cash.Proof.pre q24 1 RankCircuits.Cash.Proof.eps)
   have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q33 rfl
   have q35 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q9 2) (@RankCircuits.Cash.Proof.normAtom ℝ q9 q24) q34
   let q36 := RankCircuits.Cash.Proof.pre q32 1 RankCircuits.Cash.Proof.eps
   have q37 := RankCircuits.Cash.Proof.preL q24 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q36)
   have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q37 (@Eq.refl Bool true)
   have q39 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q35 (@RankCircuits.Cash.Proof.normAtom ℝ q9 q32) q38
   have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 (RankCircuits.Cash.Proof.pre q24 1 q36) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q31 (RankCircuits.Cash.Proof.normNeg _ _ _ q39 q40) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 (RankCircuits.Cash.Proof.pre (d j).S 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q43 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 ((d j).S)) q42
   have q44 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q41 q43 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q45 := 1 + Scale.disc P.s
   let q46 := RankCircuits.Cash.Proof.pre q45⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q47 := RankCircuits.Cash.Proof.preL q32 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q46)
   have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (RankCircuits.Cash.Proof.preL q24 _ _ _ 1 q47) (@Eq.refl Bool true)
   have q49 := RankCircuits.Cash.Proof.preL (wr (a j)) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q46)
   have q50 := @RankCircuits.Cash.Proof.preL ℝ _ q24 (RankCircuits.Cash.Proof.pre (wr (a j)) 1 RankCircuits.Cash.Proof.eps) q46 (RankCircuits.Cash.Proof.pre (wr (a j)) 1 q46) 1 q49
   have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 (@Eq.refl Bool true)
   let q52 := RankCircuits.Cash.Proof.pre q24 1 (RankCircuits.Cash.Proof.pre q32 1 q46)
   let q53 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q52
   let q54 := RankCircuits.Cash.Proof.pre q24 1 (RankCircuits.Cash.Proof.pre (wr (a j)) 1 q46)
   let q55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q54
   have q56 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q48 q51 (@RankCircuits.Cash.Proof.ajs ℝ q9 q53 q55)
   have q57 := RankCircuits.Cash.Proof.preL (we (a j)) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q46)
   have q58 := @RankCircuits.Cash.Proof.preL ℝ _ q24 (RankCircuits.Cash.Proof.pre (we (a j)) 1 RankCircuits.Cash.Proof.eps) q46 (RankCircuits.Cash.Proof.pre (we (a j)) 1 q46) 1 q57
   have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q58 (@Eq.refl Bool true)
   have q60 := RankCircuits.Cash.Proof.preL ((d j).S) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q46)
   have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q60 (@Eq.refl Bool true)
   let q62 := RankCircuits.Cash.Proof.pre q24 1 (RankCircuits.Cash.Proof.pre (we (a j)) 1 q46)
   let q63 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q62
   let q64 := RankCircuits.Cash.Proof.pre (d j).S 1 q46
   let q65 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q64
   have q66 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q59 q61 (@RankCircuits.Cash.Proof.aj ℝ q9 q63 q65)
   have q67 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q56 q66 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q68 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q44 (@RankCircuits.Cash.Proof.normAtom ℝ q9 (q45⁻¹)) q67
   have q69 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ _) q68
   have q70 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q31 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normMul ℝ _ _ q32 _ _ _ (@RankCircuits.Cash.Proof.normMul ℝ _ _ q24 _ _ _
     (@RankCircuits.Cash.Proof.normNat ℝ q9 2) (@RankCircuits.Cash.Proof.normAtom ℝ q9 q24) q34) (@RankCircuits.Cash.Proof.normAtom ℝ q9 q32) q38) q40) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q71 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q70 q43 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q72 := q20⁻¹
   let q73 : ℝ := Nat.cast P.s.G
   let q74 := q73 ^ 64
   let q75 := q74⁻¹
   let q76 := RankCircuits.Cash.Proof.pre q75 1 RankCircuits.Cash.Proof.eps
   have q77 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q76)
   have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 (@Eq.refl Bool true)
   have q79 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q9 q75) q78
   have q80 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q9 q2 q74) q79
   have q81 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 q72) q80 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   let q82 := RankCircuits.Cash.Proof.pre q72 1 RankCircuits.Cash.Proof.eps
   have q83 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q84 := @RankCircuits.Cash.Proof.azl ℝ q9 RankCircuits.Cash.Proof.z
   let q85 := RankCircuits.Cash.Proof.pre q2 1 q76
   have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q87 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q86 q83 q84
   let q88 := Scale.dust P.s + q2 / q74
   have q89 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q71 (RankCircuits.Cash.Proof.normNeg q88 _ _ q81 q87) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q90 := RankCircuits.Cash.Proof.preL q75 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q46)
   have q91 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q76 q46 (RankCircuits.Cash.Proof.pre q75 1 q46) 1 q90
   have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q91 (@Eq.refl Bool true)
   let q93 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q75 1 q46)
   let q94 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q93
   have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q48 (@RankCircuits.Cash.Proof.aj ℝ q9 q94 q53)
   have q96 := RankCircuits.Cash.Proof.preL q72 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q46)
   have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q96 (@Eq.refl Bool true)
   let q98 := RankCircuits.Cash.Proof.pre q72 1 q46
   let q99 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q98
   have q100 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q97 q51 (@RankCircuits.Cash.Proof.ajs ℝ q9 q99 q55)
   let q101 := RankCircuits.Cash.Proof.node q94 q53
   let q102 := RankCircuits.Cash.Proof.node q55 q99
   have q103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q95 q100 (@RankCircuits.Cash.Proof.ajs ℝ q9 q101 q102)
   have q104 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q66 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q105 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q89 (@RankCircuits.Cash.Proof.normAtom ℝ q9 (q45⁻¹)) q104
   have q106 := @RankCircuits.Cash.Rules.div_rule ℝ q9 (q24 * (wr (a j) - we (a j)) - 2 * q24 * q32 - (d j).S - Scale.fee P.s q2) q45
   let q107 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q85
   let q108 := RankCircuits.Cash.Proof.node q65 q107
   let q109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q82
   have q110 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q9 q65 q107) (@RankCircuits.Cash.Proof.aj ℝ q9 q108 q109)
   let q111 := RankCircuits.Cash.Proof.node q108 q109
   have q112 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q110 (@RankCircuits.Cash.Proof.aj ℝ q9 q63 q111)
   have q113 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q63 q111) (RankCircuits.Cash.Proof.node q102 q101)
   have q114 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q112 q113
   have q115 := RankCircuits.Cash.Proof.normAdd _ q88 _ _ _ (Eq.trans q106 q105) q81 q114
   have q116 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q117 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q118 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q85
   have q119 := @RankCircuits.Cash.Proof.both ℝ _ q65 q107 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64) q118 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q117 q86 q84
   have q120 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q119 q83 q84
   have q121 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q116 q120 q84
   have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q123 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q124 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q98
   have q125 := @RankCircuits.Cash.Proof.both ℝ _ q55 q99 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54) q124 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q122 q123 q84
   have q126 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q127 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q52 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q128 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q93
   have q129 := @RankCircuits.Cash.Proof.both ℝ _ q94 q53 q128 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q52) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q126 q127 q84
   have q130 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q125 q129 q84
   have q131 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q121 q130 q84
   have q132 := RankCircuits.Cash.Proof.normNeg (bid w (d j) (a j) + q88) _ _ q115 q131
   have q133 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64) q118 q65 RankCircuits.Cash.Proof.z q118 q117 (@RankCircuits.Cash.Proof.azl ℝ q9 q118)
   let q134 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q82
   have q135 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q133 (@RankCircuits.Cash.Proof.aj ℝ q9 q118 q134)
   let q136 := RankCircuits.Cash.Proof.node q118 q134
   have q137 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q116 q135 (@RankCircuits.Cash.Proof.azl ℝ q9 q136)
   have q138 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54) q124 q55 RankCircuits.Cash.Proof.z q124 q122 (@RankCircuits.Cash.Proof.azl ℝ q9 q124)
   have q139 := @RankCircuits.Cash.Proof.right1 ℝ _ q128 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q52) q53 RankCircuits.Cash.Proof.z q128 q127 (@RankCircuits.Cash.Proof.azr ℝ q9 q128)
   have q140 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q138 q139 (@RankCircuits.Cash.Proof.aj ℝ q9 q124 q128)
   let q141 := RankCircuits.Cash.Proof.node q124 q128
   have q142 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q137 q140 (@RankCircuits.Cash.Proof.aj ℝ q9 q136 q141)
   have q143 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q69 q132 q142
   let q146 : ℝ := Nat.cast P.s.l
   let q147 := q146⁻¹
   let q148 := RankCircuits.Cash.Proof.pre q147 1 RankCircuits.Cash.Proof.eps
   have q149 := Grains.Proof.pre_pos _ 1 _ q5 Grains.Proof.eps_pos
   let q150 := RankCircuits.Cash.Proof.pre q146 1 RankCircuits.Cash.Proof.eps
   have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q9 q150) rfl
   have q152 := RankCircuits.Cash.Proof.preR q146 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q148)
   have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q152 rfl
   let q154 := RankCircuits.Cash.Proof.pre q146 1 q148
   have q155 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q150) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q154)
   have q156 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q151 q153 q155
   have q158 := RankCircuits.Cash.Proof.preL q146 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q148)
   have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q158 rfl
   let q160 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q154
   have q161 := @RankCircuits.Cash.Proof.ajs ℝ q9 q160 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q162 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 q146) (@RankCircuits.Cash.Proof.normAtom ℝ q9 q147) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q149 rfl) q159 q161
   have q163 := @RankCircuits.Cash.Proof.epsL ℝ q9 RankCircuits.Cash.Proof.eps
   have q164 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q163 rfl
   have q165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q9 q154) (@Eq.refl Bool true)
   have q166 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q160
   have q167 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q160 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q160 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q160) q164 q165 q166
   have q169 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q170 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q169 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q149 rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q171 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q150 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q173 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q171 q172 q84
   have q175 := fun (q145 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q148))) =>
     have q157 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q145 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q149 rfl) q156 :); have q168 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q157
     (RankCircuits.Cash.Proof.heqMul _ _ _ q162 q167) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q160 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q154 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q174 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q168 q170 q173 :); (RankCircuits.Cash.Proof.hfalse q174 :)
   have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q148 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q178 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q176 q177 q84
   have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q9 q85) (@Eq.refl Bool true)
   have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q9 q82) rfl
   have q181 := @RankCircuits.Cash.Proof.mulL ℝ _ q118 q134 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q118 q134 q136 q179 q180 (@RankCircuits.Cash.Proof.aj ℝ q9 q118 q134)
   have q182 := RankCircuits.Cash.Proof.preL q75 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q148)
   have q183 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q76 q148 (RankCircuits.Cash.Proof.pre q75 1 q148) 1 q182
   have q184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q183 (@Eq.refl Bool true)
   have q185 := RankCircuits.Cash.Proof.preL q72 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q148)
   have q186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q185 rfl
   let q187 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q75 1 q148)
   let q188 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q187
   let q189 := RankCircuits.Cash.Proof.pre q72 1 q148
   let q190 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q189
   have q191 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q184 q186 (@RankCircuits.Cash.Proof.ajs ℝ q9 q188 q190)
   let q192 := RankCircuits.Cash.Proof.node q190 q188
   have q193 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q181 q191 (@RankCircuits.Cash.Proof.aj ℝ q9 q136 q192)
   have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q9 q98) (@Eq.refl Bool true)
   have q195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q9 q93) (@Eq.refl Bool true)
   have q196 := @RankCircuits.Cash.Proof.mulL ℝ _ q124 q128 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q124 q128 q141 q194 q195 (@RankCircuits.Cash.Proof.aj ℝ q9 q124 q128)
   have q197 := @RankCircuits.Cash.Proof.preR ℝ _ q147 q46 RankCircuits.Cash.Proof.eps q46 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q46)
   let q198 := RankCircuits.Cash.Proof.pre q147 1 q46
   have q199 := @RankCircuits.Cash.Proof.preL ℝ _ q72 q46 q148 q198 1 q197
   have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q199 (@Eq.refl Bool true)
   have q201 := @RankCircuits.Cash.Proof.preL ℝ _ q2 (RankCircuits.Cash.Proof.pre q75 1 q46) q148 (RankCircuits.Cash.Proof.pre q75 1 q198) 1 (RankCircuits.Cash.Proof.preL q75 _ _ _ 1 q197)
   have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q201 (@Eq.refl Bool true)
   let q203 := RankCircuits.Cash.Proof.pre q72 1 q198
   let q204 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q203
   let q205 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q75 1 q198)
   let q206 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q205
   have q207 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q200 q202 (@RankCircuits.Cash.Proof.ajs ℝ q9 q204 q206)
   have q208 := @RankCircuits.Cash.Proof.ajs ℝ q9 q141 (RankCircuits.Cash.Proof.node q206 q204)
   have q209 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q196 q207 q208
   have q210 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q193 q209 (@RankCircuits.Cash.Proof.both ℝ _ q136 q192 _ q141 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q136 _) (@RankCircuits.Cash.Proof.both ℝ _ q190 q188 q124 q128 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q190 q124) (@RankCircuits.Cash.Proof.ajs ℝ _ q188 q128) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q212 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q9) (@RankCircuits.Cash.Proof.normAtom ℝ q9 q147) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q9 q46) rfl
   have q214 := RankCircuits.Cash.Proof.preL q147 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q46)
   have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q214 (@Eq.refl Bool true)
   let q216 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46
   let q217 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q198
   have q218 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q213 q215 (@RankCircuits.Cash.Proof.ajs ℝ q9 q216 q217)
   have q219 := @RankCircuits.Cash.Proof.ajs ℝ q9 q217 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q220 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q217) q216
   have q221 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q219 q220
   have q222 := Grains.Proof.invert _ _ _ _ _ q212 (@RankCircuits.Cash.Proof.normAtom ℝ q9 (q45⁻¹)) (Grains.Proof.of_neg_false _ _ q178 q175) q218 q221
   have q223 := @RankCircuits.Cash.Proof.preR ℝ _ q75 q198 RankCircuits.Cash.Proof.eps q198 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q198)
   have q224 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q198 q76 (RankCircuits.Cash.Proof.pre q75 1 q198) 1 q223
   have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q224 (@Eq.refl Bool true)
   have q226 := RankCircuits.Cash.Proof.preR q72 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q198)
   have q227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q226 (@Eq.refl Bool true)
   let q228 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q205
   let q229 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q203
   have q230 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q225 q227 (@RankCircuits.Cash.Proof.aj ℝ q9 q228 q229)
   have q231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q9 q85) (@Eq.refl Bool true)
   have q232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q9 q82) rfl
   have q233 := @RankCircuits.Cash.Proof.mulR ℝ _ q118 q134 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q107 q109 (RankCircuits.Cash.Proof.node q107 q109) q231 q232 (@RankCircuits.Cash.Proof.aj ℝ q9 q107 q109)
   have q234 := @RankCircuits.Cash.Proof.ajs ℝ q9 (RankCircuits.Cash.Proof.node q107 q109) (RankCircuits.Cash.Proof.node q228 q229)
   have q235 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q233 q230 q234
   have q236 := RankCircuits.Cash.Proof.preR q75 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q46)
   have q237 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q46 q76 (RankCircuits.Cash.Proof.pre q75 1 q46) 1 q236
   have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q237 (@Eq.refl Bool true)
   have q239 := RankCircuits.Cash.Proof.preR q72 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q46)
   have q240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q239 (@Eq.refl Bool true)
   have q241 := @RankCircuits.Cash.Proof.mulR ℝ _ q118 q134 q216 q94 q99 (RankCircuits.Cash.Proof.node q99 q94) q238 q240 (@RankCircuits.Cash.Proof.ajs ℝ q9 q94 q99)
   have q242 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q235 q241 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q243 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q205 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q244 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q203 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q245 := @RankCircuits.Cash.Proof.both ℝ _ q206 q204 q228 q229 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q243 q244 q84
   have q246 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q247 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q248 := @RankCircuits.Cash.Proof.both ℝ _ q118 q134 q107 q109 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q246 q247 q84
   have q249 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q206 q204) q136 (RankCircuits.Cash.Proof.node q228 q229)
     (RankCircuits.Cash.Proof.node q107 q109) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q245 q248 q84
   have q250 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q251 := @RankCircuits.Cash.Proof.left1 ℝ _ q190 q124 q99 RankCircuits.Cash.Proof.z q190 q250 (@RankCircuits.Cash.Proof.azr ℝ q9 q190)
   have q252 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q253 := @RankCircuits.Cash.Proof.left0 ℝ _ q128 q188 q94 RankCircuits.Cash.Proof.z q188 q252 (@RankCircuits.Cash.Proof.azl ℝ q9 q188)
   have q254 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q190 q124) (RankCircuits.Cash.Proof.node q128 q188) q99 q94 q190 q188 q192 q251 q253 (@RankCircuits.Cash.Proof.aj ℝ q9 q190 q188)
   have q255 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q249 q254 (@RankCircuits.Cash.Proof.azl ℝ q9 q192)
   have q257 := @RankCircuits.Cash.Proof.preR ℝ _ q146 q189 RankCircuits.Cash.Proof.eps q189 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q189)
   have q258 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q257 (@Eq.refl Bool true)
   have q259 := @RankCircuits.Cash.Proof.preR ℝ _ q146 q187 RankCircuits.Cash.Proof.eps q187 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q187)
   have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q259 (@Eq.refl Bool true)
   let q261 := RankCircuits.Cash.Proof.pre q146 1 q189
   let q262 := RankCircuits.Cash.Proof.pre q146 1 q187
   have q263 := @RankCircuits.Cash.Proof.ajs ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q261) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q262)
   have q264 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q258 q260 q263
   have q266 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q9 q85) rfl
   have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q9 q82) rfl
   have q268 := @RankCircuits.Cash.Proof.mulR ℝ _ q107 q109 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q118 q134 q136 q266 q267 (@RankCircuits.Cash.Proof.aj ℝ q9 q118 q134)
   have q269 := RankCircuits.Cash.Proof.preR q75 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q148)
   have q270 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q148 q76 (RankCircuits.Cash.Proof.pre q75 1 q148) 1 q269
   have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q146 _ _ _ 1 q270) (@Eq.refl Bool true)
   have q272 := RankCircuits.Cash.Proof.preR q72 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q148)
   have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q146 _ _ _ 1 q272) (@Eq.refl Bool true)
   let q274 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q262
   let q275 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q261
   have q276 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q271 q273 (@RankCircuits.Cash.Proof.aj ℝ q9 q274 q275)
   have q277 := @RankCircuits.Cash.Proof.aj ℝ q9 q136 (RankCircuits.Cash.Proof.node q274 q275)
   have q278 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q268 q276 q277
   have q280 := RankCircuits.Cash.Proof.preR q73 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q85)
   have q281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q280 rfl
   have q282 := RankCircuits.Cash.Proof.preR q73 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q82)
   have q283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q282 rfl
   have q284 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q73 64 q85)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q73 64 q82))
   have q285 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q281 q283 q284
   have q287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q73 _ _ _ 2 2 q163) rfl
   have q288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q73 _ _ _ 1 1 q163) rfl
   have q289 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q73 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q73)) q288
   have q290 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q289 q287
   have q291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q73 _ _ _ 4 4 q163) rfl
   have q292 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q290 q291
   have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q73 _ _ _ 8 8 q163) rfl
   have q294 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q292 q293
   have q295 := RankCircuits.Cash.Proof.preB q73 _ _ _ 16 16 q163
   have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q295 rfl
   have q297 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q294 q296
   have q298 := RankCircuits.Cash.Proof.preB q73 _ _ _ 32 32 q163
   have q299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q298 rfl
   have q300 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q297 q299
   have q301 := RankCircuits.Cash.Proof.preL q73 _ _ _ 64 (@RankCircuits.Cash.Proof.epsL ℝ q9 q76)
   have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q301 rfl
   have q303 := @RankCircuits.Cash.Proof.ajs ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q73 64 q76)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q304 := Grains.Proof.invert _ _ _ _ _ q300 (@RankCircuits.Cash.Proof.normAtom ℝ q9 q75) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q8 rfl) q302 q303
   have q305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q9 q19) rfl
   have q306 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q76 RankCircuits.Cash.Proof.eps q76 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q76)
   have q307 := @RankCircuits.Cash.Proof.preL ℝ _ q73 q76 q19 q85 64 q306
   have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q307 (@Eq.refl Bool true)
   have q309 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q305 q308 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q21 rfl
   have q312 := RankCircuits.Cash.Proof.preR q20 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q82)
   have q313 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q73 _ _ _ 64 q312) (@Eq.refl Bool true)
   let q314 := RankCircuits.Cash.Proof.pre q20 1 q82
   let q315 := RankCircuits.Cash.Proof.pre q73 64 q314
   have q316 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q20 1 q19)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q315)
   have q317 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q311 q313 q316
   let q319 := RankCircuits.Cash.Proof.pre q73 64 RankCircuits.Cash.Proof.eps
   have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q9 q319) rfl
   have q321 := @RankCircuits.Cash.Proof.preR ℝ _ q73 q314 RankCircuits.Cash.Proof.eps q314 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q314)
   have q322 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q321 (@Eq.refl Bool true)
   have q323 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q319) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q315)
   have q324 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q320 q322 q323
   have q325 := RankCircuits.Cash.Proof.preL q20 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q82)
   have q326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q325 rfl
   have q327 := @RankCircuits.Cash.Proof.ajs ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q314) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q328 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 q20) (@RankCircuits.Cash.Proof.normAtom ℝ q9 q72) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q18 rfl) q326 q327
   have q331 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q9 q319) rfl
   have q334 := fun (q1 : ¬face w (d j) (a j) ≤ bid w (d j) (a j) + Scale.fee P.s q2) => have q144 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q143 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q211 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q144 (Grains.Proof.of_neg_false _ _ q178 q175) q210 :); have q256 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q211
     (RankCircuits.Cash.Proof.heqMul _ _ _ q222 q242) q255 :); have q265 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q256 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q149 rfl) q264 :);
     have q279 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q265 (RankCircuits.Cash.Proof.heqMul _ _ _ q162 q278) (@RankCircuits.Cash.Proof.right1 ℝ _ q136 _ _ _ q136
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ q274 q275 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q262 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q261 _ _ (@Eq.refl Bool true)) q84)
     (@RankCircuits.Cash.Proof.azr ℝ _ q136)) :); have q286 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q279 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q8 rfl) q285 :);
     have q310 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q286 (RankCircuits.Cash.Proof.heqMul _ _ _ q304 q309) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q318 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q310
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q18 rfl) q317 :); have q329 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q318 (RankCircuits.Cash.Proof.heqMul _ _ _ q328 q324) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q315 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q330 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q23 q329 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q332 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q8 rfl) q330 q331 :);
     have q333 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q332 q169 q171 :); (RankCircuits.Cash.Proof.hfalse q333 :)
   exact Classical.byContradiction q334)

namespace Seal
variable {s : Seal W B} {x : State W}

/-- A claim on the reference portfolio certifies an equity lower bound.
Retarget to actual (all heroes), file as dormant (gap zero since same wallet),
use near-minimality of base potential. -/
theorem Near.collect (n : s.Near x) (gap : s.base.w.Gap 0 x.w)
    {c i q error must} (h : s.Holds x c i q error must)
    (few : i ≤ P.s.l^2) (heroes : must)
    (b : P.Bill) (f : s.Frame b.target)
    (rep : s.mask.Represents b.target c)
    (size : b.coupons.size ≤ P.s.T^50) :
    s.base.pot + b.claim x.w - 2 ≤ q := by
  obtain ⟨a,free,le,-,hero⟩ := h _ rep
  obtain ⟨y,e,pot⟩ := n.safe.file (b.on a) (hero heroes) free.has
    (by change (b.coupons.size : ℝ) ≤ _; (set_option backward.isDefEq.respectTransparency false in
                                          let qq2 := Scale.H P.s
                                          have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          let qq4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                          have qq5 := @RankCircuits.Cash.Proof.normAtom ℝ qq4 (Nat.cast (SlotList.size b.coupons))
                                          have qq6 := @RankCircuits.Cash.Proof.epsL ℝ qq4 RankCircuits.Cash.Proof.eps
                                          have qq7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq6 rfl
                                          have qq8 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 2) qq7
                                          let qq9 := RankCircuits.Cash.Proof.pre qq2 1 RankCircuits.Cash.Proof.eps
                                          have qq10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq9) rfl
                                          have qq11 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq2) qq8 qq10
                                          have qq12 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq4 qq2 2) qq11
                                          have qq13 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq9 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                          have qq14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq5 (RankCircuits.Cash.Proof.normNeg _ _ _ qq12 qq13) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have qq16 := @RankCircuits.Cash.Rules.castNatPow ℝ qq4 (Scale.T P.s) 50
                                          let qq17 : ℝ := Nat.cast (Scale.T P.s)
                                          have qq18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq17 _ _ _ 2 1 qq6) rfl
                                          have qq19 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _))
                                            (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 qq6) rfl)) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq17) qq18
                                          have qq20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq17 _ _ _ 3 3 qq6) rfl
                                          have qq21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq19 qq20
                                          have qq22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq17 _ _ _ 6 6 qq6) rfl
                                          have qq23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq21 qq22
                                          have qq24 := RankCircuits.Cash.Proof.preB qq17 _ _ _ 12 12 qq6
                                          have qq25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq24 rfl
                                          have qq26 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq23 qq25
                                          have qq27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq17 _ _ _ 24 1 qq6) rfl
                                          have qq28 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq26 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq17) qq27
                                          have qq29 := RankCircuits.Cash.Proof.preB qq17 _ _ _ 25 25 qq6
                                          have qq30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq29 rfl
                                          have qq31 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq28 qq30
                                          have qq32 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size b.coupons)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          let qq33 := RankCircuits.Cash.Proof.pre qq17 50 RankCircuits.Cash.Proof.eps
                                          have qq34 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq33) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast
                                            (SlotList.size b.coupons)) 1 RankCircuits.Cash.Proof.eps))
                                          have qq35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq16 qq31) (RankCircuits.Cash.Proof.normNeg _ _ _ qq5 qq32) qq34
                                          have qq36 := @RankCircuits.Cash.Proof.sendCmp ℝ qq4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size b.coupons) (Scale.T P.s ^ 50 :) size
                                          have qq37 := RankCircuits.Cash.Proof.certify _ _ _ _ qq35 qq36
                                          have qq39 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                          have qq40 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) qq39
                                          have qq41 := Grains.Proof.lower _ _ _ qq40 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                          have qq42 := Grains.Proof.lower _ _ _ qq41 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                          have qq43 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                          have qq44 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                          have qq45 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ qq42 qq43) (Grains.Proof.head _ _ _ _ qq44)
                                          have qq46 := Grains.Proof.lower _ _ _ qq45 (@Grains.Proof.head _ qq17 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq44))
                                          have qq47 := Grains.Proof.lower _ _ _ qq46 (@Grains.Proof.head qq17 _ 1000000 _ (@Grains.Proof.tail _ qq17 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq44)))
                                          have qq48 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail qq17 _ 1000000 _ (@Grains.Proof.tail _ qq17 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq44)))
                                          have qq49 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail qq17 _ 1000000 _ (@Grains.Proof.tail _ qq17 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq44)))
                                          have qq50 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ qq47 qq48) (Grains.Proof.head _ _ _ _ qq49) 0 1 _ 1 _ _ (Grains.Proof.nil qq2) rfl
                                          have qq51 := Grains.Proof.step _ _ _ qq47 qq48 0 0 _ 1000000 RankCircuits.Cash.Proof.eps qq9 qq50 rfl
                                          have qq52 := Grains.Proof.step _ _ _ qq46 (@Grains.Proof.head qq17 _ 1000000 _ (@Grains.Proof.tail _ qq17 1000000 _
                                            (@Grains.Proof.tail _ _ 64 _ qq44))) 0 0 _ 1000000000000 RankCircuits.Cash.Proof.eps qq9 qq51 rfl
                                          have qq53 := Grains.Proof.step _ _ _ qq45 (@Grains.Proof.head _ qq17 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq44)) 50 0 _ 999999999999999950 RankCircuits.Cash.Proof.eps qq9 qq52 rfl
                                          have qq54 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ qq42 qq43) (Grains.Proof.head _ _ _ _ qq44) 0 0 _ 999999999999999950000000 qq33 qq9 qq53 rfl
                                          have qq55 := Grains.Proof.step _ _ _ qq42 qq43 0 0 _ 63999999999999996800000000 qq33 qq9 qq54 rfl
                                          have qq56 := Grains.Proof.step _ _ _ qq41 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                            (Scale.grain P.s))))) 0 0 _ 2047999999999999897600000000 qq33 qq9 qq55 rfl
                                          have qq57 := Grains.Proof.step _ _ _ qq40 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535999999999996723200000000 qq33 qq9 qq56 rfl
                                          have qq58 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                            (@Scale.grain _))) 0 0 _ 65535999999999996723200000000 qq33 qq9 qq57 rfl
                                          have qq59 := Grains.Proof.repay 1000000 65535999999999996723200000000 13 qq33 qq9 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                            ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ qq33) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq9)) (Grains.Proof.b_one 1000000 rfl) qq58 rfl
                                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have qq60 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                          have qq61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                            (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq33) rfl
                                          have qq62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                            (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq9) rfl
                                          have qq63 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq33) (RankCircuits.Cash.Proof.leaf
                                            ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ qq9)
                                          have qq64 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq61 qq62 qq63
                                          have qq65 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq59 qq60 qq64
                                          have qq66 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ qq47 qq48) (Grains.Proof.head _ _ _ _ qq49)
                                          have qq67 := Grains.Proof.pre_pos _ 1 _ qq66 Grains.Proof.eps_pos
                                          have qq68 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ qq67 rfl
                                          have qq69 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq9 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                            (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 1⟩) rfl
                                          have qq70 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq33) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq9)
                                          have qq71 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq69 qq70
                                          have qq72 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq65 qq68 qq71
                                          have qq74 := fun (qq1 : ¬Nat.cast (SlotList.size b.coupons) ≤ qq2 / 2) => have qq15 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq14
                                            (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :); have qq38 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq15 qq37 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                            (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ qq32 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                            have qq73 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq38 qq72 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                            (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq33 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq9 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse qq73 :)
                                          exact Classical.byContradiction qq74))
  change y.pot ≤ x.pot - (b.on a).claim x.w + b.coupons.size / _ at pot
  have low := s.minimum (x := y) (by rwa [e])
  have nn : 0 ≤ a.slots.total toll := Lot.bill_nn _
  (set_option backward.isDefEq.respectTransparency false in
   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have qq3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have qq4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) qq3
   have qq5 := Grains.Proof.lower _ _ _ qq4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have qq6 := Grains.Proof.lower _ _ _ qq5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have qq7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have qq8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have qq9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ qq6 qq7) (Grains.Proof.head _ _ _ _ qq8)
   have qq10 := Grains.Proof.lower _ _ _ qq9 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq8))
   have qq11 := Grains.Proof.pre_pos _ 50 _ qq10 Grains.Proof.eps_pos
   let qq12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have qq13 := @RankCircuits.Cash.Proof.certify _ qq12 RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) nn
   have qq14 := Grains.Proof.pre_pos _ 300 _ qq10 Grains.Proof.eps_pos
   let qq15 := RankCircuits.Cash.Proof.pre (SlotList.total (Bundle.slots a) toll) 1 RankCircuits.Cash.Proof.eps
   let qq16 : ℝ := Nat.cast (Scale.T P.s)
   have qq17 := RankCircuits.Cash.Proof.preR qq16 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq15)
   have qq18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq17 (@Eq.refl Bool true)
   have qq19 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq13 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq14 rfl) qq18
   have qq20 := @RankCircuits.Cash.Proof.normAtom ℝ qq12 (State.pot y)
   let qq21 := RankCircuits.Cash.Proof.pre (State.pot y) 1 RankCircuits.Cash.Proof.eps
   have qq22 := @RankCircuits.Cash.Proof.ajs ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq21) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have qq23 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq20 (@RankCircuits.Cash.Proof.normOne ℝ qq12) qq22
   have qq24 := @RankCircuits.Cash.Proof.normAtom ℝ qq12 (State.pot s.base)
   let qq25 := RankCircuits.Cash.Proof.pre (State.pot s.base) 1 RankCircuits.Cash.Proof.eps
   have qq26 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq27 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq21)) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq25)
   have qq28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq23 (RankCircuits.Cash.Proof.normNeg _ _ _ qq24 qq26) qq27
   have qq29 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq28 low
   let qq30 := RankCircuits.Cash.Proof.pre qq16 300 RankCircuits.Cash.Proof.eps
   have qq31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq30) rfl
   have qq32 := RankCircuits.Cash.Proof.preR qq16 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq21)
   have qq33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq32 rfl
   let qq34 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq30
   let qq35 := RankCircuits.Cash.Proof.pre qq16 300 qq21
   let qq36 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq35
   have qq37 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq31 qq33 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq34 qq36)
   have qq38 := RankCircuits.Cash.Proof.preR qq16 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq25)
   have qq39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq38 rfl
   let qq40 := RankCircuits.Cash.Proof.pre qq16 300 qq25
   have qq41 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.node qq34 qq36) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq40)
   have qq42 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq37 qq39 qq41
   have qq43 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq29 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq14 rfl) qq42
   let qq44 : ℝ := Nat.cast (SlotList.size b.coupons)
   let qq45 := qq16 ^ 300
   have qq46 := @RankCircuits.Cash.Rules.div_rule ℝ qq12 qq44 qq45
   have qq47 := @RankCircuits.Cash.Proof.normAtom ℝ qq12 (qq45⁻¹)
   let qq48 := RankCircuits.Cash.Proof.pre qq45⁻¹ 1 RankCircuits.Cash.Proof.eps
   have qq49 := RankCircuits.Cash.Proof.preL qq44 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq48)
   have qq50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq49 (@Eq.refl Bool true)
   have qq51 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq44) qq47 qq50
   have qq52 := @RankCircuits.Cash.Proof.normAtom ℝ qq12 (State.pot x)
   have qq53 := @RankCircuits.Cash.Proof.normAtom ℝ qq12 (Bill.claim (Bill.on b a) x.w)
   let qq54 := RankCircuits.Cash.Proof.pre (Bill.claim (Bill.on b a) x.w) 1 RankCircuits.Cash.Proof.eps
   have qq55 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq56 := RankCircuits.Cash.Proof.pre (State.pot x) 1 RankCircuits.Cash.Proof.eps
   let qq57 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq56
   let qq58 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq54
   have qq59 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq52 (RankCircuits.Cash.Proof.normNeg _ _ _ qq53 qq55) (@RankCircuits.Cash.Proof.aj ℝ qq12 qq57 qq58)
   let qq60 := RankCircuits.Cash.Proof.pre qq44 1 qq48
   have qq61 := @RankCircuits.Cash.Proof.ajs ℝ qq12 (RankCircuits.Cash.Proof.node qq57 qq58) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq60)
   have qq62 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq59 (Eq.trans qq46 qq51) qq61
   have qq63 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq64 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq62 (RankCircuits.Cash.Proof.normNeg _ _ _ qq20 qq63) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have qq65 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq64 pot
   have qq66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq32 rfl
   have qq67 := RankCircuits.Cash.Proof.preR qq16 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq56)
   have qq68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq67 rfl
   have qq69 := RankCircuits.Cash.Proof.preR qq16 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq54)
   have qq70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq69 rfl
   let qq71 := RankCircuits.Cash.Proof.pre qq16 300 qq56
   let qq72 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq71
   let qq73 := RankCircuits.Cash.Proof.pre qq16 300 qq54
   let qq74 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq73
   have qq75 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq68 qq70 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq72 qq74)
   have qq76 := @RankCircuits.Cash.Proof.preR ℝ _ qq16 qq60 RankCircuits.Cash.Proof.eps qq60 300 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq60)
   have qq77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq76 (@Eq.refl Bool true)
   let qq78 := RankCircuits.Cash.Proof.pre qq16 300 qq60
   let qq79 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq78
   let qq80 := RankCircuits.Cash.Proof.node qq72 qq74
   have qq81 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq77 qq75 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq79 qq80)
   let qq82 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq35
   have qq83 := @RankCircuits.Cash.Proof.aj ℝ qq12 qq82 (RankCircuits.Cash.Proof.node qq79 qq80)
   have qq84 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq66 qq81 qq83
   have qq85 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq65 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq14 rfl) qq84
   have qq86 := @RankCircuits.Cash.Proof.epsL ℝ qq12 RankCircuits.Cash.Proof.eps
   have qq87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq16 _ _ _ 1 1 qq86) rfl
   have qq88 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ qq16 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ qq16)) qq87
   have qq89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq16 _ _ _ 2 2 qq86) rfl
   have qq90 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq88 qq89
   have qq91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq16 _ _ _ 4 4 qq86) rfl
   have qq92 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq90 qq91
   have qq93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq16 _ _ _ 8 1 qq86) rfl
   have qq94 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq92 (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq16) qq93
   have qq95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq16 _ _ _ 9 9 qq86) rfl
   have qq96 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq94 qq95
   have qq97 := RankCircuits.Cash.Proof.preB qq16 _ _ _ 18 18 qq86
   have qq98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq97 rfl
   have qq99 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq96 qq98
   have qq100 := RankCircuits.Cash.Proof.preB qq16 _ _ _ 36 1 qq86
   have qq101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq100 rfl
   have qq102 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq99 (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq16) qq101
   have qq103 := RankCircuits.Cash.Proof.preB qq16 _ _ _ 37 37 qq86
   have qq104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq103 rfl
   have qq105 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq102 qq104
   have qq106 := RankCircuits.Cash.Proof.preB qq16 _ _ _ 74 1 qq86
   have qq107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq106 rfl
   have qq108 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq105 (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq16) qq107
   have qq109 := RankCircuits.Cash.Proof.preB qq16 _ _ _ 75 75 qq86
   have qq110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq109 rfl
   have qq111 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq108 qq110
   have qq112 := RankCircuits.Cash.Proof.preB qq16 _ _ _ 150 150 qq86
   have qq113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq112 rfl
   have qq114 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq111 qq113
   have qq115 := RankCircuits.Cash.Proof.preL qq16 _ _ _ 300 (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq48)
   have qq116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq115 rfl
   have qq117 := @RankCircuits.Cash.Proof.ajs ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq16 300 qq48)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have qq118 := Grains.Proof.invert _ _ _ _ _ qq114 qq47 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq14 rfl) qq116 qq117
   have qq119 := @RankCircuits.Cash.Proof.preR ℝ _ qq44 qq48 RankCircuits.Cash.Proof.eps qq48 1 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq48)
   let qq120 := RankCircuits.Cash.Proof.pre qq44 1 RankCircuits.Cash.Proof.eps
   have qq121 := @RankCircuits.Cash.Proof.preL ℝ _ qq16 qq48 qq120 qq60 300 qq119
   have qq122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq121 (@Eq.refl Bool true)
   have qq123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq120) (@Eq.refl Bool true)
   let qq124 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq120
   have qq125 := @RankCircuits.Cash.Proof.ajs ℝ qq12 qq124 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq78)
   have qq126 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq123 qq122 qq125
   have qq127 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq128 := RankCircuits.Cash.Proof.node qq124 qq72
   have qq129 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq12 qq72 qq124) (@RankCircuits.Cash.Proof.aj ℝ qq12 qq128 qq74)
   let qq130 := RankCircuits.Cash.Proof.node qq128 qq74
   have qq131 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq127 qq129 (@RankCircuits.Cash.Proof.azl ℝ qq12 qq130)
   have qq132 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq131 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq82 qq130)
   have qq133 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq85 (RankCircuits.Cash.Proof.heqMul _ _ _ qq118 qq126) qq132
   have qq134 := @RankCircuits.Cash.Proof.normAtom ℝ qq12 (weight P i)
   let qq135 := delta x.w a b.target
   have qq136 := @RankCircuits.Cash.Proof.epsL ℝ qq12 (RankCircuits.Cash.Proof.pre qq135 1 RankCircuits.Cash.Proof.eps)
   have qq137 := RankCircuits.Cash.Proof.preL (weight P i) _ _ _ 1 qq136
   have qq138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq137 (@Eq.refl Bool true)
   have qq139 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq134 (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq135) qq138
   have qq140 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq53 qq139 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have qq141 := @RankCircuits.Cash.Proof.normAtom ℝ qq12 (Bill.claim b x.w)
   let qq142 := RankCircuits.Cash.Proof.pre (Bill.claim b x.w) 1 RankCircuits.Cash.Proof.eps
   have qq143 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq142 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq144 := RankCircuits.Cash.Proof.normNeg _ _ _ qq141 qq143
   let qq145 := RankCircuits.Cash.Proof.pre (weight P i) 1 (RankCircuits.Cash.Proof.pre qq135 1 RankCircuits.Cash.Proof.eps)
   let qq146 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq145
   let qq147 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq142
   let qq148 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq54
   have qq149 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.node qq146 qq147) qq148
   have qq150 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq12 qq146 qq147) qq149
   have qq151 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq140 qq144 qq150
   have qq152 := Bill.recover (@State.sound P E W x) _ _ (State.Free.available free n f) few
   have qq153 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq151 qq152
   have qq154 := @RankCircuits.Cash.Proof.normAtom ℝ qq12 (SlotList.total (Bundle.slots a) toll)
   have qq155 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq52 qq154 (@RankCircuits.Cash.Proof.ajs ℝ _ qq57 _)
   let qq156 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq15
   have qq157 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.node qq156 qq146) qq57
   have qq158 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq12 qq156 qq146) qq157
   have qq159 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq155 qq139 qq158
   have qq160 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq161 := @RankCircuits.Cash.Proof.azl ℝ qq12 RankCircuits.Cash.Proof.z
   have qq162 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq163 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq145 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq164 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq15
   have qq165 := @RankCircuits.Cash.Proof.both ℝ _ qq156 qq146 qq164 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq145) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq162 qq163 qq161
   have qq166 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq165 qq160 qq161
   have qq167 := RankCircuits.Cash.Proof.normNeg _ _ _ qq159 qq166
   have qq168 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq12 q) qq167 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ qq164 _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ qq164 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have qq169 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq168 le
   let qq170 := RankCircuits.Cash.Proof.pre q 1 RankCircuits.Cash.Proof.eps
   let qq171 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq170
   have qq172 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq163 (@RankCircuits.Cash.Proof.azr ℝ qq12 qq171)
   have qq173 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq172 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq171 qq147)
   let qq174 := RankCircuits.Cash.Proof.node qq171 qq147
   have qq175 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq173 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq164 qq174)
   have qq176 := @RankCircuits.Cash.Proof.ajs ℝ qq12 qq148 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq56)
   have qq177 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.node qq164 qq174) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq56) qq148)
   have qq178 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq175 qq176 qq177
   have qq179 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq153 qq169 qq178
   have qq180 := RankCircuits.Cash.Proof.preR qq16 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq170)
   have qq181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq180 rfl
   have qq182 := RankCircuits.Cash.Proof.preR qq16 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq142)
   have qq183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq182 rfl
   let qq184 := RankCircuits.Cash.Proof.pre qq16 300 qq170
   let qq185 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq184
   let qq186 := RankCircuits.Cash.Proof.pre qq16 300 qq142
   let qq187 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq186
   have qq188 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq181 qq183 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq185 qq187)
   have qq189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq17 rfl
   let qq190 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq16 300 qq15)
   let qq191 := RankCircuits.Cash.Proof.node qq185 qq187
   have qq192 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq189 qq188 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq190 qq191)
   have qq193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq67 rfl
   have qq194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq69 rfl
   let qq195 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq71
   let qq196 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq73
   have qq197 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq193 qq194 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq195 qq196)
   have qq198 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.node qq190 qq191) (RankCircuits.Cash.Proof.node qq195 qq196)
   have qq199 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq192 qq197 qq198
   have qq200 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq179 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq14 rfl) qq199
   have qq201 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq202 := @RankCircuits.Cash.Proof.left1 ℝ _ qq124 qq72 qq195 RankCircuits.Cash.Proof.z qq124 qq201 (@RankCircuits.Cash.Proof.azr ℝ qq12 qq124)
   have qq203 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq204 := @RankCircuits.Cash.Proof.both ℝ _ qq128 qq74 qq195 qq196 qq124 RankCircuits.Cash.Proof.z qq124 qq202 qq203 (@RankCircuits.Cash.Proof.azr ℝ qq12 qq124)
   let qq205 := RankCircuits.Cash.Proof.node qq187 qq82
   have qq206 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq12 qq82 qq187) (@RankCircuits.Cash.Proof.aj ℝ qq12 qq185 qq205)
   let qq207 := RankCircuits.Cash.Proof.node qq185 qq205
   have qq208 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq206 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq190 qq207)
   have qq209 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.node qq190 qq207) qq124
   have qq210 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq208 qq204 qq209
   have qq211 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq133 qq200 qq210
   have qq212 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq170 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq213 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq12 q) qq212
   have qq214 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 RankCircuits.Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq215 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq12 2) qq214
   have qq216 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ qq24 qq141 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) qq215 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let qq217 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq142
   have qq218 := @RankCircuits.Cash.Proof.ajs ℝ qq12 qq217 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq170)
   let qq219 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq170) qq217
   have qq220 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) qq219
   have qq221 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq218 qq220
   have qq222 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) qq219) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq25)
   have qq223 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq221 qq222
   have qq224 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq216 qq213 qq223
   have qq226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq38 rfl
   have qq227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq30) rfl
   have qq228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq180 rfl
   have qq229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq182 rfl
   let qq230 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq184
   let qq231 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq186
   have qq232 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq228 qq229 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq230 qq231)
   let qq233 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq30
   let qq234 := RankCircuits.Cash.Proof.node qq230 qq231
   have qq235 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq227 qq232 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq233 qq234)
   let qq236 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq40
   have qq237 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.node qq233 qq234) qq236
   have qq238 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq235 qq226 qq237
   have qq240 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq184 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq241 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq186 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq242 := @RankCircuits.Cash.Proof.left0 ℝ _ qq187 qq82 qq231 RankCircuits.Cash.Proof.z qq82 qq241 (@RankCircuits.Cash.Proof.azl ℝ qq12 qq82)
   have qq243 := @RankCircuits.Cash.Proof.both ℝ _ qq185 qq205 qq230 qq231 RankCircuits.Cash.Proof.z qq82 qq82 qq240 qq242 (@RankCircuits.Cash.Proof.azl ℝ qq12 qq82)
   let qq244 := RankCircuits.Cash.Proof.node qq233 qq190
   have qq245 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq12 qq190 qq233) qq243 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq244 qq82)
   have qq246 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.node qq244 qq82) (RankCircuits.Cash.Proof.node qq236 qq124)
   have qq247 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq245 (@RankCircuits.Cash.Proof.ajs ℝ qq12 qq124 qq236) qq246
   have qq249 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq250 := @RankCircuits.Cash.Proof.aLeaf ℝ qq12 qq30 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq251 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq30
   have qq252 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq250 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq251 qq190)
   let qq253 := RankCircuits.Cash.Proof.node qq251 qq190
   have qq254 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq252 qq249 (@RankCircuits.Cash.Proof.azr ℝ qq12 qq253)
   have qq255 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq256 := @RankCircuits.Cash.Proof.right0 ℝ _ qq236 qq124 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq40) RankCircuits.Cash.Proof.z qq124 qq255 (@RankCircuits.Cash.Proof.azl ℝ qq12 qq124)
   have qq257 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq254 qq256 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq253 qq124)
   have qq260 := @RankCircuits.Cash.Rules.castNatPow ℝ qq12 (Scale.T P.s) 50
   have qq261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq16 _ _ _ 3 3 qq86) rfl
   have qq262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq16 _ _ _ 2 1 qq86) rfl
   have qq263 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq88 (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq16) qq262
   have qq264 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq263 qq261
   have qq265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq16 _ _ _ 6 6 qq86) rfl
   have qq266 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq264 qq265
   have qq267 := RankCircuits.Cash.Proof.preB qq16 _ _ _ 12 12 qq86
   have qq268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq267 rfl
   have qq269 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq266 qq268
   have qq270 := RankCircuits.Cash.Proof.preB qq16 _ _ _ 24 1 qq86
   have qq271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq270 rfl
   have qq272 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq269 (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq16) qq271
   have qq273 := RankCircuits.Cash.Proof.preB qq16 _ _ _ 25 25 qq86
   have qq274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq273 rfl
   have qq275 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq272 qq274
   have qq276 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq277 := @RankCircuits.Cash.Proof.normNeg ℝ _ qq44 qq124 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq120) (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq44) qq276
   have qq278 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq16 50 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq120)
   have qq279 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq260 qq275) qq277 qq278
   have qq280 := @RankCircuits.Cash.Proof.sendCmp ℝ qq12 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size b.coupons) (Scale.T P.s ^ 50 :) size
   have qq281 := RankCircuits.Cash.Proof.certify _ _ _ _ qq279 qq280
   have qq283 := @RankCircuits.Cash.Proof.epsR ℝ qq12 (RankCircuits.Cash.Proof.pre qq16 50 RankCircuits.Cash.Proof.eps)
   have qq284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq283 rfl
   have qq285 := RankCircuits.Cash.Proof.preB qq16 _ _ _ 50 250 qq86
   have qq286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq285 rfl
   have qq287 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq284 qq286 (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq251)
   have qq289 := Grains.Proof.step _ _ _ qq9 (@Grains.Proof.head _ qq16 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq8)) 0 250 _ 250 _ _ (Grains.Proof.nil qq16) rfl
   let qq290 := RankCircuits.Cash.Proof.pre qq16 250 RankCircuits.Cash.Proof.eps
   have qq291 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ qq6 qq7) (Grains.Proof.head _ _ _ _ qq8) 0 0 _ 250000000 RankCircuits.Cash.Proof.eps qq290 qq289 rfl
   have qq292 := Grains.Proof.step _ _ _ qq6 qq7 0 0 _ 16000000000 RankCircuits.Cash.Proof.eps qq290 qq291 rfl
   have qq293 := Grains.Proof.step _ _ _ qq5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 512000000000 RankCircuits.Cash.Proof.eps qq290 qq292 rfl
   have qq294 := Grains.Proof.step _ _ _ qq4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 16384000000000 RankCircuits.Cash.Proof.eps qq290 qq293 rfl
   have qq295 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) qq3 0 0 _ 16384000000000 RankCircuits.Cash.Proof.eps qq290 qq294 rfl
   let qq296 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq290
   have qq297 := Grains.Proof.repay 1000000 16384000000000 13 RankCircuits.Cash.Proof.eps qq290 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) qq296) (Grains.Proof.b_one 1000000 rfl) qq295 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq298 := @RankCircuits.Cash.Proof.hpos ℝ qq12 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have qq299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) qq86 rfl
   have qq300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq290) rfl
   have qq301 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ qq290)
   have qq302 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq299 qq300 qq301
   have qq303 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq297 qq298 qq302
   have qq304 := Grains.Proof.pre_pos _ 250 _ qq10 Grains.Proof.eps_pos
   have qq305 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ qq304 rfl
   have qq306 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq296
   have qq307 := @RankCircuits.Cash.Proof.aLeaf ℝ qq12 qq290 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have qq308 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq307 qq306
   have qq309 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq303 qq305 qq308
   have qq311 := fun (qq1 : ¬State.pot s.base + Bill.claim b x.w - 2 ≤ q) => have qq225 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq224 (@RankCircuits.Cash.Proof.negLE ℝ _ _ q qq1) :);
     have qq239 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq225 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq14 rfl) qq238 :);
     have qq248 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq211 qq239 qq247 :);
     have qq258 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq43 qq248 qq257 :);
     have qq259 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq19 qq258 (@RankCircuits.Cash.Proof.right0 ℝ _ qq253 qq124 _ qq251 _
     (@RankCircuits.Cash.Proof.right1 ℝ _ qq251 qq190 _ _ qq251 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ qq251)) (@RankCircuits.Cash.Proof.aj ℝ _ qq251 qq124)) :);
     have qq282 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq259 qq281 (@RankCircuits.Cash.Proof.both ℝ _ qq251 qq124 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ qq251 _) qq276
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have qq288 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq11 rfl) qq282 qq287 :);
     have qq310 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq288 qq309 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ qq296 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq290 _ _ (@Eq.refl Bool true)) qq161) :); (RankCircuits.Cash.Proof.hfalse qq310 :)
   exact Classical.byContradiction qq311)

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
