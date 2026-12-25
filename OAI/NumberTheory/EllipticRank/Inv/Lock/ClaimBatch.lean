-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import Mathlib.Algebra.BigOperators.Field

public import OAI.NumberTheory.EllipticRank.Inv.Lock.State

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

namespace Wallet

/-- One-coupon contribution. -/
def bid (w : P.Wallet) (d : Coupon P.C P.roll) (x : Bundle P.W d.src) : ℝ :=
  (P.s.L * (wr x - we x) - 2 * P.s.L * d.ask P.supply w.q x -
    d.S - P.s.fee d.src.vol) / (1 + P.s.disc)

end Wallet

namespace Bill

variable {ι : Type} [Fintype ι] (d : ι → Coupon P.C P.roll)
variable (accept : ∀ i, P.accept (d i)) (x : ∀ i, Bundle P.W (d i).src)

/-- Combine coupons on given targets into a bill on their juxtaposition. -/
@[implicit_reducible] def batch (d : ι → Coupon P.C P.roll)
    (accept : ∀ i, P.accept (d i)) (x : ∀ i, Bundle P.W (d i).src) : P.Bill where
  coupons := .ofFamily d
  accept := accept
  target := .pi x

theorem coupons_batch : (batch d accept x).coupons = .ofFamily d := rfl

theorem target_batch :
    (batch d accept x).target.l = .pi (fun i => (x i).l) := rfl

/-- Combined claim covers individual bids (ask subadditive). -/
theorem bid_batch {w : P.Wallet} (hw : Sound E w) (h : w.Has (Bundle.pi x).slots) :
    ∑ i, w.bid (d i) (x i) ≤ (batch d accept x).claim w := by
  simp only [bid, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]

  rw [← wr_pi, ← we_pi]
  unfold claim
  change
    (_ - 2 * P.s.L * (∑ i, (d i).ask P.supply w.q (x i)) - _ - _) / _ ≤
    (P.s.L * (wr (.pi x) - we (.pi x)) -
      2 * P.s.L * (Coupon.pi d).ask P.supply w.q (.pi x) -
      (∑ i, (d i).S) - (∑ i, P.s.fee (d i).src.vol)) / _
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := P.s.L
   have q3 := @Finite.of_fintype ι qi1
   let q4 := wr (Bundle.pi x)
   let q5 := we (Bundle.pi x)
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q7 := ∑ i, Coupon.ask (d i) (supply P) w.q (x i)
   let q8 := 1 + Scale.disc P.s
   let q9 := Coupon.ask (Coupon.pi d) (supply P) w.q (Bundle.pi x)
   let q10 := ∑ i, (d i).S
   let q11 := ∑ i, Scale.fee P.s (Shape.vol (d i).src)
   let q12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q13 := RankCircuits.Cash.Proof.pre q9 1 RankCircuits.Cash.Proof.eps
   have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q9) q14
   let q16 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
   have q17 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
   have q18 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q7) q15 q17
   have q19 := @RankCircuits.Cash.Proof.certify _ q12 RankCircuits.Cash.Proof.Kind.ge _ _ _ q18 (Sound.ask_pi hw _ _ h)
   have q20 := Grains.Proof.pos (⟨2, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q13) (@Eq.refl Bool true)
   have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q16) (@Eq.refl Bool true)
   have q23 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q13) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q16)
   have q24 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q21 q22 q23
   have q25 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q19 q20 q24
   have q26 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q27 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q26
   have q28 := Grains.Proof.lower _ _ _ q27 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q29 := Grains.Proof.lower _ _ _ q28 (@Grains.Proof.head _ q2 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q30 := Grains.Proof.pre_pos _ 1 _ q29 Grains.Proof.eps_pos
   let q31 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q32 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q31)
   have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
   let q34 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   have q35 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q34)
   have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q35 rfl
   let q37 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q31)
   let q38 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q34)
   have q39 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q33 q36 (@RankCircuits.Cash.Proof.aj ℝ q12 q37 q38)
   have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q41 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q5) q40
   have q42 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
   have q43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q4) q41 q42
   have q44 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q43 q39
   have q45 := @RankCircuits.Cash.Proof.epsL ℝ q12 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
   have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q45 rfl
   have q47 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q12 2) (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q46
   have q48 := @RankCircuits.Cash.Proof.preL ℝ _ q2 RankCircuits.Cash.Proof.eps q16 q16 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q16)
   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q48 (@Eq.refl Bool true)
   have q50 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q47 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q7) q49
   let q51 := RankCircuits.Cash.Proof.pre q2 1 q16
   have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q51 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q44 (RankCircuits.Cash.Proof.normNeg _ _ _ q50 q52) (@RankCircuits.Cash.Proof.left1 ℝ _ q37 q38 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q38 _) (@RankCircuits.Cash.Proof.aj ℝ _ q37 _))
   have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q55 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q10) q54
   let q56 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q51
   let q57 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps)
   let q58 := RankCircuits.Cash.Proof.node q57 q56
   have q59 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q12 q56 q57) (@RankCircuits.Cash.Proof.aj ℝ q12 q38 q58)
   let q60 := RankCircuits.Cash.Proof.node q38 q58
   have q61 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q59 (@RankCircuits.Cash.Proof.aj ℝ q12 q37 q60)
   have q62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q53 q55 q61
   let q63 := RankCircuits.Cash.Proof.pre q11 1 RankCircuits.Cash.Proof.eps
   have q64 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q65 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q11) q64
   let q66 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q63
   have q67 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q66 q37) q60
   have q68 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q12 q37 q66) q67
   have q69 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q62 q65 q68
   let q70 := q8⁻¹
   let q71 := RankCircuits.Cash.Proof.pre q70 1 RankCircuits.Cash.Proof.eps
   have q72 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q71)
   have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q72) (@Eq.refl Bool true)
   have q74 := RankCircuits.Cash.Proof.preL q11 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q71)
   have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q74 (@Eq.refl Bool true)
   let q76 := RankCircuits.Cash.Proof.pre q11 1 q71
   let q77 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q76
   let q78 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q4 1 q71)
   let q79 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q78
   have q80 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q75 q73 (@RankCircuits.Cash.Proof.aj ℝ q12 q77 q79)
   have q81 := RankCircuits.Cash.Proof.preL q10 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q71)
   have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q81 (@Eq.refl Bool true)
   have q83 := RankCircuits.Cash.Proof.preR q70 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q16)
   let q84 := RankCircuits.Cash.Proof.pre q70 1 q16
   have q85 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q16 q71 q84 1 q83
   have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q85 (@Eq.refl Bool true)
   let q87 := RankCircuits.Cash.Proof.pre q10 1 q71
   let q88 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q87
   let q89 := RankCircuits.Cash.Proof.pre q2 1 q84
   let q90 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q89
   have q91 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q82 q86 (@RankCircuits.Cash.Proof.ajs ℝ q12 q88 q90)
   have q92 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q71)
   have q93 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q34 q71 (RankCircuits.Cash.Proof.pre q5 1 q71) 1 q92
   have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q93 (@Eq.refl Bool true)
   let q95 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q5 1 q71)
   have q96 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q95) (RankCircuits.Cash.Proof.node q90 q88)
   have q97 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q94 q91 q96
   have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q80 q97 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q99 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q69 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q70) q98
   have q100 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q8) q99
   have q101 := @RankCircuits.Cash.Proof.preL ℝ _ q2 RankCircuits.Cash.Proof.eps q13 q13 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q13)
   have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q101 (@Eq.refl Bool true)
   have q103 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q47 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q9) q102
   let q104 := RankCircuits.Cash.Proof.pre q2 1 q13
   have q105 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q104 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q106 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normMul ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q43 q39) (RankCircuits.Cash.Proof.normNeg _ _ _ q103 q105)
     (@RankCircuits.Cash.Proof.left0 ℝ _ q37 q38 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q37 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q38))
   have q107 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q106 q55 (@RankCircuits.Cash.Proof.left1 ℝ _ _ q38 q57 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q38 q57) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q108 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q107 q65 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q66 _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q37 q66 _ _ (@RankCircuits.Cash.Proof.ajs ℝ q12 q37 q66)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q109 := RankCircuits.Cash.Proof.preL q9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q71)
   have q110 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q13 q71 (RankCircuits.Cash.Proof.pre q9 1 q71) 1 q109
   have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q110 (@Eq.refl Bool true)
   let q112 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 1 q71)
   let q113 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q112
   have q114 := @RankCircuits.Cash.Proof.aj ℝ q12 q113 (RankCircuits.Cash.Proof.node q77 q79)
   have q115 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q111 q80 q114
   have q116 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q115 (@RankCircuits.Cash.Proof.mulL ℝ _ q38 q57 _ _ q88 _ q94 q82 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q88)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q117 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q108 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q70) q116
   have q118 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q8) q117
   have q119 := @RankCircuits.Cash.Proof.azl ℝ q12 RankCircuits.Cash.Proof.z
   have q120 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q112 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q121 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q123 := @RankCircuits.Cash.Proof.both ℝ _ q77 q79 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q76) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q78) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q121 q122 q119
   have q124 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q120 q123 q119
   have q125 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q126 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q127 := @RankCircuits.Cash.Proof.both ℝ _ q88 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q95) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q87) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ q95) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q125 q126 q119
   have q128 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q124 q127 q119
   let q129 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q112
   have q130 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q123 (@RankCircuits.Cash.Proof.azr ℝ q12 q129)
   have q131 := @RankCircuits.Cash.Proof.left1 ℝ _ q90 q88 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q87) RankCircuits.Cash.Proof.z q90 q125 (@RankCircuits.Cash.Proof.azr ℝ q12 q90)
   have q132 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q131 q126 (@RankCircuits.Cash.Proof.azr ℝ q12 q90)
   have q133 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q130 q132 (@RankCircuits.Cash.Proof.aj ℝ q12 q129 q90)
   have q134 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q100 (RankCircuits.Cash.Proof.normNeg _ _ _ q118 q128) q133
   let q137 : ℝ := Nat.cast P.s.l
   let q138 := q137⁻¹
   let q139 := RankCircuits.Cash.Proof.pre q138 1 RankCircuits.Cash.Proof.eps
   have q140 := Grains.Proof.pre_pos _ 1 _ q28 Grains.Proof.eps_pos
   let q141 := RankCircuits.Cash.Proof.pre q137 1 RankCircuits.Cash.Proof.eps
   have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q141) rfl
   have q143 := RankCircuits.Cash.Proof.preR q137 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q139)
   have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q143 rfl
   let q145 := RankCircuits.Cash.Proof.pre q137 1 q139
   have q146 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q141) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q145)
   have q147 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q142 q144 q146
   have q149 := RankCircuits.Cash.Proof.preL q137 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q139)
   have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q149 rfl
   let q151 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q145
   have q152 := @RankCircuits.Cash.Proof.ajs ℝ q12 q151 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q153 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q137) (@RankCircuits.Cash.Proof.normAtom ℝ q12 q138) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q140 rfl) q150 q152
   have q154 := @RankCircuits.Cash.Proof.epsL ℝ q12 RankCircuits.Cash.Proof.eps
   have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q154 rfl
   have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q145) (@Eq.refl Bool true)
   have q157 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q151
   have q158 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q151 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q151 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q151) q155 q156 q157
   have q160 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q161 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q160 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q140 rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q162 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q163 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q141 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q164 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q162 q163 q119
   have q166 := fun (q136 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q139))) =>
     have q148 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q136 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q140 rfl) q147 :); have q159 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q148
     (RankCircuits.Cash.Proof.heqMul _ _ _ q153 q158) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q151 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q151 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q145 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q165 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q159 q161 q164 :);
     (RankCircuits.Cash.Proof.hfalse q165 :)
   have q167 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q168 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q139 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q169 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q167 q168 q119
   have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q112) (@Eq.refl Bool true)
   have q171 := @RankCircuits.Cash.Proof.preR ℝ _ q138 q71 RankCircuits.Cash.Proof.eps q71 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q71)
   let q172 := RankCircuits.Cash.Proof.pre q138 1 q71
   have q173 := @RankCircuits.Cash.Proof.preL ℝ _ q9 q71 q139 q172 1 q171
   have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q173) rfl
   let q175 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 1 q172)
   have q176 := @RankCircuits.Cash.Proof.aj ℝ q12 q129 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q175)
   have q177 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q170 q174 q176
   have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q89) (@Eq.refl Bool true)
   have q179 := @RankCircuits.Cash.Proof.preR ℝ _ q138 q84 RankCircuits.Cash.Proof.eps q84 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q84)
   have q180 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q84 q139 (RankCircuits.Cash.Proof.pre q138 1 q84) 1 q179
   have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q180 (@Eq.refl Bool true)
   let q182 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q138 1 q84)
   have q183 := @RankCircuits.Cash.Proof.ajs ℝ q12 q90 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q182)
   have q184 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q178 q181 q183
   have q185 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q177 q184 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q187 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q12) (@RankCircuits.Cash.Proof.normAtom ℝ q12 q138) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q71) rfl
   have q189 := RankCircuits.Cash.Proof.preL q138 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q71)
   have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q189 (@Eq.refl Bool true)
   let q191 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71
   let q192 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q172
   have q193 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q188 q190 (@RankCircuits.Cash.Proof.ajs ℝ q12 q191 q192)
   have q194 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.node q192 q191) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q195 := Grains.Proof.invert _ _ _ _ _ q187 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q70) (Grains.Proof.of_neg_false _ _ q169 q166) q193 q194
   have q196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q104) (@Eq.refl Bool true)
   have q197 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q172 RankCircuits.Cash.Proof.eps q172 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q172)
   have q198 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q172 q13 (RankCircuits.Cash.Proof.pre q9 1 q172) 1 q197
   have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q198 (@Eq.refl Bool true)
   have q200 := RankCircuits.Cash.Proof.preR q9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q71)
   have q201 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q71 q13 (RankCircuits.Cash.Proof.pre q9 1 q71) 1 q200
   have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q201 (@Eq.refl Bool true)
   let q203 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q175
   have q204 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q199 q202 (@RankCircuits.Cash.Proof.ajs ℝ q12 q203 q113)
   let q205 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q104
   have q206 := @RankCircuits.Cash.Proof.ajs ℝ q12 q205 (RankCircuits.Cash.Proof.node q113 q203)
   have q207 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q196 q204 q206
   have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q51) (@Eq.refl Bool true)
   have q209 := RankCircuits.Cash.Proof.preL q70 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q16)
   have q210 := @RankCircuits.Cash.Proof.preL ℝ _ q138 q71 q16 q84 1 q209
   have q211 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q172 q16 (RankCircuits.Cash.Proof.pre q138 1 q84) 1 q210
   have q212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q211 (@Eq.refl Bool true)
   have q213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q209) rfl
   let q214 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q182
   let q215 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q89
   have q216 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q212 q213 (@RankCircuits.Cash.Proof.aj ℝ q12 q214 q215)
   have q217 := @RankCircuits.Cash.Proof.ajs ℝ q12 q56 (RankCircuits.Cash.Proof.node q214 q215)
   have q218 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q208 q216 q217
   have q219 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q207 q218 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q220 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q112 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q221 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q175 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q222 := @RankCircuits.Cash.Proof.both ℝ _ q129 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q175) q113 q203 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q220 q221 q119
   have q223 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q222 (@RankCircuits.Cash.Proof.azl ℝ q12 q205)
   have q224 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q182 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q225 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q89 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q226 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q182) q90 q214 q215 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q224 q225 q119
   have q227 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q226 (@RankCircuits.Cash.Proof.azl ℝ q12 q56)
   have q228 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q223 q227 (@RankCircuits.Cash.Proof.aj ℝ q12 q205 q56)
   have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q101 rfl
   have q231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q48 rfl
   have q232 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q13) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q16) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
     (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)) q205 q56 (RankCircuits.Cash.Proof.node q205 q56) q230 q231 (@RankCircuits.Cash.Proof.aj ℝ q12 q205 q56)
   have q235 := fun (q1 : ¬(q2 * (q4 - q5) - 2 * q2 * q7 - ∑ x, (d x).S - ∑ x, Scale.fee P.s (Shape.vol (d x).src)) / q8 ≤ (q2 * (q4 - q5) - 2 * q2 * q9 - q10 - q11) / q8) =>
     have q135 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q134 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q186 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q135
     (Grains.Proof.of_neg_false _ _ q169 q166) q185 :); have q229 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q186 (RankCircuits.Cash.Proof.heqMul _ _ _ q195 q219) q228 :);
     have q233 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q30 rfl) q229 q232 :); have q234 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q25 q233
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q13 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q16 _ _ (@Eq.refl Bool true)) q119) :); (RankCircuits.Cash.Proof.hfalse q234 :)
   exact Classical.byContradiction q235)

def void (P : Palette) : P.Bill :=
  batch (fun i : Empty => Empty.elim i) (fun i => Empty.elim i) (fun i => Empty.elim i)

theorem void_owned : (void P).Owned := by
  simp only [Owned,void,_root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Bill.target_batch, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Bill.coupons_batch, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi]
  intro i; cases i

theorem void_length : (void P).coupons.size = 0 := Fintype.card_empty

theorem void_has (w : P.Wallet) : w.Has (void P).target.slots := by
  apply has_native
  simp only [void,_root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Bill.target_batch, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Bill.coupons_batch, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi]
  intro i; cases i

theorem void_claim {w : P.Wallet} (hw : Sound E w) : 0 ≤ (void P).claim w := by
  refine le_trans ?_ (bid_batch _ _ _ hw (void_has w))
  simp

end Bill

/-- Zero-cost start with empty bill. -/
theorem Bank.begin (W : Bank E) : ∃ x : State W, x.pot ≤ 0 := by
  obtain ⟨w,good,ink,spent⟩ := W.start
  let x : State W := ⟨w,good,by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                 have q3 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q2
                                 have q4 := Grains.Proof.lower _ _ _ q3 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                 have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                 have q6 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                 have q7 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                 have q8 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q5 q6) (Grains.Proof.head _ _ _ _ q7)
                                 have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q7))
                                 have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q7)))
                                 have q11 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q7)))
                                 have q12 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q7)))
                                 have q13 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q10 q11) (Grains.Proof.head _ _ _ _ q12)
                                 have q14 := Grains.Proof.pre_pos _ 1 _ q13 Grains.Proof.eps_pos
                                 let q15 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 have q16 := @RankCircuits.Cash.Proof.normAtom ℝ q15 (Scale.H P.s)
                                 have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 (RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q18 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre w.ink 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                   (RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 RankCircuits.Cash.Proof.eps))
                                 have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 w.ink) (RankCircuits.Cash.Proof.normNeg _ _ _ q16 q17) q18
                                 have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 (RankCircuits.Cash.Proof.pre w.ink 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q22 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 w.ink) q21
                                 have q23 := @RankCircuits.Cash.Proof.azl ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre w.ink 1 RankCircuits.Cash.Proof.eps))
                                 have q24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q15) q22 q23
                                 have q25 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q24 ink
                                 have q26 := @RankCircuits.Cash.Proof.epsR ℝ q15 (RankCircuits.Cash.Proof.pre w.ink 1 RankCircuits.Cash.Proof.eps)
                                 have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                                 have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q26 rfl
                                 have q29 := RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q25 q27) q28
                                 have q31 := @RankCircuits.Cash.Proof.epsR ℝ q15 (RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 RankCircuits.Cash.Proof.eps)
                                 have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q31 rfl
                                 have q34 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                 have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q37 := fun (q1 : ¬w.ink ≤ Scale.H P.s) => have q20 := (@RankCircuits.Cash.Proof.certify _ q15 RankCircuits.Cash.Proof.Kind.gt _ _ _ q19 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                   have q30 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q20 q29 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                   have q33 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q14 rfl) q30 q32 :); have q36 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q33 q34 q35 :);
                                   (RankCircuits.Cash.Proof.hfalse q36 :)
                                 exact Classical.byContradiction q37),.void _,by (set_option backward.isDefEq.respectTransparency false in
                                                                                  have q2 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                                  have q3 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q2
                                                                                  have q4 := Grains.Proof.lower _ _ _ q3 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                                  have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                    (Scale.grain P.s)))))
                                                                                  have q6 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                    (Scale.grain P.s)))))
                                                                                  have q7 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                    (Scale.grain P.s)))))
                                                                                  have q8 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q5 q6) (Grains.Proof.head _ _ _ _ q7)
                                                                                  have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q7))
                                                                                  have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q7)))
                                                                                  have q11 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q7)))
                                                                                  have q12 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q7)))
                                                                                  have q13 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q10 q11) (Grains.Proof.head _ _ _ _ q12)
                                                                                  have q14 := Grains.Proof.pre_pos _ 1 _ q13 Grains.Proof.eps_pos
                                                                                  let q15 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                  have q16 := @RankCircuits.Cash.Proof.normAtom ℝ q15 (Nat.cast (SlotList.size (Bill.void P).coupons))
                                                                                  have q17 := @RankCircuits.Cash.Proof.normAtom ℝ q15 (Scale.H P.s)
                                                                                  have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 (RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q19 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size
                                                                                    (Bill.void P).coupons)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                    (Scale.H P.s) 1 RankCircuits.Cash.Proof.eps))
                                                                                  have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q16 (RankCircuits.Cash.Proof.normNeg _ _ _ q17 q18) q19
                                                                                  have q22 := @RankCircuits.Cash.Proof.sendCmp ℝ q15 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.eq (SlotList.size
                                                                                    (Bill.void P).coupons) 0 (@Bill.void_length P)
                                                                                  have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Bill.void P).coupons)) 1 RankCircuits.Cash.Proof.eps)
                                                                                    (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q24 := @RankCircuits.Cash.Proof.azl ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size
                                                                                    (Bill.void P).coupons)) 1 RankCircuits.Cash.Proof.eps))
                                                                                  have q25 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ q15) (RankCircuits.Cash.Proof.normNeg _ _ _ q16 q23) q24
                                                                                  have q26 := @RankCircuits.Cash.Proof.epsR ℝ q15 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Bill.void P).coupons)) 1 RankCircuits.Cash.Proof.eps)
                                                                                  have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q26 (@Eq.refl Bool true)
                                                                                  have q28 := RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q25 q22) q27
                                                                                  have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q26 rfl
                                                                                  have q31 := @RankCircuits.Cash.Proof.epsR ℝ q15 (RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 RankCircuits.Cash.Proof.eps)
                                                                                  have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q31 rfl
                                                                                  have q34 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                                                  have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q37 := fun (q1 : ¬Nat.cast (SlotList.size (Bill.void P).coupons) ≤ Scale.H P.s) =>
                                                                                    have q21 := (@RankCircuits.Cash.Proof.certify _ q15 RankCircuits.Cash.Proof.Kind.gt _ _ _ q20 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                                                    have q30 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q21 (RankCircuits.Cash.Proof.heqMul _ _ _ q28 q29) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q23
                                                                                    (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q33 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
                                                                                    (⟨1, 0, 0⟩) _ q14 rfl) q30 q32 :); have q36 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q33 q34 q35 :); (RankCircuits.Cash.Proof.hfalse q36 :)
                                                                                  exact Classical.byContradiction q37),
    Bill.void_owned,Bill.void_has w⟩

  refine ⟨x,?_⟩
  simp only [State.pot,x,spent,ink,Bill.void_length]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q3 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (Bill.void_claim (sound _ good))
   have q4 := @RankCircuits.Cash.Rules.div_rule ℝ q2 (0 + Nat.cast 0) ((Nat.cast (Scale.T P.s) ^ 300 : ℝ) :)
   have q5 := Eq.trans q4 (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.normNatZero ℝ _)
     (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.mzl ℝ _ _))
   have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Bill.claim (Bill.void P) w)
   have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Bill.claim (Bill.void P) w) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q8 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Bill.claim (Bill.void P) w) 1 RankCircuits.Cash.Proof.eps))
   have q9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q6 q7) q8
   have q10 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Bill.claim (Bill.void P) w) 1 RankCircuits.Cash.Proof.eps))
   have q11 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q9 q5 q10
   have q12 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
   have q13 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q12
   have q14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q11 q13 q10
   have q17 := fun (q1 : (¬0 - Bill.claim (Bill.void P) w + (0 + Nat.cast 0) / Nat.cast (Scale.T P.s) ^ 300 ≤ 0 :)) => have q15 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q14
     (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); (RankCircuits.Cash.Proof.hfalse (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q3 q15 q7) :)
   exact Classical.byContradiction q17)

end OAI.NumberTheory.EllipticRank.Inv.Palette
