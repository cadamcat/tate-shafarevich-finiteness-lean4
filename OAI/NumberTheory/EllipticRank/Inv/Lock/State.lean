-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

public import OAI.NumberTheory.EllipticRank.Inv.Lock.Geometry
public import OAI.NumberTheory.EllipticRank.Inv.Price.BatchAsk

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

namespace Bill

/-- Conservative claim amount. Discounting will leave slack to charge
discrepancy per fast execution step. -/
def claim (b : P.Bill) (w : P.Wallet) : ℝ :=
  (P.s.L * (wr b.target - we b.target) -
    2 * P.s.L * b.ticket.ask P.supply w.q b.target - b.ticket.S - b.fee) / (1 + P.s.disc)

theorem claim_mono {w w' : P.Wallet} (b : P.Bill)
    (le : b.ticket.ask P.supply w'.q b.target ≤ b.ticket.ask P.supply w.q b.target) :
    b.claim w ≤ b.claim w' := by unfold claim; (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := P.s.L
                                                let q3 := wr b.target
                                                let q4 := we b.target
                                                let q5 := q2 * (q3 - q4)
                                                have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                let q7 := Coupon.ask (ticket b) (supply P) w.q b.target
                                                let q8 := (ticket b).S
                                                let q9 := 1 + Scale.disc P.s
                                                let q10 := Coupon.ask (ticket b) (supply P) w'.q b.target
                                                let q11 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                let q12 := RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps
                                                have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q14 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q10) q13
                                                let q15 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
                                                have q16 := @RankCircuits.Cash.Proof.ajs ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                                                have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q7) q14 q16
                                                have q18 := @RankCircuits.Cash.Proof.certify _ q11 RankCircuits.Cash.Proof.Kind.ge _ _ _ q17 le
                                                have q19 := Grains.Proof.pos (⟨2, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q12) (@Eq.refl Bool true)
                                                have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q15) (@Eq.refl Bool true)
                                                have q22 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q12) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q15)
                                                have q23 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q20 q21 q22
                                                have q24 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q18 q19 q23
                                                have q25 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                have q26 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q25
                                                have q27 := Grains.Proof.lower _ _ _ q26 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                have q28 := Grains.Proof.lower _ _ _ q27 (@Grains.Proof.head _ q2 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                have q29 := Grains.Proof.pre_pos _ 1 _ q28 Grains.Proof.eps_pos
                                                let q30 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                                have q31 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q30)
                                                have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                                let q33 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                                                have q34 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q33)
                                                have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q34 rfl
                                                let q36 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q30)
                                                let q37 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q33)
                                                have q38 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q32 q35 (@RankCircuits.Cash.Proof.aj ℝ q11 q36 q37)
                                                have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q40 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q4) q39
                                                have q41 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q33)
                                                have q42 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q3) q40 q41
                                                have q43 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2) q42 q38
                                                have q44 := @RankCircuits.Cash.Proof.epsL ℝ q11 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
                                                have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q44 rfl
                                                have q46 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q11 2) (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2) q45
                                                have q47 := @RankCircuits.Cash.Proof.preL ℝ _ q2 RankCircuits.Cash.Proof.eps q15 q15 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q15)
                                                have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q47 (@Eq.refl Bool true)
                                                have q49 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q46 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q7) q48
                                                let q50 := RankCircuits.Cash.Proof.pre q2 1 q15
                                                have q51 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q50 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                have q52 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q43 (RankCircuits.Cash.Proof.normNeg _ _ _ q49 q51) (@RankCircuits.Cash.Proof.left1 ℝ _ q36 q37 _ _ _
                                                  (@RankCircuits.Cash.Proof.aj ℝ _ q37 _) (@RankCircuits.Cash.Proof.aj ℝ _ q36 _))
                                                let q53 := RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps
                                                have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q55 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q8) q54
                                                let q56 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q50
                                                have q57 := @RankCircuits.Cash.Proof.ajs ℝ q11 q56 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53)
                                                let q58 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53) q56
                                                have q59 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q57 (@RankCircuits.Cash.Proof.aj ℝ q11 q37 q58)
                                                have q60 := @RankCircuits.Cash.Proof.aj ℝ q11 q36 (RankCircuits.Cash.Proof.node q37 q58)
                                                have q61 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q52 q55 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q59 q60)
                                                have q62 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre (fee b) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q63 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 (fee b)) q62
                                                have q64 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q61 q63 (@RankCircuits.Cash.Proof.left0 ℝ _ q36 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q36 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                let q65 := q9⁻¹
                                                let q66 := RankCircuits.Cash.Proof.pre q65 1 RankCircuits.Cash.Proof.eps
                                                have q67 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q66)
                                                have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q67) (@Eq.refl Bool true)
                                                have q69 := RankCircuits.Cash.Proof.preL (fee b) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q66)
                                                have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q69 (@Eq.refl Bool true)
                                                let q71 := RankCircuits.Cash.Proof.pre (fee b) 1 q66
                                                let q72 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q71
                                                let q73 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q3 1 q66)
                                                let q74 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q73
                                                have q75 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q70 q68 (@RankCircuits.Cash.Proof.aj ℝ q11 q72 q74)
                                                have q76 := RankCircuits.Cash.Proof.preL q8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q66)
                                                have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q76 (@Eq.refl Bool true)
                                                have q78 := RankCircuits.Cash.Proof.preR q65 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q15)
                                                let q79 := RankCircuits.Cash.Proof.pre q65 1 q15
                                                have q80 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q15 q66 q79 1 q78
                                                have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q80 (@Eq.refl Bool true)
                                                let q82 := RankCircuits.Cash.Proof.pre q8 1 q66
                                                let q83 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q82
                                                let q84 := RankCircuits.Cash.Proof.pre q2 1 q79
                                                let q85 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q84
                                                have q86 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q77 q81 (@RankCircuits.Cash.Proof.ajs ℝ q11 q83 q85)
                                                have q87 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q66)
                                                let q88 := RankCircuits.Cash.Proof.pre q4 1 q66
                                                have q89 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q33 q66 q88 1 q87
                                                have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q89 (@Eq.refl Bool true)
                                                let q91 := RankCircuits.Cash.Proof.pre q2 1 q88
                                                let q92 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q91
                                                let q93 := RankCircuits.Cash.Proof.node q85 q83
                                                have q94 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q90 q86 (@RankCircuits.Cash.Proof.ajs ℝ q11 q92 q93)
                                                have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q75 q94 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                have q96 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q64 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q65) q95
                                                have q97 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q9) q96
                                                have q98 := @RankCircuits.Cash.Proof.preL ℝ _ q2 RankCircuits.Cash.Proof.eps q12 q12 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q12)
                                                have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q98 (@Eq.refl Bool true)
                                                have q100 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q46 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q10) q99
                                                let q101 := RankCircuits.Cash.Proof.pre q2 1 q12
                                                have q102 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q101 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                have q103 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q43 (RankCircuits.Cash.Proof.normNeg _ _ _ q100 q102) (@RankCircuits.Cash.Proof.left0 ℝ _ q36 q37 _ _ _
                                                  (@RankCircuits.Cash.Proof.ajs ℝ _ q36 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q37))
                                                have q104 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q103 q55 (@RankCircuits.Cash.Proof.left1 ℝ _ _ q37 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q37 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                have q105 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q104 q63 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q36 _ _ _
                                                  (@RankCircuits.Cash.Proof.ajs ℝ _ q36 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                have q106 := RankCircuits.Cash.Proof.preL q10 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q66)
                                                let q107 := RankCircuits.Cash.Proof.pre q10 1 q66
                                                have q108 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q12 q66 q107 1 q106
                                                have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q108 (@Eq.refl Bool true)
                                                let q110 := RankCircuits.Cash.Proof.pre q2 1 q107
                                                let q111 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q110
                                                have q112 := @RankCircuits.Cash.Proof.aj ℝ q11 q111 (RankCircuits.Cash.Proof.node q72 q74)
                                                have q113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q109 q75 q112
                                                have q114 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q113 (@RankCircuits.Cash.Proof.mulL ℝ _ q37 _ _ q92 q83 _ q90 q77 (@RankCircuits.Cash.Proof.ajs ℝ _ q92 q83))
                                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                have q115 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q105 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q65) q114
                                                have q116 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q9) q115
                                                have q117 := @RankCircuits.Cash.Proof.azl ℝ q11 RankCircuits.Cash.Proof.z
                                                have q118 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q110 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q120 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q121 := @RankCircuits.Cash.Proof.both ℝ _ q72 q74 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71) (RankCircuits.Cash.Proof.leaf
                                                  ⟨0, 1, 0⟩ q73) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q119 q120 q117
                                                have q122 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q118 q121 q117
                                                have q123 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q124 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q91 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                let q125 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q82
                                                let q126 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q91
                                                have q127 := @RankCircuits.Cash.Proof.both ℝ _ q83 q92 q125 q126 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q123 q124 q117
                                                have q128 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q122 q127 q117
                                                have q129 := @RankCircuits.Cash.Proof.left1 ℝ _ q85 q83 q125 RankCircuits.Cash.Proof.z q85 q123 (@RankCircuits.Cash.Proof.azr ℝ q11 q85)
                                                have q130 := @RankCircuits.Cash.Proof.both ℝ _ q93 q92 q125 q126 q85 RankCircuits.Cash.Proof.z q85 q129 q124 (@RankCircuits.Cash.Proof.azr ℝ q11 q85)
                                                let q131 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q110
                                                have q132 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q121 (@RankCircuits.Cash.Proof.azr ℝ q11 q131)
                                                have q133 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q132 q130 (@RankCircuits.Cash.Proof.aj ℝ q11 q131 q85)
                                                have q134 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q97 (RankCircuits.Cash.Proof.normNeg _ _ _ q116 q128) q133
                                                let q137 : ℝ := Nat.cast P.s.l
                                                let q138 := q137⁻¹
                                                let q139 := RankCircuits.Cash.Proof.pre q138 1 RankCircuits.Cash.Proof.eps
                                                have q140 := Grains.Proof.pre_pos _ 1 _ q27 Grains.Proof.eps_pos
                                                let q141 := RankCircuits.Cash.Proof.pre q137 1 RankCircuits.Cash.Proof.eps
                                                have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q141) rfl
                                                have q143 := RankCircuits.Cash.Proof.preR q137 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q139)
                                                have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q143 rfl
                                                let q145 := RankCircuits.Cash.Proof.pre q137 1 q139
                                                have q146 := @RankCircuits.Cash.Proof.ajs ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q141) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q145)
                                                have q147 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q142 q144 q146
                                                have q149 := RankCircuits.Cash.Proof.preL q137 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q139)
                                                have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q149 rfl
                                                let q151 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q145
                                                have q152 := @RankCircuits.Cash.Proof.ajs ℝ q11 q151 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                have q153 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q137) (@RankCircuits.Cash.Proof.normAtom ℝ q11 q138) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q140 rfl) q150 q152
                                                have q154 := @RankCircuits.Cash.Proof.epsL ℝ q11 RankCircuits.Cash.Proof.eps
                                                have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q154 rfl
                                                have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q145) (@Eq.refl Bool true)
                                                have q157 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q151
                                                have q158 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q151 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                  (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q151 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                  ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q151) q155 q156 q157
                                                have q160 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                have q161 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q160 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q140 rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                have q162 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q163 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q141 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q164 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q162 q163 q117
                                                have q166 := fun (q136 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                  (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q139))) => have q148 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q136 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q140 rfl) q147 :);
                                                  have q159 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q148 (RankCircuits.Cash.Proof.heqMul _ _ _ q153 q158) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q151 _ _ _
                                                  (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q151 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q145 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q165 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q159 q161 q164 :);
                                                  (RankCircuits.Cash.Proof.hfalse q165 :)
                                                have q167 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q168 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q139 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q169 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q167 q168 q117
                                                have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q110) (@Eq.refl Bool true)
                                                have q171 := @RankCircuits.Cash.Proof.preR ℝ _ q138 q66 RankCircuits.Cash.Proof.eps q66 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q66)
                                                let q172 := RankCircuits.Cash.Proof.pre q138 1 q66
                                                have q173 := @RankCircuits.Cash.Proof.preL ℝ _ q10 q66 q139 q172 1 q171
                                                have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q173) rfl
                                                let q175 := RankCircuits.Cash.Proof.pre q10 1 q172
                                                let q176 := RankCircuits.Cash.Proof.pre q2 1 q175
                                                let q177 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q176
                                                have q178 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q170 q174 (@RankCircuits.Cash.Proof.aj ℝ q11 q131 q177)
                                                have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q84) (@Eq.refl Bool true)
                                                have q180 := @RankCircuits.Cash.Proof.preR ℝ _ q138 q79 RankCircuits.Cash.Proof.eps q79 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q79)
                                                let q181 := RankCircuits.Cash.Proof.pre q138 1 q79
                                                have q182 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q79 q139 q181 1 q180
                                                have q183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q182 (@Eq.refl Bool true)
                                                let q184 := RankCircuits.Cash.Proof.pre q2 1 q181
                                                let q185 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q184
                                                have q186 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q179 q183 (@RankCircuits.Cash.Proof.ajs ℝ q11 q85 q185)
                                                have q187 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q178 q186 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                have q189 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q11) (@RankCircuits.Cash.Proof.normAtom ℝ q11 q138) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q66) rfl
                                                have q191 := RankCircuits.Cash.Proof.preL q138 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q66)
                                                have q192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q191 (@Eq.refl Bool true)
                                                let q193 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q66
                                                let q194 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q172
                                                have q195 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q190 q192 (@RankCircuits.Cash.Proof.ajs ℝ q11 q193 q194)
                                                have q196 := @RankCircuits.Cash.Proof.ajs ℝ q11 (RankCircuits.Cash.Proof.node q194 q193) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                have q197 := Grains.Proof.invert _ _ _ _ _ q189 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q65) (Grains.Proof.of_neg_false _ _ q169 q166) q195 q196
                                                have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q101) (@Eq.refl Bool true)
                                                have q199 := @RankCircuits.Cash.Proof.preR ℝ _ q10 q172 RankCircuits.Cash.Proof.eps q172 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q172)
                                                have q200 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q172 q12 q175 1 q199
                                                have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q200 (@Eq.refl Bool true)
                                                have q202 := RankCircuits.Cash.Proof.preR q10 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q66)
                                                have q203 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q66 q12 q107 1 q202
                                                have q204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q203 (@Eq.refl Bool true)
                                                let q205 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q176
                                                have q206 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q201 q204 (@RankCircuits.Cash.Proof.ajs ℝ q11 q205 q111)
                                                let q207 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q101
                                                let q208 := RankCircuits.Cash.Proof.node q111 q205
                                                have q209 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q198 q206 (@RankCircuits.Cash.Proof.ajs ℝ q11 q207 q208)
                                                have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q50) (@Eq.refl Bool true)
                                                have q211 := RankCircuits.Cash.Proof.preL q65 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q15)
                                                have q212 := @RankCircuits.Cash.Proof.preL ℝ _ q138 q66 q15 q79 1 q211
                                                have q213 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q172 q15 q181 1 q212
                                                have q214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q213 (@Eq.refl Bool true)
                                                have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q211) rfl
                                                let q216 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q184
                                                let q217 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q84
                                                have q218 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q214 q215 (@RankCircuits.Cash.Proof.aj ℝ q11 q216 q217)
                                                let q219 := RankCircuits.Cash.Proof.node q216 q217
                                                have q220 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q210 q218 (@RankCircuits.Cash.Proof.ajs ℝ q11 q56 q219)
                                                have q221 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q209 q220 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                have q222 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q110 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                have q223 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q176 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                have q224 := @RankCircuits.Cash.Proof.both ℝ _ q131 q177 q111 q205 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q222 q223 q117
                                                have q225 := @RankCircuits.Cash.Proof.right0 ℝ _ q208 q207 (RankCircuits.Cash.Proof.node q131 q177) RankCircuits.Cash.Proof.z q207 q224 (@RankCircuits.Cash.Proof.azl ℝ q11 q207)
                                                have q226 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q184 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                have q227 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q84 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                have q228 := @RankCircuits.Cash.Proof.both ℝ _ q185 q85 q216 q217 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q226 q227 q117
                                                have q229 := @RankCircuits.Cash.Proof.right0 ℝ _ q219 q56 (RankCircuits.Cash.Proof.node q185 q85) RankCircuits.Cash.Proof.z q56 q228 (@RankCircuits.Cash.Proof.azl ℝ q11 q56)
                                                have q230 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q225 q229 (@RankCircuits.Cash.Proof.aj ℝ q11 q207 q56)
                                                have q232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q98 rfl
                                                have q233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q47 rfl
                                                have q234 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q12) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q15) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                  (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)) q207 q56 (RankCircuits.Cash.Proof.node q207 q56) q232 q233 (@RankCircuits.Cash.Proof.aj ℝ q11 q207 q56)
                                                have q237 := fun (q1 : ¬(q5 - 2 * q2 * q7 - q8 - fee b) / q9 ≤ (q5 - 2 * q2 * q10 - q8 - fee b) / q9) =>
                                                  have q135 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q134 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                  have q188 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q135 (Grains.Proof.of_neg_false _ _ q169 q166) q187 :);
                                                  have q231 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q188 (RankCircuits.Cash.Proof.heqMul _ _ _ q197 q221) q230 :);
                                                  have q235 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q29 rfl) q231 q234 :);
                                                  have q236 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q24 q235 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q12 _ _
                                                  (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q15 _ _ (@Eq.refl Bool true)) q117) :); (RankCircuits.Cash.Proof.hfalse q236 :)
                                                exact Classical.byContradiction q237)

/-- Bill uses only hero ports (separate availability check required). -/
def Owned (b : P.Bill) : Prop :=
  b.target.l.All (fun k => k.stamp.hero = true)

theorem Owned.held {b : P.Bill} (h : b.Owned) :
    b.target.l.All (fun k => ¬ k.Native) :=
  fun i n => by cases n.hero.symm.trans (h i)

theorem Owned.special {b : P.Bill} (h : b.Owned) :
    Special b.target.slots :=
  fun i => show (b.target.l.slot i).Native ∨ _ from Or.inr (h i)

end Bill

/-- Wallet with dormant bill. Bill targets are on hand and reserved.
Included bounds ensure cash conservation applies. -/
structure State (W : Bank E) where
  w : P.Wallet
  good : W.good w
  ink : w.ink ≤ P.s.H
  bill : P.Bill
  length : (bill.coupons.size : ℝ) ≤ P.s.H
  owned : bill.Owned
  has : w.Has bill.target.slots

namespace State

/-- Net spend less claim on dormant bill; plus a deterrent for long history
(lots of ink or coupons). -/
def pot (x : State W) : ℝ :=
  x.w.spent - x.bill.claim x.w +
  (x.w.ink + x.bill.coupons.size) / (P.s.T : ℝ) ^ 300

/-- y is in the forward ball of radius d about x: gap at most d
and potential also rises by at most d. No actual moves required. -/
structure Below (x : State W) (d : ℝ) (y : State W) : Prop where
  gap : x.w.Gap d y.w
  pot : y.pot ≤ x.pot + d

variable {x y z : State W} {d e : ℝ}

theorem below_refl (x : State W) : x.Below 0 x := ⟨x.w.gap_refl, by simp⟩

theorem Below.nn (h : x.Below d y) : 0 ≤ d := h.gap.nn

theorem Below.trans (h : x.Below d y) (g : y.Below e z) :
    x.Below (d+e) z :=
  ⟨h.gap.trans g.gap, by (set_option backward.isDefEq.respectTransparency false in
                          let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                          have q3 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (State.pot z)
                          have q4 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (State.pot z) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (State.pot y)
                          let q6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (State.pot y) 1 RankCircuits.Cash.Proof.eps)
                          have q7 := @RankCircuits.Cash.Proof.ajs ℝ q2 q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e 1 RankCircuits.Cash.Proof.eps))
                          have q8 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q5 (@RankCircuits.Cash.Proof.normAtom ℝ q2 e) q7
                          have q9 := @RankCircuits.Cash.Proof.ajs ℝ q2 q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (State.pot z) 1 RankCircuits.Cash.Proof.eps))
                          have q10 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                            ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (State.pot z) 1 RankCircuits.Cash.Proof.eps)) q6)
                          have q11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q8 (RankCircuits.Cash.Proof.normNeg _ _ _ q3 q4) (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q9 q10)
                          have q12 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q11 (pot g)
                          have q13 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (State.pot x)
                          have q14 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q13 (@RankCircuits.Cash.Proof.normAdd ℝ _ d e _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ d) (@RankCircuits.Cash.Proof.normAtom ℝ q2 e)
                            (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                          have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre e 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q17 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                          have q18 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q15 q16 q17
                          have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (State.pot x) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q20 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q18 q19 q17
                          have q21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q3 (RankCircuits.Cash.Proof.normNeg _ _ _ q14 q20) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (State.pot y) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ d _ _ _ q13 (@RankCircuits.Cash.Proof.normAtom ℝ _ d) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
                            (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q23) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          have q25 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q24 (pot h)
                          have q28 := fun (q1 : ¬State.pot z ≤ State.pot x + (d + e)) => have q22 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q21 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                            have q26 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q22 q25 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                            (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q27 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q12 q26 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q15
                            (@RankCircuits.Cash.Proof.both ℝ _ _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q23 q17) q17) :); (RankCircuits.Cash.Proof.hfalse q27 :)
                          exact Classical.byContradiction q28)⟩

theorem Below.mono (h : x.Below d y) (le : d ≤ e) : x.Below e y :=
  ⟨h.gap.mono le, by (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                      have q3 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (State.pot y)
                      let q4 := RankCircuits.Cash.Proof.pre (State.pot y) 1 RankCircuits.Cash.Proof.eps
                      have q5 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (State.pot x)
                      let q7 := RankCircuits.Cash.Proof.pre (State.pot x) 1 RankCircuits.Cash.Proof.eps
                      have q8 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps))
                      have q9 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q6 (@RankCircuits.Cash.Proof.normAtom ℝ q2 d) q8
                      have q10 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                        (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                      have q11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q9 (RankCircuits.Cash.Proof.normNeg _ _ _ q3 q5) q10
                      have q12 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q11 (pot h)
                      have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre e 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q15 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                      have q16 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q13 q14 q15
                      have q17 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ e _ _ _ q6 (@RankCircuits.Cash.Proof.normAtom ℝ _ e) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q16
                      have q18 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre e 1 RankCircuits.Cash.Proof.eps))
                      have q19 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                        (RankCircuits.Cash.Proof.pre e 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                      have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q3 q17 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q18 q19)
                      have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q23 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 d) q22
                      have q24 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                        (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps))
                      have q25 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 e) q23 q24
                      have q26 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q25 le
                      have q29 := fun (q1 : ¬State.pot y ≤ State.pot x + e) => have q21 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q20 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                        have q27 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q21 q26 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                        (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q28 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q12 q27
                        (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q4 _ _ rfl) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q14 q22 q15) q15) :); (RankCircuits.Cash.Proof.hfalse q28 :)
                      exact Classical.byContradiction q29)⟩

variable (x)

theorem sound : Sound E x.w := W.sound x.good

set_option maxHeartbeats 4000000 in
/-- Net spend covers dormant claim: cash conservation and nonnegativity of spend. -/
theorem covered : x.bill.claim x.w ≤ x.w.spent := by
  unfold Bill.claim
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := P.s.L
   let q3 := x.bill
   let q4 := wr q3.target
   let q5 := we q3.target
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q7 := Coupon.ask (Bill.ticket q3) (supply P) x.w.q q3.target
   let q8 := (Bill.ticket q3).S
   let q9 := Bill.fee q3
   let q10 := 1 + Scale.disc P.s
   let q11 := x.w.spent
   let q12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q13 := Db.full x.w.q q3.target
   let q14 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q4) q15
   let q17 := RankCircuits.Cash.Proof.pre q13 1 RankCircuits.Cash.Proof.eps
   let q18 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17
   let q19 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q13) q16 (@RankCircuits.Cash.Proof.ajs ℝ q12 q18 q19)
   have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := @RankCircuits.Cash.Proof.azl ℝ q12 RankCircuits.Cash.Proof.z
   have q24 := @RankCircuits.Cash.Proof.both ℝ _ q19 q18 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q21 q22 q23
   have q25 := @RankCircuits.Cash.Proof.normNeg _ q12 _ _ _ q20 q24
   have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q27 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17) q19 q18 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q15 q26 q23
   let q28 := q13 - q4
   let q29 := |q28|
   let q30 := RankCircuits.Cash.Proof.pre q29 1 RankCircuits.Cash.Proof.eps
   have q31 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (RankCircuits.Cash.Proof.node q19 q18)
   have q32 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q29) (RankCircuits.Cash.Proof.normNeg _ _ _ q25 q27) q31
   have q33 := @And.right (0 ≤ |q28|) (q28 ≤ |q28| ∧ -q28 ≤ |q28| ∧ (|q28| = q28 ∨ |q28| = -q28)) (@RankCircuits.Cash.Rules.abs_rule ℝ q12 q28)
   have q34 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q32 (And.left (And.right q33))
   have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q36 := @RankCircuits.Cash.Proof.normNeg ℝ _ q29 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q30) (@RankCircuits.Cash.Proof.normAtom ℝ q12 q29) q35
   let q37 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   have q38 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q37) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
   have q39 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q5) q36 q38
   have q40 := Sound.full_range (@sound P E W x) _ (@has P E W x)
   have q41 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q39 q40
   have q42 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q43 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q42
   have q44 := Grains.Proof.lower _ _ _ q43 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q45 := Grains.Proof.lower _ _ _ q44 (@Grains.Proof.head _ q2 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q46 := Grains.Proof.pre_pos _ 1 _ q45 Grains.Proof.eps_pos
   have q47 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q44 q46) rfl
   have q48 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q11 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q11) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) q23) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (Sound.spent (@sound P E W x))
   have q49 := @RankCircuits.Cash.Proof.preL ℝ _ q2 RankCircuits.Cash.Proof.eps q17 q17 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q17)
   have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 (@Eq.refl Bool true)
   have q51 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q12 q13) q50
   have q52 := @RankCircuits.Cash.Proof.epsL ℝ q12 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
   have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q52 rfl
   have q54 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q12 2) (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q53
   let q55 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
   have q56 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q55)
   have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q56 (@Eq.refl Bool true)
   have q58 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q54 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q7) q57
   let q59 := RankCircuits.Cash.Proof.pre q2 1 q55
   have q60 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q59 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q61 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q51 (RankCircuits.Cash.Proof.normNeg _ _ _ q58 q60) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   let q62 := RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps
   have q63 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q64 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q8) q63
   let q65 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q59
   let q66 := RankCircuits.Cash.Proof.pre q2 1 q17
   let q67 := RankCircuits.Cash.Proof.node q65 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q66)
   let q68 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q62
   have q69 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q61 q64 (@RankCircuits.Cash.Proof.ajs ℝ q12 q67 q68)
   let q70 := RankCircuits.Cash.Proof.pre q9 1 RankCircuits.Cash.Proof.eps
   have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q72 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q9) q71
   let q73 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q70
   have q74 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q73 q68) q67
   have q75 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q12 q68 q73) q74
   have q76 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q69 q72 q75
   have q77 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q78 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q79 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q77 q78 q23
   have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q59 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q81 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q82 := @RankCircuits.Cash.Proof.both ℝ _ q65 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q66) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q59) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q66) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q80 q81 q23
   have q83 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q79 q82 q23
   have q84 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q11) (RankCircuits.Cash.Proof.normNeg _ _ _ q76 q83) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q85 := Sound.cash (@sound P E W x) _ (@length P E W x) (@ink P E W x) (Bill.Owned.held (@owned P E W x)) (@has P E W x)
   have q86 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q84 q85
   have q87 := Grains.Proof.pre_pos _ 1 _ q44 Grains.Proof.eps_pos
   let q88 := RankCircuits.Cash.Proof.pre q11 1 RankCircuits.Cash.Proof.eps
   let q89 : ℝ := Nat.cast P.s.l
   have q90 := RankCircuits.Cash.Proof.preR q89 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q88)
   have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q90 rfl
   have q92 := RankCircuits.Cash.Proof.preR q89 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q62)
   have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
   let q94 := RankCircuits.Cash.Proof.pre q89 1 q88
   let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q94
   let q96 := RankCircuits.Cash.Proof.pre q89 1 q62
   let q97 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q96
   have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q91 q93 (@RankCircuits.Cash.Proof.aj ℝ q12 q95 q97)
   have q99 := RankCircuits.Cash.Proof.preR q89 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q70)
   have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 rfl
   let q101 := RankCircuits.Cash.Proof.pre q89 1 q70
   have q102 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q101) (RankCircuits.Cash.Proof.node q95 q97)
   have q103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q100 q98 q102
   have q104 := @RankCircuits.Cash.Proof.preR ℝ _ q89 q59 RankCircuits.Cash.Proof.eps q59 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q59)
   have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q104 (@Eq.refl Bool true)
   have q106 := @RankCircuits.Cash.Proof.preR ℝ _ q89 q66 RankCircuits.Cash.Proof.eps q66 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q66)
   have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q106 (@Eq.refl Bool true)
   let q108 := RankCircuits.Cash.Proof.pre q89 1 q59
   let q109 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q89 1 q66)
   have q110 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q108) q109
   have q111 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q105 q107 q110
   have q112 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q111 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q113 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q86 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q87 rfl) q112
   have q114 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q37)
   have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q114 rfl
   have q116 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q14)
   have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q116 rfl
   let q118 := RankCircuits.Cash.Proof.pre q2 1 q37
   let q119 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q118
   let q120 := RankCircuits.Cash.Proof.pre q2 1 q14
   let q121 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q120
   have q122 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q115 q117 (@RankCircuits.Cash.Proof.aj ℝ q12 q119 q121)
   have q123 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q124 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q5) q123
   have q125 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q37)
   have q126 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q4) q124 q125
   have q127 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q126 q122
   have q128 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q127 (RankCircuits.Cash.Proof.normNeg _ _ _ q58 q60) (@RankCircuits.Cash.Proof.left1 ℝ _ q119 q121 q65 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q121 q65)
     (@RankCircuits.Cash.Proof.aj ℝ _ q119 _))
   have q129 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q128 q64 (@RankCircuits.Cash.Proof.left0 ℝ _ q119 _ q68 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q119 q68) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q130 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q129 q72 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q73 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q73) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q131 := RankCircuits.Cash.Proof.pre q10⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q132 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q131)
   have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q132) (@Eq.refl Bool true)
   have q134 := RankCircuits.Cash.Proof.preL q8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q131)
   have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q134 (@Eq.refl Bool true)
   let q136 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q5 1 q131)
   let q137 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q136
   let q138 := RankCircuits.Cash.Proof.pre q8 1 q131
   let q139 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q138
   have q140 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q133 q135 (@RankCircuits.Cash.Proof.ajs ℝ q12 q137 q139)
   have q141 := RankCircuits.Cash.Proof.preL q9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q131)
   have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q141 (@Eq.refl Bool true)
   let q143 := RankCircuits.Cash.Proof.pre q9 1 q131
   let q144 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q143
   let q145 := RankCircuits.Cash.Proof.node q139 q137
   have q146 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q142 q140 (@RankCircuits.Cash.Proof.ajs ℝ q12 q144 q145)
   have q147 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q131)
   have q148 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q14 q131 (RankCircuits.Cash.Proof.pre q4 1 q131) 1 q147
   have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q148 (@Eq.refl Bool true)
   have q150 := RankCircuits.Cash.Proof.preL q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q131)
   have q151 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q55 q131 (RankCircuits.Cash.Proof.pre q7 1 q131) 1 q150
   have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q151 (@Eq.refl Bool true)
   let q153 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q4 1 q131)
   let q154 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q153
   let q155 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q7 1 q131)
   let q156 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q155
   have q157 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q149 q152 (@RankCircuits.Cash.Proof.aj ℝ q12 q154 q156)
   have q158 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q146 q157 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q159 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q130 (@RankCircuits.Cash.Proof.normAtom ℝ q12 (q10⁻¹)) q158
   have q160 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q10) q159
   have q161 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q162 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q11) q161
   let q163 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q88
   let q164 := RankCircuits.Cash.Proof.node q163 q156
   have q165 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q12 q156 q163) (@RankCircuits.Cash.Proof.aj ℝ q12 q154 q164)
   have q166 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q154 q164) (RankCircuits.Cash.Proof.node q145 q144)
   have q167 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q165 q166
   have q168 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q160 q162 q167
   let q171 := q89⁻¹
   let q172 := RankCircuits.Cash.Proof.pre q171 1 RankCircuits.Cash.Proof.eps
   let q173 := RankCircuits.Cash.Proof.pre q89 1 RankCircuits.Cash.Proof.eps
   have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q173) rfl
   have q175 := RankCircuits.Cash.Proof.preR q89 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q172)
   have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q175 rfl
   let q177 := RankCircuits.Cash.Proof.pre q89 1 q172
   have q178 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q173) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q177)
   have q179 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q174 q176 q178
   have q181 := RankCircuits.Cash.Proof.preL q89 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q172)
   have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q181 rfl
   let q183 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q177
   have q184 := @RankCircuits.Cash.Proof.ajs ℝ q12 q183 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q185 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q89) (@RankCircuits.Cash.Proof.normAtom ℝ q12 q171) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q87 rfl) q182 q184
   have q186 := @RankCircuits.Cash.Proof.epsL ℝ q12 RankCircuits.Cash.Proof.eps
   have q187 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q186 rfl
   have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q177) (@Eq.refl Bool true)
   have q189 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q183
   have q190 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q183 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q183 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q183) q187 q188 q189
   have q192 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q193 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q192 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q87 rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q194 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q195 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q173 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q196 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q194 q195 q23
   have q198 := fun (q170 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q172))) =>
     have q180 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q170 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q87 rfl) q179 :); have q191 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q180
     (RankCircuits.Cash.Proof.heqMul _ _ _ q185 q190) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ q183 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q177 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q197 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q191 q193 q196 :);
     (RankCircuits.Cash.Proof.hfalse q197 :)
   have q199 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q200 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q172 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q201 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q199 q200 q23
   have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q153) (@Eq.refl Bool true)
   have q203 := @RankCircuits.Cash.Proof.preR ℝ _ q171 q131 RankCircuits.Cash.Proof.eps q131 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q131)
   let q204 := RankCircuits.Cash.Proof.pre q171 1 q131
   have q205 := @RankCircuits.Cash.Proof.preL ℝ _ q4 q131 q172 q204 1 q203
   have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q205) rfl
   let q207 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q4 1 q204)
   have q208 := @RankCircuits.Cash.Proof.aj ℝ q12 q154 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q207)
   have q209 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q202 q206 q208
   have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q88) rfl
   have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q155) (@Eq.refl Bool true)
   have q212 := @RankCircuits.Cash.Proof.mulL ℝ _ q163 q156 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q163 q156 q164 q210 q211 (@RankCircuits.Cash.Proof.aj ℝ q12 q163 q156)
   have q213 := RankCircuits.Cash.Proof.preL q11 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q172)
   have q214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q213 rfl
   have q215 := @RankCircuits.Cash.Proof.preL ℝ _ q2 (RankCircuits.Cash.Proof.pre q7 1 q131) q172 (RankCircuits.Cash.Proof.pre q7 1 q204) 1 (RankCircuits.Cash.Proof.preL q7 _ _ _ 1 q203)
   have q216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q215 (@Eq.refl Bool true)
   let q217 := RankCircuits.Cash.Proof.pre q11 1 q172
   let q218 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q217
   let q219 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q7 1 q204)
   let q220 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q219
   have q221 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q214 q216 (@RankCircuits.Cash.Proof.aj ℝ q12 q218 q220)
   have q222 := @RankCircuits.Cash.Proof.ajs ℝ q12 q164 (RankCircuits.Cash.Proof.node q218 q220)
   have q223 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q212 q221 q222
   have q224 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q209 q223 (@RankCircuits.Cash.Proof.both ℝ _ q154 _ _ q164 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q218 q220 q154 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q154 q218)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q220)) (@RankCircuits.Cash.Proof.right1 ℝ _ q163 q156 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q156) (@RankCircuits.Cash.Proof.aj ℝ _ q163 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q138) (@Eq.refl Bool true)
   have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q136) (@Eq.refl Bool true)
   have q227 := @RankCircuits.Cash.Proof.mulL ℝ _ q139 q137 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q139 q137 q145 q225 q226 (@RankCircuits.Cash.Proof.aj ℝ q12 q139 q137)
   have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q8 _ _ _ 1 q203) (@Eq.refl Bool true)
   have q229 := @RankCircuits.Cash.Proof.preL ℝ _ q2 (RankCircuits.Cash.Proof.pre q5 1 q131) q172 (RankCircuits.Cash.Proof.pre q5 1 q204) 1 (RankCircuits.Cash.Proof.preL q5 _ _ _ 1 q203)
   have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q229 (@Eq.refl Bool true)
   let q231 := RankCircuits.Cash.Proof.pre q8 1 q204
   let q232 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q231
   let q233 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q5 1 q204)
   let q234 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q233
   have q235 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q228 q230 (@RankCircuits.Cash.Proof.ajs ℝ q12 q232 q234)
   have q236 := @RankCircuits.Cash.Proof.aj ℝ q12 q145 (RankCircuits.Cash.Proof.node q234 q232)
   have q237 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q227 q235 q236
   have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q143) (@Eq.refl Bool true)
   have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q9 _ _ _ 1 q203) (@Eq.refl Bool true)
   let q240 := RankCircuits.Cash.Proof.pre q9 1 q204
   let q241 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q240
   have q242 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q238 q239 (@RankCircuits.Cash.Proof.ajs ℝ q12 q144 q241)
   let q243 := RankCircuits.Cash.Proof.node q137 q241
   have q244 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q12 q137 q241) (@RankCircuits.Cash.Proof.aj ℝ q12 q139 q243)
   let q245 := RankCircuits.Cash.Proof.node q232 q144
   have q246 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q12 q232 q144) (@RankCircuits.Cash.Proof.aj ℝ q12 q234 q245)
   have q247 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q139 q243) (RankCircuits.Cash.Proof.node q234 q245)
   have q248 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q244 q246 q247
   have q249 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q237 q242 q248
   have q250 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q224 q249 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q252 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q12) (@RankCircuits.Cash.Proof.normAtom ℝ q12 q171) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q131) rfl
   have q254 := RankCircuits.Cash.Proof.preL q171 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q131)
   have q255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q254 (@Eq.refl Bool true)
   let q256 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q131
   let q257 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q204
   have q258 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q253 q255 (@RankCircuits.Cash.Proof.ajs ℝ q12 q256 q257)
   have q259 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.node q257 q256) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q260 := Grains.Proof.invert _ _ _ _ _ q252 (@RankCircuits.Cash.Proof.normAtom ℝ q12 (q10⁻¹)) (Grains.Proof.of_neg_false _ _ q201 q198) q258 q259
   have q261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q70) rfl
   have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q118) (@Eq.refl Bool true)
   have q263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q62) rfl
   let q264 := RankCircuits.Cash.Proof.node q119 q68
   have q265 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q118) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q62) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q119 q68 q264 q262 q263
     (@RankCircuits.Cash.Proof.aj ℝ q12 q119 q68)
   have q266 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q261 q265 (@RankCircuits.Cash.Proof.aj ℝ q12 q73 q264)
   have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q120) (@Eq.refl Bool true)
   have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q59) (@Eq.refl Bool true)
   have q269 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q120) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q59) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q121 q65
     (RankCircuits.Cash.Proof.node q121 q65) q267 q268 (@RankCircuits.Cash.Proof.aj ℝ q12 q121 q65)
   have q270 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q73 q264) (RankCircuits.Cash.Proof.node q121 q65)
   have q271 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q266 q269 q270
   have q272 := RankCircuits.Cash.Proof.preR q9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q204)
   have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q272 (@Eq.refl Bool true)
   have q274 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q204 RankCircuits.Cash.Proof.eps q204 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q204)
   have q275 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q204 q37 (RankCircuits.Cash.Proof.pre q5 1 q204) 1 q274
   have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q275 (@Eq.refl Bool true)
   have q277 := RankCircuits.Cash.Proof.preR q8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q204)
   have q278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q277 (@Eq.refl Bool true)
   let q279 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q233
   let q280 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q231
   have q281 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q276 q278 (@RankCircuits.Cash.Proof.aj ℝ q12 q279 q280)
   let q282 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q240
   have q283 := @RankCircuits.Cash.Proof.aj ℝ q12 q282 (RankCircuits.Cash.Proof.node q279 q280)
   have q284 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q273 q281 q283
   have q285 := RankCircuits.Cash.Proof.preR q9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q131)
   have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q285 (@Eq.refl Bool true)
   have q287 := RankCircuits.Cash.Proof.preR q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q131)
   have q288 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q131 q37 (RankCircuits.Cash.Proof.pre q5 1 q131) 1 q287
   have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q288 (@Eq.refl Bool true)
   have q290 := RankCircuits.Cash.Proof.preR q8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q131)
   have q291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q290 (@Eq.refl Bool true)
   let q292 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q136
   let q293 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q138
   have q294 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q289 q291 (@RankCircuits.Cash.Proof.ajs ℝ q12 q292 q293)
   let q295 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q143
   have q296 := @RankCircuits.Cash.Proof.ajs ℝ q12 q295 (RankCircuits.Cash.Proof.node q293 q292)
   have q297 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q286 q294 q296
   have q298 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q284 q297 (@RankCircuits.Cash.Proof.both ℝ _ q282 _ _ q295 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q293 q292 q282 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q282 q292)
     (@RankCircuits.Cash.Proof.aj ℝ _ q293 _)) (@RankCircuits.Cash.Proof.left1 ℝ _ q279 q280 q295 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q280 q295) (@RankCircuits.Cash.Proof.aj ℝ _ q279 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q299 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q204)
   have q300 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q204 q14 (RankCircuits.Cash.Proof.pre q4 1 q204) 1 q299
   have q301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q300 (@Eq.refl Bool true)
   have q302 := RankCircuits.Cash.Proof.preR q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q204)
   have q303 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q204 q55 (RankCircuits.Cash.Proof.pre q7 1 q204) 1 q302
   have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q303 (@Eq.refl Bool true)
   let q305 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q207
   let q306 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q219
   have q307 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q301 q304 (@RankCircuits.Cash.Proof.ajs ℝ q12 q305 q306)
   have q308 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q131)
   have q309 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q131 q14 (RankCircuits.Cash.Proof.pre q4 1 q131) 1 q308
   have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q309 (@Eq.refl Bool true)
   have q311 := RankCircuits.Cash.Proof.preR q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q131)
   have q312 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q131 q55 (RankCircuits.Cash.Proof.pre q7 1 q131) 1 q311
   have q313 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q312 (@Eq.refl Bool true)
   let q314 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q153
   let q315 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q155
   have q316 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q310 q313 (@RankCircuits.Cash.Proof.aj ℝ q12 q314 q315)
   have q317 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q307 q316 (@RankCircuits.Cash.Proof.both ℝ _ q306 q305 q314 q315 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q306 q314) (@RankCircuits.Cash.Proof.aj ℝ _ q305 q315)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q318 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q298 q317 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   let q319 := RankCircuits.Cash.Proof.node q73 q306
   have q320 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q12 q73 q306) (@RankCircuits.Cash.Proof.aj ℝ q12 q314 q319)
   let q321 := RankCircuits.Cash.Proof.node q305 q315
   let q322 := RankCircuits.Cash.Proof.node q321 q68
   have q323 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q12 q68 q321) (@RankCircuits.Cash.Proof.aj ℝ q12 q119 q322)
   let q324 := RankCircuits.Cash.Proof.node q314 q319
   let q325 := RankCircuits.Cash.Proof.node q119 q322
   have q326 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q320 q323 (@RankCircuits.Cash.Proof.aj ℝ q12 q324 q325)
   let q327 := RankCircuits.Cash.Proof.node q292 q282
   let q328 := RankCircuits.Cash.Proof.node q327 q121
   have q329 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q12 q121 q327) (@RankCircuits.Cash.Proof.aj ℝ q12 q293 q328)
   let q330 := RankCircuits.Cash.Proof.node q65 q279
   let q331 := RankCircuits.Cash.Proof.node q280 q295
   have q332 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q12 q65 q279) (@RankCircuits.Cash.Proof.aj ℝ q12 q330 q331)
   let q333 := RankCircuits.Cash.Proof.node q293 q328
   let q334 := RankCircuits.Cash.Proof.node q330 q331
   have q335 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q329 q332 (@RankCircuits.Cash.Proof.aj ℝ q12 q333 q334)
   have q336 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q324 q325) (RankCircuits.Cash.Proof.node q333 q334)
   have q337 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q326 q335 q336
   have q338 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q271 q318 q337
   have q339 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q207 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q340 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q155 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q341 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q207) q156 q305 q315 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q339 q340 q23
   have q342 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q341 (@RankCircuits.Cash.Proof.azl ℝ q12 q68)
   let q343 := RankCircuits.Cash.Proof.node q163 q119
   have q344 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q12 q163 q119) q342 (@RankCircuits.Cash.Proof.aj ℝ q12 q343 q68)
   have q345 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q153 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q346 := @RankCircuits.Cash.Proof.left0 ℝ _ q154 q218 q314 RankCircuits.Cash.Proof.z q218 q345 (@RankCircuits.Cash.Proof.azl ℝ q12 q218)
   have q347 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q219 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q348 := @RankCircuits.Cash.Proof.right1 ℝ _ q73 q306 q220 RankCircuits.Cash.Proof.z q73 q347 (@RankCircuits.Cash.Proof.azr ℝ q12 q73)
   have q349 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q154 q218) q220 q314 q319 q218 q73 (RankCircuits.Cash.Proof.node q218 q73) q346 q348 (@RankCircuits.Cash.Proof.aj ℝ q12 q218 q73)
   have q350 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q218 q73) (RankCircuits.Cash.Proof.node q343 q68)
   have q351 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q349 q344 q350
   have q352 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q138 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q353 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q136 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q354 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q240 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q355 := @RankCircuits.Cash.Proof.both ℝ _ q137 q241 q292 q282 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q353 q354 q23
   have q356 := @RankCircuits.Cash.Proof.right0 ℝ _ q327 q121 q243 RankCircuits.Cash.Proof.z q121 q355 (@RankCircuits.Cash.Proof.azl ℝ q12 q121)
   have q357 := @RankCircuits.Cash.Proof.both ℝ _ q139 q243 q293 q328 RankCircuits.Cash.Proof.z q121 q121 q352 q356 (@RankCircuits.Cash.Proof.azl ℝ q12 q121)
   have q358 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q233 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q359 := @RankCircuits.Cash.Proof.right1 ℝ _ q65 q279 q234 RankCircuits.Cash.Proof.z q65 q358 (@RankCircuits.Cash.Proof.azr ℝ q12 q65)
   have q360 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q231 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q361 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q143 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q362 := @RankCircuits.Cash.Proof.both ℝ _ q232 q144 q280 q295 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q360 q361 q23
   have q363 := @RankCircuits.Cash.Proof.both ℝ _ q234 q245 q330 q331 q65 RankCircuits.Cash.Proof.z q65 q359 q362 (@RankCircuits.Cash.Proof.azr ℝ q12 q65)
   have q364 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q139 q243) (RankCircuits.Cash.Proof.node q234 q245) q333 q334 q121 q65 (RankCircuits.Cash.Proof.node q121 q65) q357 q363
     (@RankCircuits.Cash.Proof.aj ℝ q12 q121 q65)
   have q365 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q351 q364 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q99 rfl
   have q368 := @RankCircuits.Cash.Proof.preR ℝ _ q89 q217 RankCircuits.Cash.Proof.eps q217 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q217)
   have q369 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q368 (@Eq.refl Bool true)
   let q370 := RankCircuits.Cash.Proof.pre q89 1 q217
   let q371 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q101
   have q372 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q370) q371
   have q373 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q369 q367 q372
   have q374 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q90 rfl
   have q375 := @RankCircuits.Cash.Proof.preR ℝ _ q89 q118 RankCircuits.Cash.Proof.eps q118 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q118)
   have q376 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q375 (@Eq.refl Bool true)
   let q377 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q94
   let q378 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q89 1 q118)
   have q379 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q374 q376 (@RankCircuits.Cash.Proof.ajs ℝ q12 q377 q378)
   have q380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q92 rfl
   let q381 := RankCircuits.Cash.Proof.node q378 q377
   let q382 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q96
   have q383 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q379 q380 (@RankCircuits.Cash.Proof.aj ℝ q12 q381 q382)
   have q384 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q373 q383 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q104 rfl
   have q386 := @RankCircuits.Cash.Proof.preR ℝ _ q89 q120 RankCircuits.Cash.Proof.eps q120 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q120)
   have q387 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q386 (@Eq.refl Bool true)
   let q388 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q89 1 q120)
   let q389 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q108
   have q390 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q387 q385 (@RankCircuits.Cash.Proof.ajs ℝ q12 q388 q389)
   have q391 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q384 q390 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q393 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q88) rfl
   have q394 := RankCircuits.Cash.Proof.preR q11 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q172)
   have q395 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q89 _ _ _ 1 q394) (@Eq.refl Bool true)
   have q396 := @RankCircuits.Cash.Proof.aj ℝ q12 q163 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q370)
   have q397 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q393 q395 q396
   have q398 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q370 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q399 := RankCircuits.Cash.Proof.node q163 q371
   have q400 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q12 q371 q163) q398 (@RankCircuits.Cash.Proof.azr ℝ q12 q399)
   let q401 := RankCircuits.Cash.Proof.node q381 q382
   have q402 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q400 (@RankCircuits.Cash.Proof.aj ℝ q12 q401 q399)
   have q403 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q401 q399) (RankCircuits.Cash.Proof.node q389 q388)
   have q404 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q402 q403
   have q406 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q407 := @RankCircuits.Cash.Proof.right1 ℝ _ q378 q377 q95 RankCircuits.Cash.Proof.z q378 q406 (@RankCircuits.Cash.Proof.azr ℝ q12 q378)
   have q408 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q409 := @RankCircuits.Cash.Proof.both ℝ _ q95 q97 q381 q382 q378 RankCircuits.Cash.Proof.z q378 q407 q408 (@RankCircuits.Cash.Proof.azr ℝ q12 q378)
   have q410 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q411 := @RankCircuits.Cash.Proof.right1 ℝ _ q163 q371 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q101) RankCircuits.Cash.Proof.z q163 q410 (@RankCircuits.Cash.Proof.azr ℝ q12 q163)
   have q412 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q409 q411 (@RankCircuits.Cash.Proof.aj ℝ q12 q378 q163)
   have q413 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q108 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q414 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q108) q109 q389 RankCircuits.Cash.Proof.z q109 q413 (@RankCircuits.Cash.Proof.azl ℝ q12 q109)
   have q415 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q414 (@RankCircuits.Cash.Proof.aj ℝ q12 q109 q388)
   let q416 := RankCircuits.Cash.Proof.node q109 q388
   have q417 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q378 q163) q416
   have q418 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q412 q415 q417
   have q421 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q89 _ _ _ 1 q114) rfl
   have q422 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q89 _ _ _ 1 q116) rfl
   have q423 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q89 _ _ _ 1 q49) rfl
   have q424 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q422 q423 (@RankCircuits.Cash.Proof.ajs ℝ q12 q388 q109)
   have q425 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q421 q424 (@RankCircuits.Cash.Proof.aj ℝ q12 q378 q416)
   have q429 := fun (q1 : ¬(q2 * (q4 - q5) - 2 * q2 * q7 - q8 - q9) / q10 ≤ q11) => have q169 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q168 (@RankCircuits.Cash.Proof.negLE ℝ _ _ q11 q1) :);
     have q251 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q169 (Grains.Proof.of_neg_false _ _ q201 q198) q250 :); have q366 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q251
     (RankCircuits.Cash.Proof.heqMul _ _ _ q260 q338) q365 :); have q392 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q366 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q87 rfl) q391 :);
     have q405 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q392 (RankCircuits.Cash.Proof.heqMul _ _ _ q185 q397) q404 :);
     have q419 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q113 q405 q418 :); have q420 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q48 q419
     (@RankCircuits.Cash.Proof.right0 ℝ _ _ q416 _ q378 _ (@RankCircuits.Cash.Proof.right1 ℝ _ q378 q163 _ _ q378 q161 (@RankCircuits.Cash.Proof.azr ℝ q12 q378)) (@RankCircuits.Cash.Proof.aj ℝ _ q378 q416)) :);
     have q426 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ q47 q420 q425 :); have q427 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q41 q426 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q123 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q428 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q34 q427
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q35 q24 q23) :); (RankCircuits.Cash.Proof.hfalse q428 :)
   exact Classical.byContradiction q429)

theorem pot_low :
    x.w.ink + x.bill.coupons.size ≤ x.pot * (P.s.T : ℝ)^300 := by
  unfold pot; (set_option backward.isDefEq.respectTransparency false in
               let q2 := x.w.ink
               let q3 : ℝ := Nat.cast (SlotList.size x.bill.coupons)
               let q4 := q2 + q3
               let q5 := Bill.claim x.bill x.w
               let q6 : ℝ := Nat.cast (Scale.T P.s)
               let q7 := q6 ^ 300
               let q8 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
               let q9 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
               have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q11 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) q10
               let q12 := RankCircuits.Cash.Proof.pre x.w.spent 1 RankCircuits.Cash.Proof.eps
               have q13 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
               have q14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 x.w.spent) q11 q13
               have q15 := @RankCircuits.Cash.Proof.certify _ q8 RankCircuits.Cash.Proof.Kind.ge _ _ _ q14 (@covered P E W x)
               have q16 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
               have q17 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q16
               have q18 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
               have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
               have q20 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
               have q21 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
               have q22 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q19 q20) (Grains.Proof.head _ _ _ _ q21)
               have q23 := Grains.Proof.lower _ _ _ q22 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail _ _ 64 _ q21))
               have q24 := Grains.Proof.pre_pos _ 600 _ q23 Grains.Proof.eps_pos
               let q25 := RankCircuits.Cash.Proof.pre q7⁻¹ 1 RankCircuits.Cash.Proof.eps
               have q26 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q25)
               have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 (@Eq.refl Bool true)
               have q28 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q25)
               have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 (@Eq.refl Bool true)
               let q30 := RankCircuits.Cash.Proof.pre q2 1 q25
               let q31 := RankCircuits.Cash.Proof.pre q3 1 q25
               have q32 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q31)
               have q33 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q27 q29 q32
               have q34 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ q2 q3 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)
                 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q33
               have q35 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q8 q4 q7) q34
               have q36 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q14 q35 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                 (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
               have q37 := @RankCircuits.Cash.Proof.epsL ℝ q8 RankCircuits.Cash.Proof.eps
               have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q37) rfl
               have q39 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q6 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q6)) q38
               have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 2 q37) rfl
               have q41 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q39 q40
               have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 4 4 q37) rfl
               have q43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q41 q42
               have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 8 1 q37) rfl
               have q45 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q43 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6) q44
               have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 9 9 q37) rfl
               have q47 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q45 q46
               have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 18 18 q37) rfl
               have q49 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q47 q48
               have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 36 1 q37) rfl
               have q51 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q49 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6) q50
               have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 37 37 q37) rfl
               have q53 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q51 q52
               have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 74 1 q37) rfl
               have q55 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q53 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6) q54
               have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 75 75 q37) rfl
               have q57 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q55 q56
               have q58 := RankCircuits.Cash.Proof.preB q6 _ _ _ 150 150 q37
               have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
               have q60 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q57 q59
               have q61 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q30 RankCircuits.Cash.Proof.eps q30 300 (@RankCircuits.Cash.Proof.epsR ℝ q8 q30)
               have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 (@Eq.refl Bool true)
               have q63 := RankCircuits.Cash.Proof.preR q6 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q8 q12)
               have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
               let q65 := RankCircuits.Cash.Proof.pre q6 300 q30
               let q66 := RankCircuits.Cash.Proof.pre q6 300 q12
               have q67 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q66)
               have q68 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q62 q64 q67
               have q69 := RankCircuits.Cash.Proof.preR q6 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q8 q9)
               have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q69 rfl
               have q71 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q31 RankCircuits.Cash.Proof.eps q31 300 (@RankCircuits.Cash.Proof.epsR ℝ q8 q31)
               have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 (@Eq.refl Bool true)
               let q73 := RankCircuits.Cash.Proof.pre q6 300 q9
               let q74 := RankCircuits.Cash.Proof.pre q6 300 q31
               have q75 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q73) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q74)
               have q76 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q70 q72 q75
               have q77 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q68 q76 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
               have q78 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q36 q60 q77
               have q79 := @RankCircuits.Cash.Proof.azl ℝ q8 RankCircuits.Cash.Proof.z
               have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q81 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               let q82 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q65
               let q83 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66
               have q84 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (RankCircuits.Cash.Proof.leaf
                 ⟨1, 0, 0⟩ q66) q82 q83 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q80 q81 q79
               have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q87 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q73) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q74) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q73) (RankCircuits.Cash.Proof.leaf
                 ⟨0, 1, 0⟩ q74) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q85 q86 q79
               have q88 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q84 q87 q79
               have q89 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q3) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
               let q90 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
               have q91 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q90) q83
               let q92 := RankCircuits.Cash.Proof.node q83 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q90)
               have q93 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q91 (@RankCircuits.Cash.Proof.aj ℝ q8 q82 q92)
               let q94 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
               let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q94
               let q96 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q73) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q74)
               have q97 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q82 q92) (RankCircuits.Cash.Proof.node q96 q95)
               have q98 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q93 (@RankCircuits.Cash.Proof.ajs ℝ q8 q95 q96) q97
               have q99 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q89 (RankCircuits.Cash.Proof.normNeg _ _ _ q78 q88) q98
               have q101 := Grains.Proof.pre_pos _ 300 _ q23 Grains.Proof.eps_pos
               have q102 := RankCircuits.Cash.Proof.preB q6 _ _ _ 300 300 (@RankCircuits.Cash.Proof.epsR ℝ q8 q12)
               have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q102 rfl
               have q104 := RankCircuits.Cash.Proof.preR q6 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q8 q90)
               have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
               let q106 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 600 q12)
               let q107 := RankCircuits.Cash.Proof.pre q6 300 q90
               let q108 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q107
               have q109 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q105 (@RankCircuits.Cash.Proof.aj ℝ q8 q106 q108)
               have q110 := RankCircuits.Cash.Proof.preB q6 _ _ _ 300 300 (@RankCircuits.Cash.Proof.epsR ℝ q8 q30)
               have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q110 rfl
               let q112 := RankCircuits.Cash.Proof.pre q6 600 q30
               have q113 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q112) (RankCircuits.Cash.Proof.node q106 q108)
               have q114 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q111 q109 q113
               have q115 := RankCircuits.Cash.Proof.preB q6 _ _ _ 300 300 (@RankCircuits.Cash.Proof.epsR ℝ q8 q9)
               have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q115 rfl
               have q117 := RankCircuits.Cash.Proof.preB q6 _ _ _ 300 300 (@RankCircuits.Cash.Proof.epsR ℝ q8 q31)
               have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q117 rfl
               let q119 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 600 q9)
               let q120 := RankCircuits.Cash.Proof.pre q6 600 q31
               let q121 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q120
               have q122 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q116 q118 (@RankCircuits.Cash.Proof.aj ℝ q8 q119 q121)
               have q123 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q94 RankCircuits.Cash.Proof.eps q94 300 (@RankCircuits.Cash.Proof.epsR ℝ q8 q94)
               have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 (@Eq.refl Bool true)
               let q125 := RankCircuits.Cash.Proof.pre q6 300 q94
               have q126 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q119 q121) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q125)
               have q127 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q122 q124 q126
               have q128 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q114 q127 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
               have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q107) (@Eq.refl Bool true)
               have q131 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q25 RankCircuits.Cash.Proof.eps q25 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q25)
               have q132 := @RankCircuits.Cash.Proof.preB ℝ _ q6 q25 q90 q30 300 300 q131
               have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q132 (@Eq.refl Bool true)
               have q134 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q107) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q112)
               have q135 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q130 q133 q134
               have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q125) (@Eq.refl Bool true)
               have q137 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q25)
               have q138 := @RankCircuits.Cash.Proof.preB ℝ _ q6 q25 q94 q31 300 300 q137
               have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q138 (@Eq.refl Bool true)
               have q140 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q125) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q120)
               have q141 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q136 q139 q140
               have q142 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q135 q141 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
               have q143 := RankCircuits.Cash.Proof.preL q6 _ _ _ 300 (@RankCircuits.Cash.Proof.epsL ℝ q8 q25)
               have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q143 rfl
               have q145 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 300 q25)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
               have q146 := Grains.Proof.invert _ _ _ _ _ q60 (@RankCircuits.Cash.Proof.normAtom ℝ q8 (q7⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q101 rfl) q144 q145
               have q147 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q148 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q107 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q149 := @RankCircuits.Cash.Proof.left1 ℝ _ q106 q108 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q107) RankCircuits.Cash.Proof.z q106 q148 (@RankCircuits.Cash.Proof.azr ℝ q8 q106)
               have q150 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q147 q149 (@RankCircuits.Cash.Proof.azl ℝ q8 q106)
               have q151 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q125 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q152 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q120 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q153 := @RankCircuits.Cash.Proof.left1 ℝ _ q119 q121 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q120) RankCircuits.Cash.Proof.z q119 q152 (@RankCircuits.Cash.Proof.azr ℝ q8 q119)
               have q154 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q153 q151 (@RankCircuits.Cash.Proof.azr ℝ q8 q119)
               have q155 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q150 q154 (@RankCircuits.Cash.Proof.aj ℝ q8 q106 q119)
               have q157 := RankCircuits.Cash.Proof.preL q6 _ _ _ 600 (@RankCircuits.Cash.Proof.epsL ℝ q8 q12)
               have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q157 rfl
               have q159 := RankCircuits.Cash.Proof.preL q6 _ _ _ 600 (@RankCircuits.Cash.Proof.epsL ℝ q8 q9)
               have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q159 rfl
               have q161 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q158 q160 (@RankCircuits.Cash.Proof.aj ℝ q8 q106 q119)
               have q164 := fun (q1 : ¬q4 ≤ (x.w.spent - q5 + q4 / q7) * q7) => have q100 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q99 (@RankCircuits.Cash.Proof.negLE ℝ _ q4 _ q1) :);
                 have q129 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q100 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q101 rfl) q128 :); have q156 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q129
                 (RankCircuits.Cash.Proof.heqMul _ _ _ q146 q142) q155 :); have q162 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q24 rfl) q156 q161 :);
                 have q163 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q15 q162 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q12 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q9 _ _
                 (@Eq.refl Bool true)) q79) :); (RankCircuits.Cash.Proof.hfalse q163 :)
               exact Classical.byContradiction q164)

theorem nn : 0 ≤ x.pot := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q3 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (Sound.ink (@sound P E W x))
   let q4 := SlotList.size x.bill.coupons
   have q5 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q2 q4)
   have q6 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
   let q7 : ℝ := Nat.cast (Scale.T P.s)
   have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q6) rfl
   have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q8
   have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 2 q6) rfl
   have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 4 4 q6) rfl
   have q12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10) q11
   have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 8 1 q6) rfl
   have q14 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q7) q13
   have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 9 9 q6) rfl
   have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q14 q15
   have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 18 18 q6) rfl
   have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
   have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 36 1 q6) rfl
   have q20 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q7) q19
   have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 37 37 q6) rfl
   have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q21
   have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 74 1 q6) rfl
   have q24 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q22 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q7) q23
   have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 75 75 q6) rfl
   have q26 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q24 q25
   have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 150 150 q6) rfl
   have q28 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q26 q27
   let q29 := RankCircuits.Cash.Proof.pre (pot x) 1 RankCircuits.Cash.Proof.eps
   have q30 := RankCircuits.Cash.Proof.preR q7 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q2 q29)
   have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
   have q32 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (pot x)) q28 q31
   have q33 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast q4)
   have q34 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 x.w.ink) q33 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre x.w.ink 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q36 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
   let q37 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q4) 1 RankCircuits.Cash.Proof.eps
   have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q39 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q38 q35 q36
   let q40 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 300 q29)
   let q41 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q37
   have q42 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node q40 q41) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre x.w.ink 1 RankCircuits.Cash.Proof.eps))
   have q43 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q2 q40 q41) q42
   have q44 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q32 (RankCircuits.Cash.Proof.normNeg _ _ _ q34 q39) q43
   have q45 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q44 (@pot_low P E W x)
   have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q47 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (pot x)) q46
   have q48 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
   have q49 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q47 q48
   have q51 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q52 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q51
   have q53 := Grains.Proof.lower _ _ _ q52 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q54 := Grains.Proof.lower _ _ _ q53 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q55 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q56 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q57 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q54 q55) (Grains.Proof.head _ _ _ _ q56)
   have q58 := Grains.Proof.lower _ _ _ q57 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 64 _ q56))
   have q59 := Grains.Proof.pre_pos _ 300 _ q58 Grains.Proof.eps_pos
   have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q30 rfl
   have q65 := fun (q1 : ¬0 ≤ pot x) => have q50 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q49 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q61 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q50
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q59 rfl) q60 :); have q62 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q45 q61 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ q41 _
     (@RankCircuits.Cash.Proof.left0 ℝ _ q40 q41 _ _ q41 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ q41)) (@RankCircuits.Cash.Proof.aj ℝ _ q41 _)) :);
     have q63 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q5 q62 (@RankCircuits.Cash.Proof.right0 ℝ _ q41 _ _ _ _ q38 (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
     have q64 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q3 q63 q35 :); (RankCircuits.Cash.Proof.hfalse q64 :)
   exact Classical.byContradiction q65)

/-- Potential moderate, so spare room for coupons and ink. -/
def Safe : Prop := x.pot ≤ (P.s.R : ℝ)^100

variable {x}

theorem Safe.ink (h : x.Safe) : x.w.ink ≤ P.s.H / 2 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.H P.s
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q5 := SlotList.size x.bill.coupons
   have q6 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q4 q5)
   have q7 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
   have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q7 rfl
   have q9 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q8
   let q10 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q10) rfl
   have q12 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q9 q11
   have q13 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 q2 2) q12
   have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q10 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 x.w.ink) (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q14) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q17 : ℝ := Nat.cast (Scale.T P.s)
   have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 2 2 q7) rfl
   have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q7) rfl)) q18
   have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 4 4 q7) rfl
   have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
   have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 8 1 q7) rfl
   have q23 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q17) q22
   have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 9 9 q7) rfl
   have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
   have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 18 18 q7) rfl
   have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q25 q26
   have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 36 1 q7) rfl
   have q29 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q27 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q17) q28
   have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 37 37 q7) rfl
   have q31 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q29 q30
   have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 74 1 q7) rfl
   have q33 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q31 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q17) q32
   have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 75 75 q7) rfl
   have q35 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q33 q34
   have q36 := RankCircuits.Cash.Proof.preB q17 _ _ _ 150 150 q7
   have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
   have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q35 q37
   have q39 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (pot x) 1 RankCircuits.Cash.Proof.eps)
   have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q17 _ _ _ 300 q39) rfl
   have q41 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (pot x)) q38 q40
   have q42 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast q5)
   have q43 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 x.w.ink) q42 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre x.w.ink 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q45 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
   let q46 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q5) 1 RankCircuits.Cash.Proof.eps
   have q47 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q44 q47 q45
   let q49 := RankCircuits.Cash.Proof.pre q17 300 (RankCircuits.Cash.Proof.pre (pot x) 1 RankCircuits.Cash.Proof.eps)
   have q50 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q49) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre x.w.ink 1 RankCircuits.Cash.Proof.eps))
     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q46))
   have q51 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q41 (RankCircuits.Cash.Proof.normNeg _ _ _ q43 q48) q50
   have q52 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q51 (@pot_low P E W x)
   let q55 : ℝ := Nat.cast (Scale.R P.s)
   have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q55 _ _ _ 2 1 q7) rfl
   have q57 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q7) rfl)) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q55) q56
   have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q55 _ _ _ 3 3 q7) rfl
   have q59 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q57 q58
   have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q55 _ _ _ 6 6 q7) rfl
   have q61 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q59 q60
   have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q55 _ _ _ 12 12 q7) rfl
   have q63 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q61 q62
   have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q55 _ _ _ 24 1 q7) rfl
   have q65 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q63 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q55) q64
   have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q55 _ _ _ 25 25 q7) rfl
   have q67 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q65 q66
   have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q55 _ _ _ 50 50 q7) rfl
   have q69 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q67 q68
   have q70 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (pot x) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (pot x)) q70
   have q72 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q69 q71 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q73 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q72 h
   have q74 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q75 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q74
   have q76 := Grains.Proof.lower _ _ _ q75 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q77 := Grains.Proof.lower _ _ _ q76 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q78 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q79 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q80 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q77 q78) (Grains.Proof.head _ _ _ _ q79)
   have q81 := Grains.Proof.lower _ _ _ q80 (@Grains.Proof.head _ q17 1000000 _ (@Grains.Proof.tail _ _ 64 _ q79))
   have q82 := Grains.Proof.pre_pos _ 300 _ q81 Grains.Proof.eps_pos
   have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q17 _ _ _ 300 q39) rfl
   let q84 := RankCircuits.Cash.Proof.pre q55 100 RankCircuits.Cash.Proof.eps
   have q85 := RankCircuits.Cash.Proof.preR q17 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q4 q84)
   have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
   let q87 := RankCircuits.Cash.Proof.pre q17 300 q84
   have q88 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q87) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q49)
   have q89 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q86 q83 q88
   have q90 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q73 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q82 rfl) q89
   have q92 := Grains.Proof.lower _ _ _ q81 (@Grains.Proof.head q17 _ 1000000 _ (@Grains.Proof.tail _ q17 1000000 _ (@Grains.Proof.tail _ _ 64 _ q79)))
   have q93 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail q17 _ 1000000 _ (@Grains.Proof.tail _ q17 1000000 _ (@Grains.Proof.tail _ _ 64 _ q79)))
   have q94 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail q17 _ 1000000 _ (@Grains.Proof.tail _ q17 1000000 _ (@Grains.Proof.tail _ _ 64 _ q79)))
   have q95 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q92 q93) (Grains.Proof.head _ _ _ _ q94) 0 1 _ 1 _ _ (Grains.Proof.nil q2) rfl
   have q96 := Grains.Proof.step _ _ _ q92 q93 100 0 _ 999900 RankCircuits.Cash.Proof.eps q10 q95 rfl
   have q97 := Grains.Proof.step _ _ _ q81 (@Grains.Proof.head q17 _ 1000000 _ (@Grains.Proof.tail _ q17 1000000 _ (@Grains.Proof.tail _ _ 64 _ q79))) 0 0 _ 999900000000 q84 q10 q96 rfl
   have q98 := Grains.Proof.step _ _ _ q80 (@Grains.Proof.head _ q17 1000000 _ (@Grains.Proof.tail _ _ 64 _ q79)) 300 0 _ 999899999999999700 q84 q10 q97 rfl
   have q99 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q77 q78) (Grains.Proof.head _ _ _ _ q79) 0 0 _ 999899999999999700000000 q87 q10 q98 rfl
   have q100 := Grains.Proof.step _ _ _ q77 q78 0 0 _ 63993599999999980800000000 q87 q10 q99 rfl
   have q101 := Grains.Proof.step _ _ _ q76 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047795199999999385600000000 q87 q10 q100 rfl
   have q102 := Grains.Proof.step _ _ _ q75 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65529446399999980339200000000 q87 q10 q101 rfl
   have q103 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q74 0 0 _ 65529446399999980339200000000 q87 q10 q102 rfl
   have q104 := Grains.Proof.repay 1000000 65529446399999980339200000000 13 q87 q10 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q87)
     (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10)) (Grains.Proof.b_one 1000000 rfl) q103 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q105 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q87) rfl
   have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q10) rfl
   let q108 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q87
   have q109 := @RankCircuits.Cash.Proof.aj ℝ q4 q108 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q10)
   have q110 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q106 q107 q109
   have q111 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q104 q105 q110
   have q112 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q92 q93) (Grains.Proof.head _ _ _ _ q94)
   have q113 := Grains.Proof.pre_pos _ 1 _ q112 Grains.Proof.eps_pos
   have q114 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q113 rfl
   have q115 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q10 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 1⟩) rfl
   have q116 := @RankCircuits.Cash.Proof.aj ℝ q4 q108 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q10)
   have q117 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q115 q116
   have q118 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q111 q114 q117
   have q120 := fun (q1 : ¬x.w.ink ≤ q2 / 2) => have q16 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q15 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q53 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q16 q52
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q44 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q54 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q6 q53 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q47 (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
     have q91 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q54 q90 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q49 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q119 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q91 q118 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q108 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q87 _ _ rfl)
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) q45) :); (RankCircuits.Cash.Proof.hfalse q119 :)
   exact Classical.byContradiction q120)

theorem Safe.length (h : x.Safe) : (x.bill.coupons.size : ℝ) ≤ P.s.H / 2 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (SlotList.size x.bill.coupons)
   let q3 := Scale.H P.s
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q6 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
   have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q6 rfl
   have q8 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q7
   let q9 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q9) rfl
   have q11 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q8 q10
   have q12 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 q3 2) q11
   have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q12 q13) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q16 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (Sound.ink (@sound P E W x))
   let q17 : ℝ := Nat.cast (Scale.T P.s)
   have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 2 2 q6) rfl
   have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q6) rfl)) q18
   have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 4 4 q6) rfl
   have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
   have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 8 1 q6) rfl
   have q23 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q17) q22
   have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 9 9 q6) rfl
   have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
   have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 18 18 q6) rfl
   have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q25 q26
   have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 36 1 q6) rfl
   have q29 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q27 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q17) q28
   have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 37 37 q6) rfl
   have q31 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q29 q30
   have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 74 1 q6) rfl
   have q33 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q31 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q17) q32
   have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 75 75 q6) rfl
   have q35 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q33 q34
   have q36 := RankCircuits.Cash.Proof.preB q17 _ _ _ 150 150 q6
   have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
   have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q35 q37
   have q39 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (pot x) 1 RankCircuits.Cash.Proof.eps)
   have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q17 _ _ _ 300 q39) rfl
   have q41 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (pot x)) q38 q40
   have q42 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 x.w.ink) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre x.w.ink 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q44 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
   let q45 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q47 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q46 q43 q44
   let q48 := RankCircuits.Cash.Proof.pre q17 300 (RankCircuits.Cash.Proof.pre (pot x) 1 RankCircuits.Cash.Proof.eps)
   have q49 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q48) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q45) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
     (RankCircuits.Cash.Proof.pre x.w.ink 1 RankCircuits.Cash.Proof.eps)))
   have q50 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q41 (RankCircuits.Cash.Proof.normNeg _ _ _ q42 q47) q49
   have q51 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q50 (@pot_low P E W x)
   have q52 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q16 q51 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ q43 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q53 : ℝ := Nat.cast (Scale.R P.s)
   have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q53 _ _ _ 2 1 q6) rfl
   have q55 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q6) rfl)) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q53) q54
   have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q53 _ _ _ 3 3 q6) rfl
   have q57 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q55 q56
   have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q53 _ _ _ 6 6 q6) rfl
   have q59 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q57 q58
   have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q53 _ _ _ 12 12 q6) rfl
   have q61 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q59 q60
   have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q53 _ _ _ 24 1 q6) rfl
   have q63 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q61 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q53) q62
   have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q53 _ _ _ 25 25 q6) rfl
   have q65 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q63 q64
   have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q53 _ _ _ 50 50 q6) rfl
   have q67 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q65 q66
   have q68 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (pot x) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q69 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (pot x)) q68
   have q70 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q67 q69 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q71 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q70 h
   have q72 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q73 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q72
   have q74 := Grains.Proof.lower _ _ _ q73 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q75 := Grains.Proof.lower _ _ _ q74 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q76 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q77 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q78 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q75 q76) (Grains.Proof.head _ _ _ _ q77)
   have q79 := Grains.Proof.lower _ _ _ q78 (@Grains.Proof.head _ q17 1000000 _ (@Grains.Proof.tail _ _ 64 _ q77))
   have q80 := Grains.Proof.pre_pos _ 300 _ q79 Grains.Proof.eps_pos
   have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q17 _ _ _ 300 q39) rfl
   let q82 := RankCircuits.Cash.Proof.pre q53 100 RankCircuits.Cash.Proof.eps
   have q83 := RankCircuits.Cash.Proof.preR q17 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q5 q82)
   have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
   let q85 := RankCircuits.Cash.Proof.pre q17 300 q82
   have q86 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q85) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q48)
   have q87 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q84 q81 q86
   have q88 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q71 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q80 rfl) q87
   have q89 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q52 q88 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q48 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _))
   have q91 := Grains.Proof.lower _ _ _ q79 (@Grains.Proof.head q17 _ 1000000 _ (@Grains.Proof.tail _ q17 1000000 _ (@Grains.Proof.tail _ _ 64 _ q77)))
   have q92 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail q17 _ 1000000 _ (@Grains.Proof.tail _ q17 1000000 _ (@Grains.Proof.tail _ _ 64 _ q77)))
   have q93 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail q17 _ 1000000 _ (@Grains.Proof.tail _ q17 1000000 _ (@Grains.Proof.tail _ _ 64 _ q77)))
   have q94 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q91 q92) (Grains.Proof.head _ _ _ _ q93) 0 1 _ 1 _ _ (Grains.Proof.nil q3) rfl
   have q95 := Grains.Proof.step _ _ _ q91 q92 100 0 _ 999900 RankCircuits.Cash.Proof.eps q9 q94 rfl
   have q96 := Grains.Proof.step _ _ _ q79 (@Grains.Proof.head q17 _ 1000000 _ (@Grains.Proof.tail _ q17 1000000 _ (@Grains.Proof.tail _ _ 64 _ q77))) 0 0 _ 999900000000 q82 q9 q95 rfl
   have q97 := Grains.Proof.step _ _ _ q78 (@Grains.Proof.head _ q17 1000000 _ (@Grains.Proof.tail _ _ 64 _ q77)) 300 0 _ 999899999999999700 q82 q9 q96 rfl
   have q98 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q75 q76) (Grains.Proof.head _ _ _ _ q77) 0 0 _ 999899999999999700000000 q85 q9 q97 rfl
   have q99 := Grains.Proof.step _ _ _ q75 q76 0 0 _ 63993599999999980800000000 q85 q9 q98 rfl
   have q100 := Grains.Proof.step _ _ _ q74 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047795199999999385600000000 q85 q9 q99 rfl
   have q101 := Grains.Proof.step _ _ _ q73 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65529446399999980339200000000 q85 q9 q100 rfl
   have q102 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q72 0 0 _ 65529446399999980339200000000 q85 q9 q101 rfl
   have q103 := Grains.Proof.repay 1000000 65529446399999980339200000000 13 q85 q9 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q85)
     (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9)) (Grains.Proof.b_one 1000000 rfl) q102 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q104 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q85) rfl
   have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q9) rfl
   let q107 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q85
   have q108 := @RankCircuits.Cash.Proof.aj ℝ q5 q107 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q9)
   have q109 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q105 q106 q108
   have q110 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q103 q104 q109
   have q111 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q91 q92) (Grains.Proof.head _ _ _ _ q93)
   have q112 := Grains.Proof.pre_pos _ 1 _ q111 Grains.Proof.eps_pos
   have q113 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q112 rfl
   have q114 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q9 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 1⟩) rfl
   have q115 := @RankCircuits.Cash.Proof.aj ℝ q5 q107 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q9)
   have q116 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q114 q115
   have q117 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q110 q113 q116
   have q119 := fun (q1 : ¬q2 ≤ q3 / 2) => have q15 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q14 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
     have q90 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q15 q89 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ q46 (@RankCircuits.Cash.Proof.azr ℝ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q118 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q90 q117 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q107 _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q85 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) q44) :); (RankCircuits.Cash.Proof.hfalse q118 :)
   exact Classical.byContradiction q119)

/-- Move on unreserved lot, keeping dormant bill. -/
structure Walk (x : State W) (l : P.Lot) (y : State W) : Prop where
  move : x.w.Move l y.w
  has : x.w.Has (l.prod x.bill.target.slots)
  bill : y.bill = x.bill

/-- Lift a move (with stock and space to spare) to the state geometry. -/
theorem Safe.walk (h : x.Safe) {l : P.Lot} {w' : P.Wallet} (good : W.good w')
    (mv : x.w.Move l w') (has : x.w.Has (l.prod x.bill.target.slots))
    (size : (l.size : ℝ) ≤ P.s.H / 2) :
    ∃ y : State W, y.w = w' ∧ x.Walk l y :=
  ⟨⟨w',good,by (set_option backward.isDefEq.respectTransparency false in
                let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                have q3 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Scale.H P.s)
                let q4 := RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 RankCircuits.Cash.Proof.eps
                have q5 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                let q6 := RankCircuits.Cash.Proof.pre w'.ink 1 RankCircuits.Cash.Proof.eps
                have q7 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                have q8 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 w'.ink) (RankCircuits.Cash.Proof.normNeg _ _ _ q3 q5) q7
                have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q11 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 w'.ink) q10
                have q12 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (SlotList.size l))
                have q13 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 x.w.ink) q12 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                let q14 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps
                let q15 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                have q16 := @RankCircuits.Cash.Proof.ajs ℝ q2 q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                let q17 := RankCircuits.Cash.Proof.pre x.w.ink 1 RankCircuits.Cash.Proof.eps
                have q18 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6) q15) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17)
                have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q13 q11 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q16 q18)
                have q20 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q19 (Move.ink mv)
                have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                have q23 := @RankCircuits.Cash.Rules.div_rule ℝ q2 (Scale.H P.s) 2
                have q24 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q24 rfl
                have q26 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q25
                have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q4) rfl
                have q28 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q3 q26 q27
                have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q30 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 x.w.ink) q29
                have q31 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q4) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                have q32 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q23 q28) q30 q31
                have q33 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q32 (ink h)
                have q34 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                have q35 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q29 q34 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                have q36 := @RankCircuits.Cash.Proof.aj ℝ q2 q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q4)
                have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q39 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q4) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
                have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q23 q28) (RankCircuits.Cash.Proof.normNeg _ _ _ q12 q38) q39
                have q41 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q40 size
                have q43 := fun (q1 : ¬w'.ink ≤ Scale.H P.s) => have q9 := (@RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ q8 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                  have q21 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q9 q20 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ q15 _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ q15 _ _ q15 q10 (@RankCircuits.Cash.Proof.azl ℝ _ q15))
                  (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q15 _)) :); have q37 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q21 q33
                  (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q35 q36) :); have q42 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q37 q41 (@RankCircuits.Cash.Proof.both ℝ _ q15 _ _ _ _ _ _ q38
                  (@RankCircuits.Cash.Proof.cLeaf ℝ _ q4 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q42 :)
                exact Classical.byContradiction q43),x.bill,x.length,x.owned,mv.survive has⟩,
    rfl,mv,has,rfl⟩

variable {l : P.Lot}

/-- Leaving dormant alone cannot decrease its value (cold ask does not increase). -/
theorem Walk.claim (h : x.Walk l y) :
    x.bill.claim x.w ≤ y.bill.claim y.w := by
  rw [h.bill]
  apply Bill.claim_mono
  rw [Coupon.ask_eq,Coupon.ask_eq]
  refine Finset.expect_le_expect fun t _ => h.move.cold _ ?_
  rw [Coupon.slots_saw]
  exact (h.has.fresh x.bill.ticket.noise.slots).of_bag (by simp only [SlotList.bag_prod,add_assoc])

theorem Walk.pot (h : x.Walk l y) :
    y.pot ≤ x.pot + (y.w.spent - x.w.spent) + l.size / (P.s.T : ℝ)^300 := by
  unfold State.pot
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := y.w.spent
   let q3 := Bill.claim y.bill y.w
   let q4 : ℝ := Nat.cast (SlotList.size y.bill.coupons)
   let q5 : ℝ := Nat.cast (Scale.T P.s)
   let q6 := q5 ^ 300
   let q7 := Bill.claim x.bill x.w
   let q8 := x.w.ink
   let q9 : ℝ := Nat.cast (SlotList.size x.bill.coupons)
   let q10 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q11 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
   have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q7) q12
   let q14 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   let q15 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   have q16 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14) q15
   have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q3) q13 q16
   have q18 := @RankCircuits.Cash.Proof.certify _ q10 RankCircuits.Cash.Proof.Kind.ge _ _ _ q17 (claim h)
   have q19 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q20 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q19
   have q21 := Grains.Proof.lower _ _ _ q20 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q22 := Grains.Proof.lower _ _ _ q21 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q23 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q24 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q25 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q22 q23) (Grains.Proof.head _ _ _ _ q24)
   have q26 := Grains.Proof.lower _ _ _ q25 (@Grains.Proof.head _ q5 1000000 _ (@Grains.Proof.tail _ _ 64 _ q24))
   have q27 := Grains.Proof.pre_pos _ 300 _ q26 Grains.Proof.eps_pos
   let q28 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   let q29 := q6⁻¹
   have q30 := RankCircuits.Cash.Proof.preR q29 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q28)
   have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 (@Eq.refl Bool true)
   let q32 := RankCircuits.Cash.Proof.pre y.w.ink 1 RankCircuits.Cash.Proof.eps
   have q33 := RankCircuits.Cash.Proof.preR q29 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q32)
   have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 (@Eq.refl Bool true)
   let q35 := RankCircuits.Cash.Proof.pre q29 1 q28
   let q36 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35
   let q37 := RankCircuits.Cash.Proof.pre q29 1 q32
   let q38 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q37
   have q39 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q31 q34 (@RankCircuits.Cash.Proof.aj ℝ q10 q36 q38)
   have q40 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ q4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
     (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q39
   have q41 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q6) q40
   have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q43 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q3) q42
   let q44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
   let q45 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q46 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q2) q43 (@RankCircuits.Cash.Proof.aj ℝ q10 q44 q45)
   have q47 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q44 q36) (RankCircuits.Cash.Proof.node q38 q45)
   have q48 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q10 q44 q36) (@RankCircuits.Cash.Proof.ajs ℝ q10 q45 q38) q47
   have q49 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q46 q41 q48
   let q50 := RankCircuits.Cash.Proof.pre q29 1 RankCircuits.Cash.Proof.eps
   have q51 := RankCircuits.Cash.Proof.preL q8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q50)
   have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 (@Eq.refl Bool true)
   have q53 := RankCircuits.Cash.Proof.preL q9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q50)
   have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 (@Eq.refl Bool true)
   let q55 := RankCircuits.Cash.Proof.pre q8 1 q50
   let q56 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   let q57 := RankCircuits.Cash.Proof.pre q9 1 q50
   let q58 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   have q59 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q52 q54 (@RankCircuits.Cash.Proof.aj ℝ q10 q56 q58)
   have q60 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ q8 q9 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q8) (@RankCircuits.Cash.Proof.normAtom ℝ _ q9) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.normAtom ℝ q10 q29) q59
   have q61 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q6) q60
   have q62 := @RankCircuits.Cash.Proof.normAtom ℝ q10 x.w.spent
   have q63 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q62 q13 (@RankCircuits.Cash.Proof.aj ℝ _ _ q15)
   let q64 := RankCircuits.Cash.Proof.pre x.w.spent 1 RankCircuits.Cash.Proof.eps
   have q65 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64) q56
   let q66 := RankCircuits.Cash.Proof.node q15 q58
   have q67 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q56 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64)) q66
   have q68 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q65 (@RankCircuits.Cash.Proof.aj ℝ q10 q15 q58) q67
   have q69 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q63 q61 q68
   have q70 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := @RankCircuits.Cash.Proof.aj ℝ q10 q44 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q64)
   have q72 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q62 q70) q71
   let q73 := RankCircuits.Cash.Proof.node q44 q56
   have q74 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q10 q56 q44) q70 (@RankCircuits.Cash.Proof.azr ℝ q10 q73)
   have q75 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q74 (@RankCircuits.Cash.Proof.aj ℝ q10 q73 q66)
   have q76 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q69 q72 q75
   have q77 := @RankCircuits.Cash.Rules.div_rule ℝ q10 (Nat.cast (SlotList.size l)) q6
   have q78 := @RankCircuits.Cash.Proof.normAtom ℝ q10 (Nat.cast (SlotList.size l))
   let q79 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps
   have q80 := RankCircuits.Cash.Proof.preR q29 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q79)
   have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q80 (@Eq.refl Bool true)
   have q82 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q78 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q29) q81
   have q83 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q76 (Eq.trans q77 q82) (@RankCircuits.Cash.Proof.left0 ℝ _ q73 q66 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q44 q56 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q44 _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q56)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q66))
   have q84 := @RankCircuits.Cash.Proof.azl ℝ q10 RankCircuits.Cash.Proof.z
   have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q87 := RankCircuits.Cash.Proof.pre q29 1 q79
   have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q89 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q88 q86 q84
   have q90 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q89 q85 q84
   have q91 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q93 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   let q94 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q57
   have q95 := @RankCircuits.Cash.Proof.both ℝ _ q15 q58 q93 q94 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q91 q92 q84
   have q96 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q90 q95 q84
   let q97 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q87
   have q98 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q86 (@RankCircuits.Cash.Proof.azr ℝ q10 q97)
   let q99 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q55
   let q100 := RankCircuits.Cash.Proof.node q99 q36
   have q101 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q98 (@RankCircuits.Cash.Proof.ajs ℝ q10 q36 q99) (@RankCircuits.Cash.Proof.aj ℝ q10 q97 q100)
   let q102 := RankCircuits.Cash.Proof.node q93 q38
   have q103 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q10 q38 q93) (@RankCircuits.Cash.Proof.aj ℝ q10 q102 q94)
   let q104 := RankCircuits.Cash.Proof.node q102 q94
   have q105 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q103 (@RankCircuits.Cash.Proof.aj ℝ q10 q104 q45)
   have q106 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q97 q100) (RankCircuits.Cash.Proof.node q104 q45)
   have q107 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q101 q105 q106
   have q108 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q49 (RankCircuits.Cash.Proof.normNeg _ _ _ q83 q96) q107
   have q110 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q55 RankCircuits.Cash.Proof.eps q55 300 (@RankCircuits.Cash.Proof.epsR ℝ q10 q55)
   have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q110 (@Eq.refl Bool true)
   have q112 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q35 RankCircuits.Cash.Proof.eps q35 300 (@RankCircuits.Cash.Proof.epsR ℝ q10 q35)
   have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q112 (@Eq.refl Bool true)
   let q114 := RankCircuits.Cash.Proof.pre q5 300 q55
   let q115 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q114
   let q116 := RankCircuits.Cash.Proof.pre q5 300 q35
   let q117 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q116
   have q118 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q111 q113 (@RankCircuits.Cash.Proof.aj ℝ q10 q115 q117)
   have q119 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q87 RankCircuits.Cash.Proof.eps q87 300 (@RankCircuits.Cash.Proof.epsR ℝ q10 q87)
   have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q119 (@Eq.refl Bool true)
   let q121 := RankCircuits.Cash.Proof.pre q5 300 q87
   let q122 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q121
   let q123 := RankCircuits.Cash.Proof.node q115 q117
   have q124 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q120 q118 (@RankCircuits.Cash.Proof.ajs ℝ q10 q122 q123)
   have q125 := RankCircuits.Cash.Proof.preR q5 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q10 q11)
   have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q125 rfl
   have q127 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q37 RankCircuits.Cash.Proof.eps q37 300 (@RankCircuits.Cash.Proof.epsR ℝ q10 q37)
   have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 (@Eq.refl Bool true)
   let q129 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 300 q11)
   let q130 := RankCircuits.Cash.Proof.pre q5 300 q37
   let q131 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q130
   have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q126 q128 (@RankCircuits.Cash.Proof.ajs ℝ q10 q129 q131)
   have q133 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q57 RankCircuits.Cash.Proof.eps q57 300 (@RankCircuits.Cash.Proof.epsR ℝ q10 q57)
   have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q133 (@Eq.refl Bool true)
   let q135 := RankCircuits.Cash.Proof.node q131 q129
   let q136 := RankCircuits.Cash.Proof.pre q5 300 q57
   let q137 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q136
   have q138 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q132 q134 (@RankCircuits.Cash.Proof.aj ℝ q10 q135 q137)
   have q139 := RankCircuits.Cash.Proof.preR q5 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q10 q14)
   have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q139 rfl
   let q141 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 300 q14)
   have q142 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q135 q137) q141
   have q143 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q138 q140 q142
   have q144 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q124 q143 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q146 := @RankCircuits.Cash.Proof.epsL ℝ q10 RankCircuits.Cash.Proof.eps
   have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q146) rfl
   have q148 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q5 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5)) q147
   have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q146) rfl
   have q150 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q148 q149
   have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 4 4 q146) rfl
   have q152 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q150 q151
   have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 8 1 q146) rfl
   have q154 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q152 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q5) q153
   have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 9 9 q146) rfl
   have q156 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q154 q155
   have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 18 18 q146) rfl
   have q158 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q156 q157
   have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 36 1 q146) rfl
   have q160 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q158 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q5) q159
   have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 37 37 q146) rfl
   have q162 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q160 q161
   have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 74 1 q146) rfl
   have q164 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q162 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q5) q163
   have q165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 75 75 q146) rfl
   have q166 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q164 q165
   have q167 := RankCircuits.Cash.Proof.preB q5 _ _ _ 150 150 q146
   have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q167 rfl
   have q169 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q166 q168
   have q170 := RankCircuits.Cash.Proof.preL q5 _ _ _ 300 (@RankCircuits.Cash.Proof.epsL ℝ q10 q50)
   have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q170 rfl
   have q172 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 300 q50)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q173 := Grains.Proof.invert _ _ _ _ _ q169 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q29) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q27 rfl) q171 q172
   have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q79) rfl
   have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q28) (@Eq.refl Bool true)
   let q176 := RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps
   have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q176) rfl
   let q178 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28
   let q179 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q176
   have q180 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q175 q177 (@RankCircuits.Cash.Proof.aj ℝ q10 q178 q179)
   let q181 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q79
   let q182 := RankCircuits.Cash.Proof.node q178 q179
   have q183 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q174 q180 (@RankCircuits.Cash.Proof.aj ℝ q10 q181 q182)
   have q184 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q50 RankCircuits.Cash.Proof.eps q50 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q50)
   have q185 := @RankCircuits.Cash.Proof.preL ℝ _ q5 q50 q176 q55 300 q184
   have q186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q185 (@Eq.refl Bool true)
   have q187 := RankCircuits.Cash.Proof.preL q29 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q28)
   have q188 := @RankCircuits.Cash.Proof.preL ℝ _ q5 q50 q28 q35 300 q187
   have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q188 (@Eq.refl Bool true)
   let q190 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q116
   let q191 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q114
   have q192 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q189 q186 (@RankCircuits.Cash.Proof.ajs ℝ q10 q190 q191)
   have q193 := RankCircuits.Cash.Proof.preL q29 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q79)
   have q194 := @RankCircuits.Cash.Proof.preL ℝ _ q5 q50 q79 q87 300 q193
   have q195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q194 (@Eq.refl Bool true)
   let q196 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q121
   let q197 := RankCircuits.Cash.Proof.node q191 q190
   have q198 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q195 q192 (@RankCircuits.Cash.Proof.ajs ℝ q10 q196 q197)
   have q199 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q183 q198 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q200 := RankCircuits.Cash.Proof.preL q29 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q32)
   have q201 := @RankCircuits.Cash.Proof.preL ℝ _ q5 q50 q32 q37 300 q200
   have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q201 (@Eq.refl Bool true)
   have q203 := RankCircuits.Cash.Proof.preR q9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q50)
   let q204 := RankCircuits.Cash.Proof.pre q9 1 RankCircuits.Cash.Proof.eps
   have q205 := @RankCircuits.Cash.Proof.preL ℝ _ q5 q50 q204 q57 300 q203
   have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q205 (@Eq.refl Bool true)
   let q207 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q130
   let q208 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q136
   have q209 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q202 q206 (@RankCircuits.Cash.Proof.aj ℝ q10 q207 q208)
   have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q32) rfl
   have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q204) (@Eq.refl Bool true)
   let q212 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32
   let q213 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q204
   have q214 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q210 q211 (@RankCircuits.Cash.Proof.aj ℝ q10 q212 q213)
   have q215 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.node q212 q213) (RankCircuits.Cash.Proof.node q207 q208)
   have q216 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q214 q209 q215
   have q217 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q199 q216 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q218 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q219 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q116 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q220 := @RankCircuits.Cash.Proof.both ℝ _ q115 q117 q191 q190 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q218 q219 q84
   have q221 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q121 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q222 := @RankCircuits.Cash.Proof.both ℝ _ q123 q122 q197 q196 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q220 q221 q84
   have q223 := @RankCircuits.Cash.Proof.azl ℝ q10 (RankCircuits.Cash.Proof.node q181 q182)
   have q224 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q222 q223
   have q225 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q130 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q226 := @RankCircuits.Cash.Proof.left0 ℝ _ q131 q129 q207 RankCircuits.Cash.Proof.z q129 q225 (@RankCircuits.Cash.Proof.azl ℝ q10 q129)
   have q227 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q136 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q228 := @RankCircuits.Cash.Proof.both ℝ _ q135 q137 q207 q208 q129 RankCircuits.Cash.Proof.z q129 q226 q227 (@RankCircuits.Cash.Proof.azr ℝ q10 q129)
   let q229 := RankCircuits.Cash.Proof.node q212 q141
   have q230 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q10 q141 q212) (@RankCircuits.Cash.Proof.aj ℝ q10 q229 q213)
   let q231 := RankCircuits.Cash.Proof.node q229 q213
   have q232 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q228 q230 (@RankCircuits.Cash.Proof.aj ℝ q10 q129 q231)
   have q233 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q224 q232 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q235 := @congrArg _ ℕ _ _ (fun b => SlotList.size b.coupons) (bill h)
   have q236 := @RankCircuits.Cash.Proof.sendCmp ℝ q10 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.eq (SlotList.size y.bill.coupons) (SlotList.size x.bill.coupons) q235
   have q237 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q238 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q28
   have q239 := @RankCircuits.Cash.Proof.normNeg ℝ _ q4 q178 q238 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q4) q237
   let q240 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q204
   have q241 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q9) q239 (@RankCircuits.Cash.Proof.ajs ℝ q10 q240 q238)
   have q242 := RankCircuits.Cash.Proof.certify _ _ _ _ q241 q236
   have q243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q28) rfl
   have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q204) (@Eq.refl Bool true)
   have q245 := @RankCircuits.Cash.Proof.mulL ℝ _ q238 q240 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q178 q213 (RankCircuits.Cash.Proof.node q178 q213) q243 q244 (@RankCircuits.Cash.Proof.aj ℝ q10 q178 q213)
   have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q28) rfl
   have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q204) rfl
   have q248 := @RankCircuits.Cash.Proof.mulL ℝ _ q178 q213 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q238 q240 (RankCircuits.Cash.Proof.node q238 q240) q246 q247 (@RankCircuits.Cash.Proof.aj ℝ q10 q238 q240)
   have q249 := RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q242 q245) q248
   have q250 := @RankCircuits.Cash.Proof.left0 ℝ _ q178 q179 q238 RankCircuits.Cash.Proof.z q179 q237 (@RankCircuits.Cash.Proof.azl ℝ q10 q179)
   let q251 := RankCircuits.Cash.Proof.node q181 q179
   have q252 := @RankCircuits.Cash.Proof.left1 ℝ _ q181 q182 q238 q179 q251 q250 (@RankCircuits.Cash.Proof.aj ℝ q10 q181 q179)
   have q253 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q204 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q254 := @RankCircuits.Cash.Proof.left1 ℝ _ q229 q213 q240 RankCircuits.Cash.Proof.z q229 q253 (@RankCircuits.Cash.Proof.azr ℝ q10 q229)
   let q255 := RankCircuits.Cash.Proof.node q129 q229
   have q256 := @RankCircuits.Cash.Proof.left1 ℝ _ q129 q231 q240 q229 q255 q254 (@RankCircuits.Cash.Proof.aj ℝ q10 q129 q229)
   have q257 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q252 q256 (@RankCircuits.Cash.Proof.aj ℝ q10 q251 q255)
   have q259 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q8) q78 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q260 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q261 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 y.w.ink) q260
   have q262 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q79) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q176)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32)
   have q263 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q259 q261 q262
   have q264 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q263 (Move.ink (move h))
   have q265 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q266 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q176 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q267 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q265 q266 q84
   have q268 := @RankCircuits.Cash.Proof.left0 ℝ _ q212 q141 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32) RankCircuits.Cash.Proof.z q141 q260 (@RankCircuits.Cash.Proof.azl ℝ q10 q141)
   have q269 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q268 (@RankCircuits.Cash.Proof.aj ℝ q10 q129 q141)
   have q270 := @RankCircuits.Cash.Proof.azl ℝ q10 (RankCircuits.Cash.Proof.node q129 q141)
   have q271 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q267 q269 q270
   have q273 := RankCircuits.Cash.Proof.preL q5 _ _ _ 300 (@RankCircuits.Cash.Proof.epsL ℝ q10 q11)
   have q274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q273 rfl
   have q275 := RankCircuits.Cash.Proof.preL q5 _ _ _ 300 (@RankCircuits.Cash.Proof.epsL ℝ q10 q14)
   have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q275 rfl
   have q277 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q274 q276 (@RankCircuits.Cash.Proof.aj ℝ q10 q129 q141)
   have q280 := fun (q1 : ¬q2 - q3 + (y.w.ink + q4) / q6 ≤ x.w.spent - q7 + (q8 + q9) / q6 + (q2 - x.w.spent) + Nat.cast (SlotList.size l) / q6) => have q109 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q108
     (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q145 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q109 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q27 rfl) q144 :);
     have q234 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q145 (RankCircuits.Cash.Proof.heqMul _ _ _ q173 q217) q233 :);
     have q258 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q234 q249 q257 :); have q272 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q258 q264 q271 :);
     have q278 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q27 rfl) q272 q277 :); have q279 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q18 q278
     (@RankCircuits.Cash.Proof.both ℝ _ q15 _ q93 q45 _ _ _ q91 q42 q84) :); (RankCircuits.Cash.Proof.hfalse q279 :)
   exact Classical.byContradiction q280)

theorem Walk.pot_bill (h : x.Walk l y) :
    y.pot ≤ x.pot + l.bill + l.size / (P.s.T : ℝ)^300 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (SlotList.size l)
   let q3 : ℝ := Nat.cast (Scale.T P.s)
   let q4 := q3 ^ 300
   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (State.pot y)
   let q7 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q8 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q7)
   have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 (@Eq.refl Bool true)
   have q10 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q4⁻¹)) q9
   have q11 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 q2 q4) q10
   have q12 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (State.pot x)
   have q13 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Lot.bill l)
   let q14 := RankCircuits.Cash.Proof.pre (State.pot x) 1 RankCircuits.Cash.Proof.eps
   let q15 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   let q16 := RankCircuits.Cash.Proof.pre (Lot.bill l) 1 RankCircuits.Cash.Proof.eps
   let q17 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16
   have q18 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q12 q13 (@RankCircuits.Cash.Proof.aj ℝ q5 q15 q17)
   let q19 := RankCircuits.Cash.Proof.pre q2 1 q7
   let q20 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19
   have q21 := @RankCircuits.Cash.Proof.aj ℝ q5 q15 (RankCircuits.Cash.Proof.node q17 q20)
   have q22 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q17 q20) q21
   have q23 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q18 q11 q22
   have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q25 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
   have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := @RankCircuits.Cash.Proof.both ℝ _ q17 q20 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q16) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q19) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q26 q27 q25
   have q29 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q24 q28 q25
   have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q6 (RankCircuits.Cash.Proof.normNeg _ _ _ q23 q29) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q32 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q33 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q32
   have q34 := Grains.Proof.lower _ _ _ q33 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q35 := Grains.Proof.lower _ _ _ q34 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q36 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q37 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q38 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q35 q36) (Grains.Proof.head _ _ _ _ q37)
   have q39 := Grains.Proof.lower _ _ _ q38 (@Grains.Proof.head _ q3 1000000 _ (@Grains.Proof.tail _ _ 64 _ q37))
   have q40 := Grains.Proof.pre_pos _ 300 _ q39 Grains.Proof.eps_pos
   have q41 := RankCircuits.Cash.Proof.preR q3 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q5 q14)
   have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q41 rfl
   let q43 := RankCircuits.Cash.Proof.pre (State.pot y) 1 RankCircuits.Cash.Proof.eps
   have q44 := RankCircuits.Cash.Proof.preR q3 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q5 q43)
   have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
   let q46 := RankCircuits.Cash.Proof.pre q3 300 q14
   let q47 := RankCircuits.Cash.Proof.pre q3 300 q43
   let q48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47
   have q49 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q46) q48
   have q50 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q42 q45 q49
   have q51 := RankCircuits.Cash.Proof.preR q3 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q5 q16)
   have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q51 rfl
   have q53 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q19 RankCircuits.Cash.Proof.eps q19 300 (@RankCircuits.Cash.Proof.epsR ℝ q5 q19)
   have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q53 (@Eq.refl Bool true)
   let q55 := RankCircuits.Cash.Proof.pre q3 300 q16
   let q56 := RankCircuits.Cash.Proof.pre q3 300 q19
   let q57 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q56
   have q58 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q55) q57
   have q59 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q52 q54 q58
   have q60 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q50 q59 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q62 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
   have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q62) rfl
   have q64 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q63
   have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q62) rfl
   have q66 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q64 q65
   have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 4 q62) rfl
   have q68 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q66 q67
   have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 8 1 q62) rfl
   have q70 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q68 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q69
   have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 9 9 q62) rfl
   have q72 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q70 q71
   have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 18 18 q62) rfl
   have q74 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q72 q73
   have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 36 1 q62) rfl
   have q76 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q74 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q75
   have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 37 37 q62) rfl
   have q78 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q76 q77
   have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 74 1 q62) rfl
   have q80 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q78 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q79
   have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 75 75 q62) rfl
   have q82 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q80 q81
   have q83 := RankCircuits.Cash.Proof.preB q3 _ _ _ 150 150 q62
   have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
   have q85 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q82 q84
   have q86 := RankCircuits.Cash.Proof.preL q3 _ _ _ 300 (@RankCircuits.Cash.Proof.epsL ℝ q5 q7)
   have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
   have q88 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 300 q7)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q89 := Grains.Proof.invert _ _ _ _ _ q85 (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) q87 q88
   let q90 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q90) rfl
   have q92 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q7 RankCircuits.Cash.Proof.eps q7 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q7)
   have q93 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q7 q90 q19 300 q92
   have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 (@Eq.refl Bool true)
   have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q91 q94 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q97 := RankCircuits.Cash.Proof.pre x.w.spent 1 RankCircuits.Cash.Proof.eps
   have q98 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q99 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 x.w.spent) q98
   let q100 := RankCircuits.Cash.Proof.pre y.w.spent 1 RankCircuits.Cash.Proof.eps
   let q101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q100
   let q102 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q97
   have q103 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 y.w.spent) q99 (@RankCircuits.Cash.Proof.aj ℝ q5 q101 q102)
   have q104 := @RankCircuits.Cash.Proof.aj ℝ q5 q101 (RankCircuits.Cash.Proof.node q15 q102)
   have q105 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q15 q102) q104
   have q106 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q12 q103 q105
   have q107 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q106 q11 (@RankCircuits.Cash.Proof.aj ℝ _ _ q20)
   have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q109 := @RankCircuits.Cash.Proof.aj ℝ q5 q102 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
   let q110 := RankCircuits.Cash.Proof.node q102 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
   have q111 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q109 (@RankCircuits.Cash.Proof.aj ℝ q5 q15 q110)
   let q112 := RankCircuits.Cash.Proof.node q15 q110
   have q113 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q111 (@RankCircuits.Cash.Proof.aj ℝ q5 q101 q112)
   have q114 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q101 q112) q20
   have q115 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q113 q114
   have q116 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q107 (RankCircuits.Cash.Proof.normNeg _ _ _ q6 q108) q115
   have q117 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q116 (pot h)
   have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
   have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q44 rfl
   have q120 := RankCircuits.Cash.Proof.preR q3 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q5 q97)
   have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q120 rfl
   let q122 := RankCircuits.Cash.Proof.pre q3 300 q97
   let q123 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q122
   let q124 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47
   have q125 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q121 q119 (@RankCircuits.Cash.Proof.ajs ℝ q5 q123 q124)
   let q126 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46
   let q127 := RankCircuits.Cash.Proof.node q124 q123
   have q128 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q118 q125 (@RankCircuits.Cash.Proof.aj ℝ q5 q126 q127)
   have q129 := RankCircuits.Cash.Proof.preR q3 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q5 q100)
   have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q129 rfl
   let q131 := RankCircuits.Cash.Proof.pre q3 300 q100
   let q132 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q131
   let q133 := RankCircuits.Cash.Proof.node q126 q127
   have q134 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q130 q128 (@RankCircuits.Cash.Proof.aj ℝ q5 q132 q133)
   have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
   have q136 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q132 q133) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q56)
   have q137 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q134 q135 q136
   have q138 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q117 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) q137
   let q139 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q90
   let q140 := RankCircuits.Cash.Proof.node q123 q139
   have q141 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q123 q139) (@RankCircuits.Cash.Proof.aj ℝ q5 q124 q140)
   let q142 := RankCircuits.Cash.Proof.node q124 q140
   have q143 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q141 (@RankCircuits.Cash.Proof.aj ℝ q5 q126 q142)
   let q144 := RankCircuits.Cash.Proof.node q126 q142
   have q145 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q143 (@RankCircuits.Cash.Proof.aj ℝ q5 q132 q144)
   have q146 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q147 := RankCircuits.Cash.Proof.node q132 q144
   have q148 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q145 q146 (@RankCircuits.Cash.Proof.azr ℝ q5 q147)
   have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q90) rfl
   have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q93 rfl
   have q151 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q149 q150 (@RankCircuits.Cash.Proof.aj ℝ q5 q139 q57)
   have q152 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q138 (RankCircuits.Cash.Proof.heqMul _ _ _ q89 q151) q148
   have q153 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 x.w.spent) q13 (@RankCircuits.Cash.Proof.aj ℝ _ _ q17)
   have q154 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q155 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 y.w.spent) q154
   have q156 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q97) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q100)
   have q157 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q100) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q97)) q17
   have q158 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q156 q157
   have q159 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q153 q155 q158
   have q160 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q159 (Move.spent (move h))
   have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
   have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q129 rfl
   have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q120 rfl
   let q164 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q131
   let q165 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q122
   have q166 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q162 q163 (@RankCircuits.Cash.Proof.aj ℝ q5 q164 q165)
   let q167 := RankCircuits.Cash.Proof.node q164 q165
   let q168 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   have q169 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q166 q161 (@RankCircuits.Cash.Proof.aj ℝ q5 q167 q168)
   have q170 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q160 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) q169
   have q171 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q131 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q122 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q173 := @RankCircuits.Cash.Proof.left0 ℝ _ q123 q139 q165 RankCircuits.Cash.Proof.z q139 q172 (@RankCircuits.Cash.Proof.azl ℝ q5 q139)
   let q174 := RankCircuits.Cash.Proof.node q124 q139
   have q175 := @RankCircuits.Cash.Proof.left1 ℝ _ q124 q140 q165 q139 q174 q173 (@RankCircuits.Cash.Proof.aj ℝ q5 q124 q139)
   have q176 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q175 (@RankCircuits.Cash.Proof.aj ℝ q5 q126 q174)
   let q177 := RankCircuits.Cash.Proof.node q126 q174
   have q178 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q171 q176 (@RankCircuits.Cash.Proof.azl ℝ q5 q177)
   have q179 := @RankCircuits.Cash.Proof.right0 ℝ _ q167 q168 q147 q177 (RankCircuits.Cash.Proof.node q177 q168) q178 (@RankCircuits.Cash.Proof.aj ℝ q5 q177 q168)
   have q180 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q152 q170 q179
   have q181 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q182 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q183 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q184 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q185 := @RankCircuits.Cash.Proof.both ℝ _ q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q90) q124 q139 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q183 q184 q25
   have q186 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q182 q185 q25
   have q187 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q186 q181 q25
   have q189 := fun (q1 : ¬State.pot y ≤ State.pot x + Lot.bill l + q2 / q4) => have q31 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q30 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q61 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q31 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) q60 :); have q96 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q61
     (RankCircuits.Cash.Proof.heqMul _ _ _ q89 q95) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q48 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q48 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ q57 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q56 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q188 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q96 q180 q187 :); (RankCircuits.Cash.Proof.hfalse q188 :)
   exact Classical.byContradiction q189)

/-- Radius cost of a walk controlled by lot size. -/
theorem Walk.below (h : x.Walk l y)
    (le : l.size * (P.s.M : ℝ)^5 ≤ d) :
    x.Below d y :=
  ⟨(h.move.gap h.has.left).mono (by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                     have q3 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (SlotList.size l)
                                     have q4 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                       (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q3
                                     have q5 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                     have q6 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q5
                                     have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                     have q8 := Grains.Proof.lower _ _ _ q7 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                     have q9 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                     have q10 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                     let q11 : ℝ := Nat.cast P.s.M
                                     have q12 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q8 q9) (Grains.Proof.head _ _ _ _ q10) 0 5 _ 5 _ _ (Grains.Proof.nil q11) rfl
                                     let q13 := RankCircuits.Cash.Proof.pre q11 5 RankCircuits.Cash.Proof.eps
                                     have q14 := Grains.Proof.step _ _ _ q8 q9 0 0 _ 320 RankCircuits.Cash.Proof.eps q13 q12 rfl
                                     have q15 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                       (Scale.grain P.s))))) 0 0 _ 10240 RankCircuits.Cash.Proof.eps q13 q14 rfl
                                     have q16 := Grains.Proof.step _ _ _ q6 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 327680 RankCircuits.Cash.Proof.eps q13 q15 rfl
                                     have q17 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 327680 RankCircuits.Cash.Proof.eps q13 q16 rfl
                                     let q18 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                                     have q19 := Grains.Proof.repay 1000000 327680 13 RankCircuits.Cash.Proof.eps q13 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q18) (Grains.Proof.b_one 1000000 rfl) q17 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q20 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                     have q21 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                     have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q21 rfl
                                     have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q13) rfl
                                     have q24 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                       ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q13)
                                     have q25 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q22 q23 q24
                                     have q26 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q19 q20 q25
                                     have q27 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q8 q9) (Grains.Proof.head _ _ _ _ q10)
                                     have q28 := Grains.Proof.pre_pos _ 5 _ q27 Grains.Proof.eps_pos
                                     have q29 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q28 rfl
                                     have q30 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q18
                                     have q31 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q13 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                       (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                     have q32 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q26 q29 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q31 q30)
                                     let q33 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps
                                     have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q33) rfl
                                     have q35 := RankCircuits.Cash.Proof.preR q11 _ _ _ 5 (@RankCircuits.Cash.Proof.epsR ℝ q2 q33)
                                     have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                                     let q37 := RankCircuits.Cash.Proof.pre q11 5 q33
                                     have q38 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q33) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q37)
                                     have q39 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q34 q36 q38
                                     have q40 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q4 q32 q39
                                     have q41 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (SlotList.size l))
                                     have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 2 2 q21) rfl
                                     have q43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q11 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q11 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q11))
                                       (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q11 _ _ _ 1 1 q21) rfl)) q42
                                     have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 4 1 q21) rfl
                                     have q45 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q43 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q11) q44
                                     have q46 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q41 q45 q36
                                     have q47 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q48 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast (SlotList.size l) * q11 ^ 5) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q37) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q37) q46 q47
                                     have q49 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 d) q48 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                     have q50 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q49 le
                                     have q51 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q52 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 d) q51
                                     have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q41 q52 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                     have q57 := fun (q1 : ¬Nat.cast (SlotList.size l) ≤ d) => have q54 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q53 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                       have q55 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q50 q54 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q51 (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q56 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q40 q55
                                       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q47 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q33 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q56 :)
                                     exact Classical.byContradiction q57)),
    by (set_option backward.isDefEq.respectTransparency false in
        let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
        have q3 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (SlotList.size l)
        have q4 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
          (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q3
        have q5 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
        have q6 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q5
        have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
        have q8 := Grains.Proof.lower _ _ _ q7 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
        have q9 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
        have q10 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
        have q11 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q8 q9) (Grains.Proof.head _ _ _ _ q10)
        let q12 : ℝ := Nat.cast (Scale.T P.s)
        have q13 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q10)) 300 300 _ 0 _ _ (Grains.Proof.nil q12) rfl
        let q14 := RankCircuits.Cash.Proof.pre q12 300 RankCircuits.Cash.Proof.eps
        have q15 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q8 q9) (Grains.Proof.head _ _ _ _ q10) 4 5 _ 1 q14 q14 q13 rfl
        let q16 : ℝ := Nat.cast P.s.M
        let q17 := RankCircuits.Cash.Proof.pre q16 4 q14
        let q18 := RankCircuits.Cash.Proof.pre q16 5 q14
        have q19 := Grains.Proof.step _ _ _ q8 q9 0 0 _ 64 q17 q18 q15 rfl
        have q20 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2048 q17 q18 q19 rfl
        have q21 := Grains.Proof.step _ _ _ q6 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536 q17 q18 q20 rfl
        have q22 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 65536 q17 q18 q21 rfl
        let q23 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18
        have q24 := Grains.Proof.repay 1000000 65536 13 q17 q18 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q17) q23)
          (Grains.Proof.b_one 1000000 rfl) q22 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
        have q25 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
        have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
          (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q17) rfl
        have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
          (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q18) rfl
        let q28 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17
        let q29 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q18
        have q30 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q26 q27 (@RankCircuits.Cash.Proof.aj ℝ q2 q28 q29)
        have q31 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q24 q25 q30
        have q32 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head q16 q12 1000000 _ (@Grains.Proof.tail _ q16 64 _ q10)) 0 300 _ 300 _ _ (Grains.Proof.nil q12) rfl
        have q33 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q8 q9) (Grains.Proof.head _ _ _ _ q10) 0 5 _ 300000005 RankCircuits.Cash.Proof.eps q14 q32 rfl
        have q34 := Grains.Proof.step _ _ _ q8 q9 0 0 _ 19200000320 RankCircuits.Cash.Proof.eps q18 q33 rfl
        have q35 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 614400010240 RankCircuits.Cash.Proof.eps q18 q34 rfl
        have q36 := Grains.Proof.step _ _ _ q6 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 19660800327680 RankCircuits.Cash.Proof.eps q18 q35 rfl
        have q37 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q5 0 0 _ 19660800327680 RankCircuits.Cash.Proof.eps q18 q36 rfl
        have q38 := Grains.Proof.repay 1000000 19660800327680 13 RankCircuits.Cash.Proof.eps q18 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
          ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q23) (Grains.Proof.b_one 1000000 rfl) q37 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q23)
        have q39 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q29
        have q40 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
        have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
          (⟨0, 1, 0⟩) q40 rfl
        have q42 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q41 q27 q39
        have q43 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q38 q25 q42
        have q44 := @RankCircuits.Cash.Proof.ajs ℝ q2 q28 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
        have q45 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q18 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
          (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
        have q46 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q28) (RankCircuits.Cash.Proof.leaf
          ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q18)
        have q47 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q44 q45 q46
        have q48 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q31 q43 q47
        have q49 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head q16 q12 1000000 _ (@Grains.Proof.tail _ q16 64 _ q10))
        have q50 := Grains.Proof.pre_pos _ 300 _ q49 Grains.Proof.eps_pos
        have q51 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _
          (Grains.Proof.pre_pos _ 5 _ q11 q50) rfl
        have q52 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q48 q51 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ q23 _ (@RankCircuits.Cash.Proof.aLeaf ℝ _ q18 _ _ _ rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ q23))
        let q53 : ℝ := Nat.cast (SlotList.size l)
        let q54 := RankCircuits.Cash.Proof.pre q53 1 RankCircuits.Cash.Proof.eps
        have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q54) rfl
        have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q16 q54 q14 _ 4 (@RankCircuits.Cash.Proof.preR ℝ _ q12 q54 _ q54 300
          (@RankCircuits.Cash.Proof.epsR ℝ q2 q54))) rfl
        let q57 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54
        let q58 := RankCircuits.Cash.Proof.pre q12 300 q54
        let q59 := RankCircuits.Cash.Proof.pre q16 4 q58
        let q60 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q59
        have q61 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q55 q56 (@RankCircuits.Cash.Proof.ajs ℝ q2 q57 q60)
        have q62 := RankCircuits.Cash.Proof.preR q12 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q2 q54)
        have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q16 _ _ _ 5 q62) rfl
        let q64 := RankCircuits.Cash.Proof.pre q16 5 q58
        have q65 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.node q60 q57) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64)
        have q66 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q61 q63 q65
        have q67 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q4 q52 q66
        have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 2 2 q40) rfl
        have q69 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q16 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q16 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q16))
          (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q16 _ _ _ 1 1 q40) rfl)) q68
        have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 4 1 q40) rfl
        have q71 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q69 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q16) q70
        have q72 := RankCircuits.Cash.Proof.preR q16 _ _ _ 5 (@RankCircuits.Cash.Proof.epsR ℝ q2 q54)
        have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
        have q74 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q53) q71 q73
        have q75 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre q16 5 q54) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q76 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 d) (RankCircuits.Cash.Proof.normNeg _ _ _ q74 q75) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
        have q77 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q76 le
        have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q16 _ _ _ 5 q62) rfl
        have q79 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
        have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q12 _ _ _ 300 q79) rfl
        let q81 := RankCircuits.Cash.Proof.pre q12 300 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
        have q82 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q64) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81)
        have q83 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q78 q80 q82
        have q84 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q77 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q50 rfl) q83
        let q85 := q12 ^ 300
        let q86 := RankCircuits.Cash.Proof.pre q85⁻¹ 1 RankCircuits.Cash.Proof.eps
        have q87 := RankCircuits.Cash.Proof.preL q53 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q86)
        have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q87 (@Eq.refl Bool true)
        have q89 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q53) (@RankCircuits.Cash.Proof.normAtom ℝ q2 (q85⁻¹)) q88
        have q90 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 q53 q85) q89
        have q91 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (State.pot x)
        have q92 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Lot.bill l)
        let q93 := RankCircuits.Cash.Proof.pre (State.pot x) 1 RankCircuits.Cash.Proof.eps
        let q94 := RankCircuits.Cash.Proof.pre (Lot.bill l) 1 RankCircuits.Cash.Proof.eps
        have q95 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q93) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q94)
        have q96 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q91 q92 q95
        let q97 := RankCircuits.Cash.Proof.pre q53 1 q86
        have q98 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q93) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q94)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q97)
        have q99 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q96 q90 q98
        have q100 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (State.pot y)
        let q101 := RankCircuits.Cash.Proof.pre (State.pot y) 1 RankCircuits.Cash.Proof.eps
        have q102 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q103 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q99 (RankCircuits.Cash.Proof.normNeg _ _ _ q100 q102) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
          (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
        have q104 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q103 (pot_bill h)
        have q105 := RankCircuits.Cash.Proof.preR q12 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q2 q94)
        have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 rfl
        have q107 := RankCircuits.Cash.Proof.preR q12 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q2 q101)
        have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q107 rfl
        let q109 := RankCircuits.Cash.Proof.pre q12 300 q94
        let q110 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q109
        let q111 := RankCircuits.Cash.Proof.pre q12 300 q101
        let q112 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q111
        have q113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q106 q108 (@RankCircuits.Cash.Proof.aj ℝ q2 q110 q112)
        have q114 := RankCircuits.Cash.Proof.preR q12 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q2 q93)
        have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q114 rfl
        let q116 := RankCircuits.Cash.Proof.pre q12 300 q93
        let q117 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q116
        let q118 := RankCircuits.Cash.Proof.node q110 q112
        have q119 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q115 q113 (@RankCircuits.Cash.Proof.aj ℝ q2 q117 q118)
        have q120 := @RankCircuits.Cash.Proof.preR ℝ _ q12 q97 RankCircuits.Cash.Proof.eps q97 300 (@RankCircuits.Cash.Proof.epsR ℝ q2 q97)
        have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q120 (@Eq.refl Bool true)
        have q122 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node q117 q118) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q12 300 q97))
        have q123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q119 q121 q122
        have q124 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q104 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q50 rfl) q123
        have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 2 2 q40) rfl
        have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 1 1 q40) rfl
        have q127 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q12 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q12)) q126
        have q128 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q127 q125
        have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 4 4 q40) rfl
        have q130 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q128 q129
        have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 8 1 q40) rfl
        have q132 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q130 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q12) q131
        have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 9 9 q40) rfl
        have q134 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q132 q133
        have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 18 18 q40) rfl
        have q136 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q134 q135
        have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 36 1 q40) rfl
        have q138 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q136 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q12) q137
        have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 37 37 q40) rfl
        have q140 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q138 q139
        have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 74 1 q40) rfl
        have q142 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q140 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q12) q141
        have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 75 75 q40) rfl
        have q144 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q142 q143
        have q145 := RankCircuits.Cash.Proof.preB q12 _ _ _ 150 150 q40
        have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q145 rfl
        have q147 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q144 q146
        have q148 := RankCircuits.Cash.Proof.preL q12 _ _ _ 300 (@RankCircuits.Cash.Proof.epsL ℝ q2 q86)
        have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q148 rfl
        have q150 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q12 300 q86)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
        have q151 := Grains.Proof.invert _ _ _ _ _ q147 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (q85⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q50 rfl) q149 q150
        have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q54) rfl
        have q153 := @RankCircuits.Cash.Proof.preR ℝ _ q53 q86 RankCircuits.Cash.Proof.eps q86 1 (@RankCircuits.Cash.Proof.epsR ℝ q2 q86)
        have q154 := @RankCircuits.Cash.Proof.preL ℝ _ q12 q86 q54 q97 300 q153
        have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q154 (@Eq.refl Bool true)
        have q156 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q152 q155 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
        have q157 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q124 (RankCircuits.Cash.Proof.heqMul _ _ _ q151 q156) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
          (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
        have q158 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q159 := RankCircuits.Cash.Proof.preR q16 _ _ _ 4 (@RankCircuits.Cash.Proof.epsR ℝ q2 q54)
        have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q159 rfl
        have q161 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q53) q69 q160
        have q162 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q16 4 q54)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q94)
        have q163 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q161 (RankCircuits.Cash.Proof.normNeg _ _ _ q92 q158) q162
        have q164 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q163 (@Lot.bill_le P l)
        have q165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q105 rfl
        have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q16 _ _ _ 4 q62) rfl
        let q167 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q59
        have q168 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q109) q167
        have q169 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q165 q166 q168
        have q170 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q164 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q50 rfl) q169
        have q171 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q172 := @RankCircuits.Cash.Proof.left0 ℝ _ q110 q112 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q109) RankCircuits.Cash.Proof.z q112 q171 (@RankCircuits.Cash.Proof.azl ℝ q2 q112)
        have q173 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q172 (@RankCircuits.Cash.Proof.aj ℝ q2 q117 q112)
        let q174 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q54
        have q175 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node q117 q112) (RankCircuits.Cash.Proof.node q167 q174)
        have q176 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q173 (@RankCircuits.Cash.Proof.ajs ℝ q2 q174 q167) q175
        have q177 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q157 q170 q176
        have q178 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q179 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q180 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
        have q181 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q178 q179 q180
        have q182 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ d _ _ _ q91 (@RankCircuits.Cash.Proof.normAtom ℝ q2 d) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q181
        have q183 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q101) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q93)
        have q184 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q93) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q101)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
          (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps))
        have q185 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q183 q184
        have q186 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q100 q182 q185
        have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q12 _ _ _ 300 q79) rfl
        have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q114 rfl
        have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q107 rfl
        let q191 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q116
        let q192 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q111
        have q193 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q189 q190 (@RankCircuits.Cash.Proof.aj ℝ q2 q191 q192)
        have q194 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node q191 q192) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q81)
        have q195 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q193 q188 q194
        have q200 := fun (q1 : ¬State.pot y ≤ State.pot x + d) => have q187 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q186 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
          have q196 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q187 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q50 rfl) q195 :); have q197 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q177 q196
          (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q117 q112 q191 q192 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q116 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q111 _ _
          (@Eq.refl Bool true)) q180) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q198 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q84 q197
          (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q81 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
          (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q199 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q67 q198 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
          (@RankCircuits.Cash.Proof.cLeaf ℝ _ q64 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.both ℝ _ q60 q57 q167 q174 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q59 _ _ (@Eq.refl Bool true))
          (@RankCircuits.Cash.Proof.cLeaf ℝ _ q54 _ _ (@Eq.refl Bool true)) q180) q180) :); (RankCircuits.Cash.Proof.hfalse q199 :)
        exact Classical.byContradiction q200)⟩

/-- Nearly minimize potential in a radius-zero ball; robust to further gap-zero transitions. -/
theorem mini (x : State W) :
    ∃ y, x.Below 0 y ∧ ∀ z : State W, y.w.Gap 0 z.w → y.pot ≤ z.pot + 1 := by
  let S : Set ℝ := {r | ∃ y, x.Below 0 y ∧ y.pot = r}
  have ne : S.Nonempty := ⟨_, x, x.below_refl, rfl⟩
  have bd : BddBelow S := ⟨0, by rintro _ ⟨y,-,rfl⟩; exact y.nn⟩

  obtain ⟨_,⟨y,h,rfl⟩,lo⟩ := exists_lt_of_csInf_lt ne
    (show sInf S < sInf S + 1 by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                  have q3 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (sInf {r | ∃ y, Below x 0 y ∧ pot y = r})
                                  have q4 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q3 (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                  have q5 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q6 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                  have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (sInf {r | ∃ y, Below x 0 y ∧ pot y = r}) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q8 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5 q7 q6
                                  have q9 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                  have q10 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ q3 (RankCircuits.Cash.Proof.normNeg _ _ _ q4 q8) (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q7 q9)
                                  have q12 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                  have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q15 := fun (q1 : ¬sInf S < sInf S + 1) => have q11 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q10 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                    have q14 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q11 q12 q13 :); (RankCircuits.Cash.Proof.hfalse q14 :)
                                  exact Classical.byContradiction q15))
  refine ⟨y,h,fun z g => ?_⟩
  by_contra! bad
  have hz : z.pot ∈ S :=
    ⟨z,⟨h.gap.zero_trans g,by (set_option backward.isDefEq.respectTransparency false in
                               let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               let q3 := RankCircuits.Cash.Proof.pre (pot x) 1 RankCircuits.Cash.Proof.eps
                               have q4 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                               have q5 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (pot x)) (@RankCircuits.Cash.Proof.normZero ℝ q2) q4
                               let q6 := RankCircuits.Cash.Proof.pre (pot y) 1 RankCircuits.Cash.Proof.eps
                               have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q8 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (pot y)) q7
                               have q9 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                               have q10 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q5 q8 q9
                               have q11 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q10 (Below.pot h)
                               have q12 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                               have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q14 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (pot z) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                               have q15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (pot z)) (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q13) q14
                               have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (pot z) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q20 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                               have q21 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q18 q19 q20
                               have q22 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (pot z)) (@RankCircuits.Cash.Proof.normOne ℝ _)
                                 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q21
                               let q23 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                               have q24 := @RankCircuits.Cash.Proof.ajs ℝ q2 q23 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                               have q25 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q23) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                 (RankCircuits.Cash.Proof.pre (pot z) 1 RankCircuits.Cash.Proof.eps))
                               have q26 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (pot y)) q22 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q24 q25)
                               have q27 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q26 bad
                               have q28 := @RankCircuits.Cash.Proof.aj ℝ q2 q23 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                               have q29 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ q23 _ q23 (@RankCircuits.Cash.Proof.right0 ℝ _ _ q23 _ _ q23 q18 (@RankCircuits.Cash.Proof.azl ℝ _ q23)) q19
                                 (@RankCircuits.Cash.Proof.azr ℝ _ q23)) q28
                               have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q32 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q31 q13 q20
                               have q34 := fun (q1 : ¬pot z ≤ pot x + 0) => have q16 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q15 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                 have q17 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q12 q16 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                 have q30 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q17 q27 q29 :); have q33 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q11 q30 q32 :);
                                 (RankCircuits.Cash.Proof.hfalse q33 :)
                               exact Classical.byContradiction q34)⟩,rfl⟩
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q3 := sInf {r | ∃ y, Below x 0 y ∧ pot y = r}
   let q4 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q5 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q3) q5
   let q7 := RankCircuits.Cash.Proof.pre (pot z) 1 RankCircuits.Cash.Proof.eps
   have q8 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
   have q9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (pot z)) q6 q8
   have q10 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q9 (csInf_le bd hz)
   have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
   have q14 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q11 q12 q13
   have q15 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (pot z)) (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q14
   have q16 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (pot y) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q17 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
     (pot y) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
   have q18 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (pot y)) q15 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q16 q17)
   have q19 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q18 bad
   have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (pot y) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (pot y)) q20
   have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ q3 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q3) (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q21
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q23 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q22 lo
   have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q25 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4
   have q26 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q24 (@RankCircuits.Cash.Proof.azl ℝ q2 q25)
   have q27 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q26 q20 (@RankCircuits.Cash.Proof.azr ℝ q2 q25)
   have q28 := @RankCircuits.Cash.Proof.aj ℝ q2 q25 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
   have q29 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q19 q23 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q27 q28)
   have q30 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q10 q29 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q25 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q4 _ _ rfl) q12 q13)
   have q31 := fun (q1 : ¬False) => RankCircuits.Cash.Proof.hfalse q30
   exact Classical.byContradiction q31)

end State

end OAI.NumberTheory.EllipticRank.Inv.Palette
