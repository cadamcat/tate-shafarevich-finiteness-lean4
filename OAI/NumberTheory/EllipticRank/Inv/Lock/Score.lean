-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Lock.Ready
public import OAI.NumberTheory.EllipticRank.Inv.Probe
public import OAI.NumberTheory.EllipticRank.Inv.Price.Marginal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

namespace State

set_option maxHeartbeats 4000000 in
/-- A cheap step cannot much decrease a bounded score, after
possibly moving a little.
Otherwise could decrease F² times and stay within radius d. -/
theorem settle (x : State W) {d : ℝ} (hd : 0 ≤ d) (f : State W → ℝ)
    (bd : ∀ y, x.Below d y → |f y| ≤ (P.s.T : ℝ)^20) :
    ∃ y, x.Below (d/4) y ∧ ∀ z, y.Below (d / (P.s.F : ℝ)^3) z →
      f y ≤ f z + (P.s.F : ℝ)⁻¹ := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q3 := Nat.cast (R := ℝ) (Scale.F P.s)
   let q4 := q3 ^ 3
   let q5 := d / q4
   let q6 := q3⁻¹
   let q8 := Scale.F P.s ^ 2
   let q10 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q11 := @RankCircuits.Cash.Rules.div_rule ℝ q10 (Nat.cast (R := ℝ) 0 * d) q4
   have q12 := Eq.trans q11 (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normMul ℝ _ _ d _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ d)
     (@RankCircuits.Cash.Proof.mzl ℝ _ _)) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.mzl ℝ _ _))
   have q13 := @RankCircuits.Cash.Proof.azl ℝ q10 RankCircuits.Cash.Proof.z
   have q14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q10) (RankCircuits.Cash.Proof.normNeg _ _ _ q12 q13) q13
   have q16 := fun (q9 : ¬0 ≤ Nat.cast (R := ℝ) 0 * d / q4) => have q15 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q14 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q9) :); (RankCircuits.Cash.Proof.hfalse q15 :)
   have q17 := Below.mono (@below_refl P E W x) (Classical.byContradiction q16)
   have q19 := RankCircuits.Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q3) (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ _)
     (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.mzl ℝ _ _))) q13
   let q20 := RankCircuits.Cash.Proof.pre (f x) 1 RankCircuits.Cash.Proof.eps
   have q21 := @RankCircuits.Cash.Proof.azr ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20)
   have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (f x)) q19 q21
   have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (f x)) (RankCircuits.Cash.Proof.normNeg _ _ _ q22 q23) q23
   have q26 := fun (q18 : ¬f x ≤ f x - Nat.cast (R := ℝ) 0 / q3) => have q25 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q24 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q18) :);
     (RankCircuits.Cash.Proof.hfalse q25 :)
   have q27 := @Exists.intro (State W) (fun y => Below x (Nat.cast (R := ℝ) 0 * d / q4) y ∧ f y ≤ f x - Nat.cast (R := ℝ) 0 / q3) x (And.intro q17 (Classical.byContradiction q26))
   have q39 := @Mathlib.Tactic.Push.not_exists (State W) (fun y => Below x (d / 4) y ∧ ∀ (z : State W), Below y q5 z → f y ≤ f z + q6)
   have q49 := fun (q40 : State W) => have q45 := (fun (q41 : State W) => have q42 := (@Classical.not_imp (Below q40 q5 q41) (f q40 ≤ f q41 + q6) :); have q43 := (propext (@not_le ℝ Real.linearOrder (f q40) (f q41 + q6)) :);
     have q44 := (@congrArg _ Prop _ _ (And (Below q40 q5 q41)) q43 :); (Eq.trans (propext q42) q44 :) :); have q46 := (Eq.trans (@Mathlib.Tactic.Push.not_forall_eq _ _) (@congrArg _ Prop _ _ Exists (funext q45)) :);
     have q47 := (implies_congr (@Eq.refl Prop (Below x (d / 4) q40)) q46 :); (Eq.trans (@Mathlib.Tactic.Push.not_and_eq _ _) q47 :)
   have q52 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q10) q13
   have q57 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q10) q13
   let q58 := RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps
   let q59 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q58
   have q60 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 d) q57 (@RankCircuits.Cash.Proof.azr ℝ q10 q59)
   have q61 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q60 hd
   have q65 := @RankCircuits.Cash.Rules.castNatPow ℝ q10 (Scale.F P.s) 2
   have q66 := @RankCircuits.Cash.Proof.epsL ℝ q10 RankCircuits.Cash.Proof.eps
   have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q66) rfl
   have q68 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q67
   have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q58) rfl
   have q76 := RankCircuits.Cash.Proof.preR q3 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q10 q58)
   have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
   let q78 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q58
   let q79 := RankCircuits.Cash.Proof.pre q3 2 q58
   let q80 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q79
   have q81 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q75 q77 (@RankCircuits.Cash.Proof.ajs ℝ q10 q78 q80)
   have q87 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q88 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q87
   have q89 := Grains.Proof.lower _ _ _ q88 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q90 := Grains.Proof.lower _ _ _ q89 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q91 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q92 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q93 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q90 q91) (Grains.Proof.head _ _ _ _ q92)
   have q94 := Grains.Proof.lower _ _ _ q93 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q92))
   have q95 := Grains.Proof.step _ _ _ q94 (@Grains.Proof.head _ q3 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q92))) 2 3 _ 1 _ _ (Grains.Proof.nil q3) rfl
   let q96 := RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps
   let q97 := RankCircuits.Cash.Proof.pre q3 3 RankCircuits.Cash.Proof.eps
   have q98 := Grains.Proof.step _ _ _ q93 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q92)) 0 0 _ 1000000 q96 q97 q95 rfl
   have q99 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q90 q91) (Grains.Proof.head _ _ _ _ q92) 0 0 _ 1000000000000 q96 q97 q98 rfl
   have q100 := Grains.Proof.step _ _ _ q90 q91 0 0 _ 64000000000000 q96 q97 q99 rfl
   have q101 := Grains.Proof.step _ _ _ q89 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2048000000000000 q96 q97 q100 rfl
   have q102 := Grains.Proof.step _ _ _ q88 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536000000000000 q96 q97 q101 rfl
   have q103 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 65536000000000000 q96 q97 q102 rfl
   have q104 := Grains.Proof.repay 1000000 65536000000000000 13 q96 q97 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q96)
     (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q97)) (Grains.Proof.b_one 1000000 rfl) q103 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q105 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q96) rfl
   have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q97) rfl
   let q108 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q96
   have q109 := @RankCircuits.Cash.Proof.aj ℝ q10 q108 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q97)
   have q110 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q106 q107 q109
   have q111 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q104 q105 q110
   have q112 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q113 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q111 q112 (@RankCircuits.Cash.Proof.left0 ℝ _ q108 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q108 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q114 := Grains.Proof.lower _ _ _ q94 (@Grains.Proof.head _ q3 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q92)))
   have q115 := Grains.Proof.pre_pos _ 3 _ q114 Grains.Proof.eps_pos
   have q116 := Grains.Proof.pos (⟨249999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q115 rfl
   have q117 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q97 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨249999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 3⟩) rfl
   have q118 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q108) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q97)
   have q119 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q117 q118
   have q120 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q113 q116 q119
   have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q79) (@Eq.refl Bool true)
   have q122 := RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 (@RankCircuits.Cash.Proof.epsR ℝ q10 q58)
   have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q122 rfl
   let q124 := RankCircuits.Cash.Proof.pre q3 4 q58
   let q125 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q124
   have q126 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q121 q123 (@RankCircuits.Cash.Proof.aj ℝ q10 q80 q125)
   have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q58) rfl
   have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q76 rfl
   have q129 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q108 q78 q78 q80 (RankCircuits.Cash.Proof.node q80 q78) q127 q128 (@RankCircuits.Cash.Proof.ajs ℝ q10 q78 q80)
   have q130 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q79 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q131 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q79
   let q132 := RankCircuits.Cash.Proof.node q78 q125
   have q133 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q130 (@RankCircuits.Cash.Proof.ajs ℝ q10 q125 q78) (@RankCircuits.Cash.Proof.aj ℝ q10 q131 q132)
   have q134 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q126 q129 q133
   have q135 := RankCircuits.Cash.Proof.preB q3 _ _ _ 2 3 (@RankCircuits.Cash.Proof.epsR ℝ q10 q58)
   have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) q135 rfl
   have q137 := RankCircuits.Cash.Proof.preR q3 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ q10 q58)
   have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) q137 rfl
   let q139 := RankCircuits.Cash.Proof.pre q3 5 q58
   let q140 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q139
   let q141 := RankCircuits.Cash.Proof.pre q3 3 q58
   let q142 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ q141
   have q143 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q136 q138 (@RankCircuits.Cash.Proof.aj ℝ q10 q140 q142)
   have q144 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q131 q132) (RankCircuits.Cash.Proof.node q140 q142)
   have q145 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q134 q143 q144
   let q148 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) q66 rfl
   have q153 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q10 4) q152
   have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q58) rfl
   have q155 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 d) q153 q154
   have q156 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q10 d 4) q155
   have q157 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q58 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
   have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) q137 rfl
   have q167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q66) rfl
   have q168 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q68 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q3) q167
   have q169 := RankCircuits.Cash.Proof.preL q3 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ q10 q148)
   have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q169 rfl
   have q171 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 3 q148)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q172 := Grains.Proof.invert _ _ _ _ _ q168 (@RankCircuits.Cash.Proof.normAtom ℝ q10 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q115 rfl) q170 q171
   have q181 := Grains.Proof.step _ _ _ q94 (@Grains.Proof.head _ q3 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q92))) 0 2 _ 2 _ _ (Grains.Proof.nil q3) rfl
   have q182 := Grains.Proof.step _ _ _ q93 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q92)) 0 0 _ 2000000 RankCircuits.Cash.Proof.eps q96 q181 rfl
   have q183 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q90 q91) (Grains.Proof.head _ _ _ _ q92) 0 0 _ 2000000000000 RankCircuits.Cash.Proof.eps q96 q182 rfl
   have q184 := Grains.Proof.step _ _ _ q90 q91 0 0 _ 128000000000000 RankCircuits.Cash.Proof.eps q96 q183 rfl
   have q185 := Grains.Proof.step _ _ _ q89 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 4096000000000000 RankCircuits.Cash.Proof.eps q96 q184 rfl
   have q186 := Grains.Proof.step _ _ _ q88 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 131072000000000000 RankCircuits.Cash.Proof.eps q96 q185 rfl
   have q187 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q87 0 0 _ 131072000000000000 RankCircuits.Cash.Proof.eps q96 q186 rfl
   let q188 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q96
   have q189 := Grains.Proof.repay 1000000 131072000000000000 13 RankCircuits.Cash.Proof.eps q96 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q188) (Grains.Proof.b_one 1000000 rfl) q187 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) q66 rfl
   have q191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q96) rfl
   have q192 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q96)
   have q193 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q190 q191 q192
   have q194 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q189 q105 q193
   have q195 := Grains.Proof.pre_pos _ 2 _ q114 Grains.Proof.eps_pos
   have q196 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q195 rfl
   have q197 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q188
   have q198 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q96 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q199 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q198 q197
   have q200 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q194 q196 q199
   have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q79) rfl
   have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q122 rfl
   let q203 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q79
   let q204 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q124
   have q205 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q201 q202 (@RankCircuits.Cash.Proof.aj ℝ q10 q203 q204)
   have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q58) rfl
   have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q76 rfl
   have q208 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q188 q78 q59 q203 (RankCircuits.Cash.Proof.node q203 q59) q206 q207 (@RankCircuits.Cash.Proof.ajs ℝ q10 q59 q203)
   have q209 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q79 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q210 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q79
   let q211 := RankCircuits.Cash.Proof.node q59 q204
   have q212 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q209 (@RankCircuits.Cash.Proof.ajs ℝ q10 q204 q59) (@RankCircuits.Cash.Proof.aj ℝ q10 q210 q211)
   have q213 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q205 q208 q212
   have q214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q141) (@Eq.refl Bool true)
   have q215 := RankCircuits.Cash.Proof.preB q3 _ _ _ 3 2 (@RankCircuits.Cash.Proof.epsR ℝ q10 q58)
   have q216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) q215 rfl
   let q217 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q141
   let q218 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ q139
   have q219 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q214 q216 (@RankCircuits.Cash.Proof.ajs ℝ q10 q217 q218)
   have q220 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q210 q211) (RankCircuits.Cash.Proof.node q218 q217)
   have q221 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q213 q219 q220
   have q223 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q79 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q224 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q225 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q124 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q226 := @RankCircuits.Cash.Proof.both ℝ _ q78 q125 q59 q204 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q224 q225 q13
   have q227 := @RankCircuits.Cash.Proof.both ℝ _ q131 q132 q210 q211 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q223 q226 q13
   have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q139 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
   have q229 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q141 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
   have q230 := @RankCircuits.Cash.Proof.both ℝ _ q140 q142 q218 q217 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q228 q229 q13
   have q231 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q131 q132) (RankCircuits.Cash.Proof.node q140 q142) (RankCircuits.Cash.Proof.node q210 q211)
     (RankCircuits.Cash.Proof.node q218 q217) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q227 q230 q13
   have q245 := RankCircuits.Cash.Proof.preL d _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q148)
   have q249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q245 rfl
   have q250 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 d) (@RankCircuits.Cash.Proof.normAtom ℝ q10 (q4⁻¹)) q249
   have q251 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q10 d q4) q250
   let q252 := RankCircuits.Cash.Proof.pre d 1 q148
   have q257 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q58) rfl
   have q261 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q252 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q271 := RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q272 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q271 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q277 := Grains.Proof.pre_pos _ 1 _ q114 Grains.Proof.eps_pos
   have q280 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q271)
   have q281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q280 rfl
   let q284 := RankCircuits.Cash.Proof.pre q3 1 q271
   let q285 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q284
   have q294 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q271)
   have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q294 rfl
   let q296 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q284
   have q297 := @RankCircuits.Cash.Proof.ajs ℝ q10 q296 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q298 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q10 (q3⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q277 rfl) q295 q297
   have q299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q66 rfl
   have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q284) (@Eq.refl Bool true)
   have q301 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q296
   have q302 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q296 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q296 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q296) q299 q300 q301
   have q317 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q20)
   have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q317 rfl
   let q319 := RankCircuits.Cash.Proof.pre q3 1 q20
   let q320 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q319
   have q344 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q271) rfl
   have q351 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q271 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q352 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q23 q351 q13
   have q356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q317 rfl
   have q357 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q280 rfl
   let q358 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q319
   have q359 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q356 q357 (@RankCircuits.Cash.Proof.ajs ℝ q10 q358 q296)
   have q367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q66 rfl
   have q372 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q284) rfl
   have q383 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q284 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q402 := fun (q401 : 0 ≤ q8) => q27
   have q403 := @le_rfl ℕ Nat.instPreorder q8
   let q407 := Nat.cast (R := ℝ) q8
   let q408 := q407 * d / q4
   let q409 := f x - q407 / q3
   have q422 := RankCircuits.Cash.Proof.preL q3 _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ q10 q271)
   have q423 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q422 rfl
   have q424 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q65 q68) (@RankCircuits.Cash.Proof.normAtom ℝ q10 (q3⁻¹)) q423
   have q425 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q10 q407 q3) q424
   have q426 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre q3 2 q271) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q427 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (f x)) (RankCircuits.Cash.Proof.normNeg _ _ _ q425 q426) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q430 := RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q271)
   have q431 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q430 rfl
   let q434 := RankCircuits.Cash.Proof.pre q3 3 q271
   have q440 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q96) rfl
   have q441 := RankCircuits.Cash.Proof.preB q3 _ _ _ 1 2 (@RankCircuits.Cash.Proof.epsR ℝ q10 q271)
   have q442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q441 rfl
   have q443 := @RankCircuits.Cash.Proof.aj ℝ q10 q108 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q434)
   have q444 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q440 q442 q443
   have q446 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q66) rfl
   have q447 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q20)
   have q448 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q447 rfl
   let q449 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   let q450 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q449
   have q451 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q449) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20) q450 q108 q320 (RankCircuits.Cash.Proof.node q320 q108) q446 q448
     (@RankCircuits.Cash.Proof.ajs ℝ q10 q108 q320)
   let q458 := Nat.cast (R := ℝ) (Scale.T P.s)
   have q459 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q458 _ _ _ 2 2 q66) rfl
   have q460 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q458 _ _ _ 1 1 q66) rfl
   have q461 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q458 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q458)) q460
   have q462 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q461 q459
   have q463 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q458 _ _ _ 4 1 q66) rfl
   have q464 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q462 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q458) q463
   have q465 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q458 _ _ _ 5 5 q66) rfl
   have q466 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q464 q465
   have q467 := RankCircuits.Cash.Proof.preB q458 _ _ _ 10 10 q66
   have q468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q467 rfl
   have q469 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q466 q468
   have q473 := Grains.Proof.step _ _ _ q94 (@Grains.Proof.head q458 q3 1000000 _ (@Grains.Proof.tail _ q458 1000000 _ (@Grains.Proof.tail _ _ 64 _ q92))) 0 1 _ 1 _ _ (Grains.Proof.nil q3) rfl
   have q474 := Grains.Proof.step _ _ _ q93 (@Grains.Proof.head _ q458 1000000 _ (@Grains.Proof.tail _ _ 64 _ q92)) 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q449 q473 rfl
   have q475 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q90 q91) (Grains.Proof.head _ _ _ _ q92) 0 0 _ 1000000000000 RankCircuits.Cash.Proof.eps q449 q474 rfl
   have q476 := Grains.Proof.step _ _ _ q90 q91 0 0 _ 64000000000000 RankCircuits.Cash.Proof.eps q449 q475 rfl
   have q477 := Grains.Proof.step _ _ _ q89 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2048000000000000 RankCircuits.Cash.Proof.eps q449 q476 rfl
   have q478 := Grains.Proof.step _ _ _ q88 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536000000000000 RankCircuits.Cash.Proof.eps q449 q477 rfl
   have q479 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q87 0 0 _ 65536000000000000 RankCircuits.Cash.Proof.eps q449 q478 rfl
   have q480 := Grains.Proof.repay 1000000 65536000000000000 13 RankCircuits.Cash.Proof.eps q449 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q450) (Grains.Proof.b_one 1000000 rfl) q479 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q450)
   have q481 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q449) rfl
   have q482 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q449)
   have q483 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q190 q481 q482
   have q484 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q480 q105 q483
   have q485 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q277 rfl
   have q486 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q450
   have q487 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q449 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q488 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q487 q486
   have q489 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q484 q485 q488
   have q490 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q58)
   have q491 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q490 rfl
   have q492 := @RankCircuits.Cash.Proof.aj ℝ q10 q78 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 q58))
   have q493 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q75 q491 q492
   have q494 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q61 q489 q493
   have q495 := RankCircuits.Cash.Proof.preL q3 _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ q10 q58)
   have q496 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q495 rfl
   have q497 := @RankCircuits.Cash.Proof.normMul ℝ _ q407 d q188 q59 q80 (Eq.trans q65 q68) (@RankCircuits.Cash.Proof.normAtom ℝ q10 d) q496
   have q498 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 2 q245) rfl
   have q499 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q497 (@RankCircuits.Cash.Proof.normAtom ℝ q10 (q4⁻¹)) q498
   have q500 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q4) q499
   have q501 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q502 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 d) q501
   have q503 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q500 q502 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q78)
   have q505 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q137 rfl
   have q506 := @RankCircuits.Cash.Proof.preB ℝ _ q3 q252 RankCircuits.Cash.Proof.eps q252 2 3 (@RankCircuits.Cash.Proof.epsR ℝ q10 q252)
   have q507 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q506 (@Eq.refl Bool true)
   let q508 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q141
   let q509 := RankCircuits.Cash.Proof.pre q3 5 q252
   have q510 := @RankCircuits.Cash.Proof.ajs ℝ q10 q508 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q509)
   have q511 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q505 q507 q510
   have q513 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q79) (@Eq.refl Bool true)
   have q514 := RankCircuits.Cash.Proof.preR d _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q148)
   have q515 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 2 q514) rfl
   have q516 := @RankCircuits.Cash.Proof.aj ℝ q10 q80 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q509)
   have q517 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q513 q515 q516
   have q519 := RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q58)
   have q520 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q519 rfl
   have q521 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q496 q520 (@RankCircuits.Cash.Proof.aj ℝ q10 q80 q508)
   have q524 := fun (q472 : ¬q408 ≤ d) => have q504 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q503 (RankCircuits.Cash.Proof.negLE _ _ _ q472) :); have q512 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q504
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q115 rfl) q511 :); have q518 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q512 (RankCircuits.Cash.Proof.heqMul _ _ _ q172 q517)
     (@RankCircuits.Cash.Proof.left0 ℝ _ _ q508 _ q80 _ (@RankCircuits.Cash.Proof.right1 ℝ _ q80 _ _ _ q80 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q509 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q80))
     (@RankCircuits.Cash.Proof.aj ℝ _ q80 q508)) :); have q522 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q195 rfl) q518 q521 :);
     have q523 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q494 q522 (@RankCircuits.Cash.Proof.both ℝ _ q78 _ q59 _ _ _ _ q224 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q13) :);
     (RankCircuits.Cash.Proof.hfalse q523 :)
   have q528 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q10 (f x))
   have q529 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normAtom ℝ q10 (f x)) q23) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (And.left q528)
   have q531 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre |f x| 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q532 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (|f x|)) q531
   have q533 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q469 q532 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q534 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q533 (bd _ (Below.mono (@below_refl P E W x) hd))
   let q535 := RankCircuits.Cash.Proof.pre q458 20 RankCircuits.Cash.Proof.eps
   have q536 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q535 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q537 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q536 q531 (@RankCircuits.Cash.Proof.azr ℝ _ _)
   have q538 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q535) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q449)
   have q539 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q537 q538
   have q541 := Grains.Proof.step _ _ _ q93 (@Grains.Proof.head _ q458 1000000 _ (@Grains.Proof.tail _ _ 64 _ q92)) 20 0 _ 999980 RankCircuits.Cash.Proof.eps q449 q473 rfl
   have q542 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q90 q91) (Grains.Proof.head _ _ _ _ q92) 0 0 _ 999980000000 q535 q449 q541 rfl
   have q543 := Grains.Proof.step _ _ _ q90 q91 0 0 _ 63998720000000 q535 q449 q542 rfl
   have q544 := Grains.Proof.step _ _ _ q89 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047959040000000 q535 q449 q543 rfl
   have q545 := Grains.Proof.step _ _ _ q88 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65534689280000000 q535 q449 q544 rfl
   have q546 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q87 0 0 _ 65534689280000000 q535 q449 q545 rfl
   have q547 := Grains.Proof.repay 1000000 65534689280000000 13 q535 q449 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q535) q450)
     (Grains.Proof.b_one 1000000 rfl) q546 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q450)
   have q548 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q549 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q535) rfl
   have q550 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q449) rfl
   let q551 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q535
   have q552 := @RankCircuits.Cash.Proof.aj ℝ q10 q551 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q449)
   have q553 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q549 q550 q552
   have q554 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q547 q548 q553
   have q555 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q277 rfl
   have q556 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q449 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q557 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q556 (@RankCircuits.Cash.Proof.aj ℝ q10 q551 q450)
   have q558 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q554 q555 q557
   have q562 : (∀ (q405 : State W), Below x q408 q405 ∧ f q405 ≤ q409 → False) := fun (q405 : State W) (q406 : Below x q408 q405 ∧ f q405 ≤ q409) => have q413 := (@RankCircuits.Cash.Proof.normAtom ℝ q10 (|f q405|) :);
     let q414 := (RankCircuits.Cash.Proof.pre (f q405) 1 RankCircuits.Cash.Proof.eps :); have q415 := (@RankCircuits.Cash.Proof.cLeaf ℝ q10 q414 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q416 := (RankCircuits.Cash.Proof.normNeg _ _ _
     (@RankCircuits.Cash.Proof.normAtom ℝ q10 (f q405)) q415 :); have q417 := (@RankCircuits.Cash.Proof.cLeaf ℝ q10 q414 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have q418 := (@RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre |f q405| 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q414) :); have q419 := (RankCircuits.Cash.Proof.normSub _ _ _ _ _ q413
     (RankCircuits.Cash.Proof.normNeg _ _ _ q416 q417) q418 :); have q420 := (And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q10 (f q405)) :); have q421 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q419
     (And.left (And.right q420)) :); have q428 := (RankCircuits.Cash.Proof.normSub _ _ _ _ _ q427 q416 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q432 := (RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q414) :); have q433 := (RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q432 rfl :);
     let q435 := (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 q414) :); have q436 := (@RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q434) q435 :);
     have q437 := (RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q431 q433 q436 :); have q438 := (RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q437 q318 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q320) :);
     have q452 := (RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q414) :); have q453 := (RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q452 rfl :);
     have q454 := (@RankCircuits.Cash.Proof.ajs ℝ q10 q435 (RankCircuits.Cash.Proof.node q320 q108) :); have q455 := (RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q453 q451 q454 :); have q470 := (@RankCircuits.Cash.Proof.cLeaf ℝ q10
     (RankCircuits.Cash.Proof.pre |f q405| 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q471 := (RankCircuits.Cash.Proof.normSub _ _ _ _ _ q469 (RankCircuits.Cash.Proof.normNeg _ _ _ q413 q470)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) :); have q561 := (fun (q410 : Below x q408 q405) (q411 : f q405 ≤ q409) => have q429 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q428 q411 :);
     have q439 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q429 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q277 rfl) q438 :); have q445 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q439
     (RankCircuits.Cash.Proof.heqMul _ _ _ q298 q444) (@RankCircuits.Cash.Proof.both ℝ _ q320 _ q108 _ _ q435 _ (@RankCircuits.Cash.Proof.aj ℝ _ q320 q108) (@RankCircuits.Cash.Proof.left1 ℝ _ q435 _ _ _ q435
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q434 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q435)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q435)) :); have q456 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q277 rfl) q445 q455 :); have q457 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q421 q456 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q415 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q525 := (bd _ (Below.mono q410 (Classical.byContradiction q524)) :); have q526 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q471 q525 :);
     have q527 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q457 q526 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q470 (@RankCircuits.Cash.Proof.azl ℝ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q530 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q527 q529 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q23 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q540 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q530 q534 q539 :);
     have q559 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q540 q558 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q551 q450 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q535 _ _
     (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q449 _ _ (@Eq.refl Bool true)) q13) :); have q560 := (fun (q412 : ¬False) => RankCircuits.Cash.Proof.hfalse q559 :); (Classical.byContradiction q560 :) :);
     (@And.casesOn _ _ (fun x => False) q406 q561 :)
   have q563 := fun (q1 : ¬∃ y, Below x (d / 4) y ∧ ∀ (z : State W), Below y q5 z → f y ≤ f z + q6) => have q400 := (fun (q28 : ℕ) => let q30 := (Nat.cast (R := ℝ) q28 * d / q4 :); let q31 := (f x - Nat.cast (R := ℝ) q28 / q3 :); fun
     (q29 : q28 ≤ q8 → ∃ y, Below x q30 y ∧ f y ≤ q31) (q32 : q28 + 1 ≤ q8) => have q34 := (Decidable.byContradiction (fun (q33 : ¬q28 ≤ q8) => (by omega : False)) :); have q51 := (@RankCircuits.Cash.Proof.normAtom ℝ q10 (Nat.cast
     (R := ℝ) q28) :); let q53 := (RankCircuits.Cash.Proof.pre (Nat.cast (R := ℝ) q28) 1 RankCircuits.Cash.Proof.eps :); have q54 := (@RankCircuits.Cash.Proof.azr ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53) :);
     have q55 := (RankCircuits.Cash.Proof.normSub _ _ _ _ _ q51 q52 q54 :); have q56 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q55 (@RankCircuits.Cash.Rules.natNonneg ℝ q10 q28) :);
     have q62 := (RankCircuits.Cash.Proof.preR d _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q53) :); have q63 := (RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl :);
     have q64 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q56 q61 q63 :); have q70 := (@RankCircuits.Cash.Proof.cLeaf ℝ q10 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q71 := (RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q69 q70 q13 :);
     have q72 := (RankCircuits.Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castNatAdd ℝ _ q28 _) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ q51 (@RankCircuits.Cash.Proof.normNat ℝ _ 1)
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))) q71 :); have q73 := (RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q65 q68) q72 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q74 := (@RankCircuits.Cash.Proof.sendCmp ℝ q10 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (q28 + 1) q8 q32 :);
     have q82 := (RankCircuits.Cash.Proof.preL d _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q53) :); have q83 := (RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q82 rfl :);
     have q84 := (RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q81 q83 (@RankCircuits.Cash.Proof.aj ℝ _ _ _) :); have q85 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q61 (RankCircuits.Cash.Proof.certify _ _ _ _ q73 q74) q84 :);
     have q86 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q64 q85 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q146 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q86 q120 q145 :); have q147 := (@RankCircuits.Cash.Rules.div_rule ℝ q10
     (Nat.cast (R := ℝ) q28 * d) q4 :); have q149 := (RankCircuits.Cash.Proof.preL (Nat.cast (R := ℝ) q28) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q148) :); have q150 := (RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL d _ _ _ 1 q149) (@Eq.refl Bool true) :); have q151 := (RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normMul ℝ _ _ d _ q59 _ q51
     (@RankCircuits.Cash.Proof.normAtom ℝ q10 d) q63) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q150 :); have q158 := (RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q147 q151) (RankCircuits.Cash.Proof.normNeg _ _ _ q156 q157)
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) :); let q161 := (RankCircuits.Cash.Proof.pre d 1 (RankCircuits.Cash.Proof.pre (Nat.cast (R := ℝ) q28) 1 q148) :); have q162 := (RankCircuits.Cash.Proof.preR q3 _ _ _ 3
     (@RankCircuits.Cash.Proof.epsR ℝ q10 q161) :); have q163 := (RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q162 (@Eq.refl Bool true) :); have q164 := (@RankCircuits.Cash.Proof.ajs ℝ q10 q142
     (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 3 q161)) :); have q165 := (RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q160 q163 q164 :); have q173 := (@RankCircuits.Cash.Proof.epsL ℝ q10
     (RankCircuits.Cash.Proof.pre d 1 q53) :); have q174 := (RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q173 rfl :); have q175 := (@RankCircuits.Cash.Proof.preR ℝ _ (Nat.cast
     (R := ℝ) q28) q148 RankCircuits.Cash.Proof.eps q148 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q148) :); have q176 := (@RankCircuits.Cash.Proof.preR ℝ _ d q148 q53 (RankCircuits.Cash.Proof.pre (Nat.cast (R := ℝ) q28) 1 q148) 1 q175 :);
     have q177 := (RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 3 q176) rfl :); have q178 := (RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q174 q177
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) :); have q233 := (fun (q50 : ¬q30 ≤ d / 4) => have q159 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q158 (RankCircuits.Cash.Proof.negLE _ _ _ q50) :);
     have q166 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q159 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q115 rfl) q165 :); have q179 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q166
     (RankCircuits.Cash.Proof.heqMul _ _ _ q172 q178) (@RankCircuits.Cash.Proof.both ℝ _ _ q142 _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.ajs ℝ _ q142 _)
     (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q180 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q179 q85 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ q142 _
     (@RankCircuits.Cash.Proof.left0 ℝ _ _ q142 _ _ q142 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q142)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q142)) :);
     have q222 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q180 q200 q221 :);
     have q232 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q146 q222 q231 :); (RankCircuits.Cash.Proof.hfalse q232 :) :); let q240 := (Nat.cast (R := ℝ) (q28 + 1) :);
     have q241 := (@RankCircuits.Cash.Proof.normAtom ℝ q10 (Nat.cast (R := ℝ) q28) :); have q242 := (RankCircuits.Cash.Proof.preL (Nat.cast (R := ℝ) q28) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q58) :);
     have q243 := (RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q242 rfl :); have q244 := (RankCircuits.Cash.Proof.normMul _ _ _ _ _ q241 (@RankCircuits.Cash.Proof.normAtom ℝ q10 d) q243 :);
     have q246 := (RankCircuits.Cash.Proof.preL (Nat.cast (R := ℝ) q28) _ _ _ 1 q245 :); have q247 := (RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q246 (@Eq.refl Bool true) :);
     have q248 := (RankCircuits.Cash.Proof.normMul _ _ _ _ _ q244 (@RankCircuits.Cash.Proof.normAtom ℝ q10 (q4⁻¹)) q247 :); have q253 := (@RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
     (Nat.cast (R := ℝ) q28) 1 q252)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q252) :); have q254 := (RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (Eq.trans q147 q248) q251 q253 :); have q255 := (@RankCircuits.Cash.Rules.div_rule ℝ q10
     (q240 * d) q4 :); have q256 := (Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q10 q28 1) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ q241 (@RankCircuits.Cash.Proof.normNat ℝ _ 1) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) :);
     have q258 := (RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q257 q243 (@RankCircuits.Cash.Proof.aj ℝ _ q59 _) :); have q259 := (RankCircuits.Cash.Proof.normMul _ _ _ _ _ q256 (@RankCircuits.Cash.Proof.normAtom ℝ q10 d) q258 :);
     have q260 := (RankCircuits.Cash.Proof.normMul _ _ _ _ _ q259 (@RankCircuits.Cash.Proof.normAtom ℝ q10 (q4⁻¹)) (@RankCircuits.Cash.Proof.mulL ℝ _ q59 _ _ _ _ _ q249 q247 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) :);
     have q262 := (@RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (Nat.cast (R := ℝ) q28) 1 q252) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q263 := (RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q262 q261 q13 :);
     have q264 := (RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q255 q260) q263 :); have q265 := (RankCircuits.Cash.Proof.normSub _ _ _ _ _ q254 q264 q263 :); have q267 := (fun (q239 : ¬q30 + q5 ≤ q240 * d / q4) =>
     have q266 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q265 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q239) :); (RankCircuits.Cash.Proof.hfalse q266 :) :);
     have q304 := (@RankCircuits.Cash.Rules.div_rule ℝ q10 (Nat.cast (R := ℝ) q28) q3 :); have q305 := (RankCircuits.Cash.Proof.preL (Nat.cast (R := ℝ) q28) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q271) :);
     have q306 := (RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q305 rfl :); have q307 := (RankCircuits.Cash.Proof.normMul _ _ _ _ _ q241 (@RankCircuits.Cash.Proof.normAtom ℝ q10 (q3⁻¹)) q306 :);
     let q308 := (RankCircuits.Cash.Proof.pre (Nat.cast (R := ℝ) q28) 1 q271 :); have q309 := (@RankCircuits.Cash.Proof.cLeaf ℝ q10 q308 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q310 := (RankCircuits.Cash.Proof.normNeg _ _ _
     (Eq.trans q304 q307) q309 :); have q311 := (RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (f x)) q310 (@RankCircuits.Cash.Proof.aj ℝ _ _ _) :);
     have q323 := (@RankCircuits.Cash.Proof.preR ℝ _ q3 q308 RankCircuits.Cash.Proof.eps q308 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q308) :); have q324 := (RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q323
     (@Eq.refl Bool true) :); let q325 := (RankCircuits.Cash.Proof.pre q3 1 q308 :); let q326 := (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q325 :); have q330 := (@RankCircuits.Cash.Proof.epsL ℝ q10 (RankCircuits.Cash.Proof.pre (Nat.cast
     (R := ℝ) q28) 1 RankCircuits.Cash.Proof.eps) :); have q331 := (RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q330 rfl :); have q332 := (RankCircuits.Cash.Proof.preR (Nat.cast (R := ℝ) q28) _ _ _ 1
     (@RankCircuits.Cash.Proof.epsR ℝ q10 q271) :); have q333 := (RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 1 q332) (@Eq.refl Bool true) :);
     let q334 := (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (R := ℝ) q28) 1 RankCircuits.Cash.Proof.eps) :); let q335 := (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q325 :);
     have q336 := (RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q331 q333 (@RankCircuits.Cash.Proof.ajs ℝ q10 q334 q335) :); have q345 := (RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q344 q306 (@RankCircuits.Cash.Proof.aj ℝ _ _ _) :);
     have q346 := (RankCircuits.Cash.Proof.normMul _ _ _ _ _ q256 (@RankCircuits.Cash.Proof.normAtom ℝ q10 (q3⁻¹)) q345 :); have q347 := (Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q10 q240 q3) q346 :);
     have q348 := (RankCircuits.Cash.Proof.normNeg _ _ _ q347 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q272 q309 q13) :); have q349 := (RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (f x)) q348
     (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q350 := (@RankCircuits.Cash.Proof.cLeaf ℝ q10 q308 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :);
     have q353 := (RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q352 q350 q13 :); have q361 := (RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q323 rfl :); have q368 := (RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩)
     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q330 rfl :); let q369 := (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (R := ℝ) q28) 1 RankCircuits.Cash.Proof.eps) :); have q370 := (@RankCircuits.Cash.Proof.aj ℝ q10
     (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q369 :); have q371 := (RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q367 q368 q370 :); have q373 := (RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩)
     (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 1 q332) rfl :); have q374 := (@RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q334 q296 q285 q326
     (RankCircuits.Cash.Proof.node q326 q285) q372 q373 (@RankCircuits.Cash.Proof.ajs ℝ q10 q285 q326) :); have q375 := (@RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q326 :);
     have q376 := (@RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q326) (RankCircuits.Cash.Proof.node q369 q285) :);
     have q377 := (RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q375 (@RankCircuits.Cash.Proof.aj ℝ q10 q369 q285) q376 :); have q378 := (RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q371 q374 q377 :);
     have q379 := (@RankCircuits.Cash.Proof.cLeaf ℝ q10 q325 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q384 := (@RankCircuits.Cash.Proof.right1 ℝ _ q369 q285 q296 RankCircuits.Cash.Proof.z q369 q383 (@RankCircuits.Cash.Proof.azr ℝ q10 q369) :);
     have q385 := (@RankCircuits.Cash.Proof.left0 ℝ _ q296 q358 (RankCircuits.Cash.Proof.node q369 q285) q369 (RankCircuits.Cash.Proof.node q369 q358) q384 (@RankCircuits.Cash.Proof.aj ℝ q10 q369 q358) :);
     have q398 : (∀ (q35 : State W), Below x q30 q35 ∧ f q35 ≤ q31 → ∃ y, Below x (q240 * d / q4) y ∧ f y ≤ f x - q240 / q3) := (fun (q35 : State W) (q36 : Below x q30 q35 ∧ f q35 ≤ q31) => have q278 := (@RankCircuits.Cash.Proof.epsR ℝ q10
     (RankCircuits.Cash.Proof.pre (f q35) 1 RankCircuits.Cash.Proof.eps) :); have q279 := (RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 1 q278) rfl :);
     let q282 := (RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre (f q35) 1 RankCircuits.Cash.Proof.eps) :); let q283 := (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q282 :);
     have q286 := (RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q279 q281 (@RankCircuits.Cash.Proof.aj ℝ q10 q283 q285) :); have q312 := (@RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (f q35) 1 RankCircuits.Cash.Proof.eps)
     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q313 := (RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (f q35)) q312 :); have q314 := (RankCircuits.Cash.Proof.normSub _ _ _ _ _ q311 q313
     (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q316 := (RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩)
     (RankCircuits.Cash.Proof.preR q3 _ _ _ 1 q278) rfl :); let q321 := (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q282 :); have q322 := (RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q318 q316 (@RankCircuits.Cash.Proof.ajs ℝ q10 q320 q321) :);
     have q327 := (@RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.node q321 q320) q326 :); have q328 := (RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q322 q324 q327 :); have q338 := (@RankCircuits.Cash.Proof.cLeaf ℝ q10 q282
     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q339 := (@RankCircuits.Cash.Proof.right1 ℝ _ q334 q321 q283 RankCircuits.Cash.Proof.z q334 q338 (@RankCircuits.Cash.Proof.azr ℝ q10 q334) :); have q340 := (@RankCircuits.Cash.Proof.right0 ℝ _
     (RankCircuits.Cash.Proof.node q334 q321) q320 q283 q334 (RankCircuits.Cash.Proof.node q334 q320) q339 (@RankCircuits.Cash.Proof.aj ℝ q10 q334 q320) :); have q396 := (fun (q37 : Below x q30 q35) (q38 : f q35 ≤ q31) =>
     have q234 := (Eq.mp (Eq.trans (propext q39) (forall_congr q49)) q1 _ (Below.mono q37 (Classical.byContradiction q233)) :); have q315 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q314 q38 :);
     have q329 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q315 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q277 rfl) q328 :); have q337 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q329
     (RankCircuits.Cash.Proof.heqMul _ _ _ q298 q336) (@RankCircuits.Cash.Proof.both ℝ _ q326 _ q335 q334 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q325 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.left0 ℝ _ q321 q320 q334 _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q321 q334) (@RankCircuits.Cash.Proof.aj ℝ _ _ q320)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
     have q394 : (∀ (q235 : State W), Below q35 q5 q235 ∧ f q235 + q6 < f q35 → ∃ y, Below x (q240 * d / q4) y ∧ f y ≤ f x - q240 / q3) := (fun (q235 : State W) (q236 : Below q35 q5 q235 ∧ f q235 + q6 < f q35) =>
     have q270 := (RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (f q235)) (@RankCircuits.Cash.Proof.invOther ℝ _ q3 q3 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q3)
     (@RankCircuits.Cash.Proof.normAtom ℝ q10 q3) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) :); have q273 := (@RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre
     (f q235) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q274 := (RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q272 q273 q13 :); have q275 := (RankCircuits.Cash.Proof.normSub _ _ _ _ _
     (@RankCircuits.Cash.Proof.normAtom ℝ q10 (f q35)) (RankCircuits.Cash.Proof.normNeg _ _ _ q270 q274) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q287 := (@RankCircuits.Cash.Proof.epsR ℝ q10 (RankCircuits.Cash.Proof.pre (f q235) 1 RankCircuits.Cash.Proof.eps) :); have q288 := (RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩)
     (RankCircuits.Cash.Proof.preR q3 _ _ _ 1 q287) rfl :); let q289 := (RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre (f q235) 1 RankCircuits.Cash.Proof.eps) :); let q290 := (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q289 :);
     have q291 := (@RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.node q283 q285) q290 :); have q292 := (RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q286 q288 q291 :); have q341 := (@RankCircuits.Cash.Proof.aj ℝ q10
     (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q290) (RankCircuits.Cash.Proof.node q334 q320) :); have q342 := (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q340 q341 :);
     have q354 := (RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (f q235)) (RankCircuits.Cash.Proof.normNeg _ _ _ q349 q353) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q360 := (RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 1 q287) rfl :);
     let q362 := (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q289 :); have q363 := (RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q360 q361 (@RankCircuits.Cash.Proof.ajs ℝ q10 q362 q335) :); have q364 := (@RankCircuits.Cash.Proof.ajs ℝ q10
     (RankCircuits.Cash.Proof.node q296 q358) (RankCircuits.Cash.Proof.node q335 q362) :); have q365 := (RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q359 q363 q364 :);
     have q380 := (@RankCircuits.Cash.Proof.left0 ℝ _ q335 q362 q326 RankCircuits.Cash.Proof.z q362 q379 (@RankCircuits.Cash.Proof.azl ℝ q10 q362) :); have q381 := (@RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q362 :); have q382 := (@RankCircuits.Cash.Proof.right1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q326 (RankCircuits.Cash.Proof.node q335 q362) q362
     (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q362) q380 q381 :); have q386 := (@RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q362) (RankCircuits.Cash.Proof.node q369 q358) :); have q387 := (RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q382 q385 q386 :); have q392 := (fun (q237 : Below q35 q5 q235)
     (q238 : f q235 + q6 < f q35) => have q268 := (Below.mono (Below.trans q37 q237) (Classical.byContradiction q267) :); have q276 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q275 q238 :);
     have q293 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q276 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q277 rfl) q292 :); have q303 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q293
     (RankCircuits.Cash.Proof.heqMul _ _ _ q298 q302) (@RankCircuits.Cash.Proof.both ℝ _ q290 _ _ q296 _ q283 _ (@RankCircuits.Cash.Proof.ajs ℝ _ q290 _) (@RankCircuits.Cash.Proof.left1 ℝ _ q283 q285 q296 _ q283
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q284 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q283)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q283)) :);
     have q343 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q303 q337 q342 :); have q390 := (fun (q269 : ¬f q235 ≤ f x - q240 / q3) =>
     have q355 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q354 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q269) :); have q366 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q355 (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q277 rfl) q365 :); have q388 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q366 (RankCircuits.Cash.Proof.heqMul _ _ _ q298 q378) q387 :);
     have q389 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q343 q388 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q290 _ q362 _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q289 _ _ (@Eq.refl Bool true)) q13) (@RankCircuits.Cash.Proof.both ℝ _ q334 q320 q369 q358 _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q319 _ _ (@Eq.refl Bool true)) q13) q13) :); (RankCircuits.Cash.Proof.hfalse q389 :) :); (@Exists.intro (State W) (fun y => Below x
     (q240 * d / q4) y ∧ f y ≤ f x - q240 / q3) q235 (And.intro q268 (Classical.byContradiction q390)) :) :); (@And.casesOn _ _ (fun x_1 => ∃ y, Below x (q240 * d / q4) y ∧ f y ≤ f x - q240 / q3) q236 q392 :) :); (@Exists.casesOn _ _
     (fun x_1 => ∃ y, Below x (q240 * d / q4) y ∧ f y ≤ f x - q240 / q3) q234 q394 :) :); (@And.casesOn _ _ (fun x_1 => ∃ y, Below x (q240 * d / q4) y ∧ f y ≤ f x - q240 / q3) q36 q396 :) :); (@Exists.casesOn _ _ (fun x_1 => ∃ y, Below x
     (q240 * d / q4) y ∧ f y ≤ f x - q240 / q3) (q29 q34) q398 :) :); have q404 := (@Nat.recAux.{0} (fun n => n ≤ q8 → ∃ y, Below x (Nat.cast (R := ℝ) n * d / q4) y ∧ f y ≤ f x - Nat.cast (R := ℝ) n / q3) (fun (q7 : 0 ≤ q8) => q27) q400 q8
     (@le_rfl ℕ Nat.instPreorder q8) :); (@Exists.casesOn _ _ (fun x => False) q404 q562 :)
   exact Classical.byContradiction q563)

/-- Masked cold query value. -/
def value (x : State W) (μ : P.Mask) (A : P.QueryBlock) : ℝ :=
  x.w.cold (A.map μ.play)

end State

variable {C : P.Cabinet} {μ : P.Mask} {x y : State W} {d e : ℝ}

theorem Ready.small (r : Ready C μ x d) {l} (h : C.Small l) :
    x.w.Has (l.map μ.play.slot) :=
  r.has h.fits (by (set_option backward.isDefEq.respectTransparency false in
                    let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    have q3 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                    let q4 : ℝ := Nat.cast (Scale.T P.s)
                    have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q3) rfl
                    have q6 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q5
                    have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 2 q3) rfl
                    have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 4 4 q3) rfl
                    have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q6 q7) q8
                    have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 8 1 q3) rfl
                    have q11 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q10
                    have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 9 9 q3) rfl
                    have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q11 q12
                    have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 18 18 q3) rfl
                    have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q13 q14
                    have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 36 1 q3) rfl
                    have q17 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q16
                    have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 37 37 q3) rfl
                    have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q17 q18
                    have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 74 1 q3) rfl
                    have q21 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q19 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q20
                    have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 75 75 q3) rfl
                    have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
                    have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 150 150 q3) rfl
                    have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                    let q26 := RankCircuits.Cash.Proof.pre q4 300 RankCircuits.Cash.Proof.eps
                    have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 d) (RankCircuits.Cash.Proof.normNeg _ _ _ q25 q27) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                    have q29 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q28 (deep r)
                    have q30 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (SlotList.size l))
                    have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q32 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 d) q31
                    have q33 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q30 q32 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                    let q36 : ℝ := Nat.cast P.s.M
                    have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q36 _ _ _ 2 2 q3) rfl
                    have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _))
                      (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q3) rfl)) q37
                    have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q36 _ _ _ 4 1 q3) rfl
                    have q40 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q38 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q36) q39
                    have q41 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q2 P.s.M 5) q40
                    have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    let q43 := RankCircuits.Cash.Proof.pre q36 5 RankCircuits.Cash.Proof.eps
                    have q44 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps))
                    have q45 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q41 (RankCircuits.Cash.Proof.normNeg _ _ _ q30 q42) q44
                    have q46 := @RankCircuits.Cash.Proof.sendCmp ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size l) (P.s.M ^ 5 :) (Cabinet.Small.size h)
                    have q48 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                    have q49 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q48
                    have q50 := Grains.Proof.lower _ _ _ q49 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                    have q51 := Grains.Proof.lower _ _ _ q50 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                    have q52 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                    have q53 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                    have q54 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q51 q52) (Grains.Proof.head _ _ _ _ q53)
                    have q55 := Grains.Proof.step _ _ _ q54 (@Grains.Proof.head q36 q4 1000000 _ (@Grains.Proof.tail _ q36 64 _ q53)) 0 300 _ 300 _ _ (Grains.Proof.nil q4) rfl
                    have q56 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q51 q52) (Grains.Proof.head _ _ _ _ q53) 5 0 _ 299999995 RankCircuits.Cash.Proof.eps q26 q55 rfl
                    have q57 := Grains.Proof.step _ _ _ q51 q52 0 0 _ 19199999680 q43 q26 q56 rfl
                    have q58 := Grains.Proof.step _ _ _ q50 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 614399989760 q43 q26 q57 rfl
                    have q59 := Grains.Proof.step _ _ _ q49 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 19660799672320 q43 q26 q58 rfl
                    have q60 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 19660799672320 q43 q26 q59 rfl
                    have q61 := Grains.Proof.repay 1000000 19660799672320 13 q43 q26 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (RankCircuits.Cash.Proof.leaf
                      ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q43)) (Grains.Proof.b_one 1000000 rfl) q60 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                    have q62 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                    have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q26) rfl
                    have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q43) rfl
                    have q65 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q26) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
                    have q66 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q63 q64 q65
                    have q67 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q61 q62 q66
                    have q68 := Grains.Proof.lower _ _ _ q54 (@Grains.Proof.head q36 q4 1000000 _ (@Grains.Proof.tail _ q36 64 _ q53))
                    have q69 := Grains.Proof.pre_pos _ 300 _ q68 Grains.Proof.eps_pos
                    have q70 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q69 rfl
                    have q71 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q26 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                      (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                    have q72 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
                    have q73 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q67 q70 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q71 q72)
                    have q75 := fun (q1 : ¬Nat.cast (SlotList.size l) ≤ d) => have q34 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q33 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                      have q35 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q29 q34 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q31 (@RankCircuits.Cash.Proof.azr ℝ _ _))
                      (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q47 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q35 (RankCircuits.Cash.Proof.certify _ _ _ _ q45 q46)
                      (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q42 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                      have q74 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q47 q73 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q26 _ _ rfl)
                      (@RankCircuits.Cash.Proof.cLeaf ℝ _ q43 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q74 :)
                    exact Classical.byContradiction q75))

theorem Ready.bound (r : Ready C μ x d) {A : P.QueryBlock} (h : C.Probe A) :
    |x.value μ A| ≤ (P.s.M : ℝ)^12 := by
  refine (x.sound.bound none (A.map μ.play) (r.small h.toSmall) (by (set_option backward.isDefEq.respectTransparency false in
                                                                     have q2 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                     have q3 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q2
                                                                     have q4 := Grains.Proof.lower _ _ _ q3 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                     have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                     have q6 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                     have q7 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                     have q8 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q5 q6) (Grains.Proof.head _ _ _ _ q7)
                                                                     have q9 := Grains.Proof.pre_pos _ 1 _ q8 Grains.Proof.eps_pos
                                                                     let q10 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                     have q11 := @RankCircuits.Cash.Proof.normAtom ℝ q10 (Nat.cast P.s.M)
                                                                     have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q13 := @RankCircuits.Cash.Proof.azl ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps))
                                                                     have q14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q10) (RankCircuits.Cash.Proof.normNeg _ _ _ q11 q12) q13
                                                                     have q16 := @RankCircuits.Cash.Proof.epsR ℝ q10 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps)
                                                                     have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q16 rfl
                                                                     have q19 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                                     have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                     have q22 := fun (q1 : @Not (@LE.le ℝ _ 0 (Nat.cast P.s.M))) => have q15 := (@RankCircuits.Cash.Proof.certify _ q10 RankCircuits.Cash.Proof.Kind.gt _ _ _ q14
                                                                       (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q18 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q9 rfl) q15 q17 :);
                                                                       have q21 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q18 q19 q20 :); (RankCircuits.Cash.Proof.hfalse q21 :)
                                                                     exact Classical.byContradiction q22))
    (h.clamp.map μ.play)).trans ?_
  rw [Block.slots_map]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast P.s.M
   let q3 := SlotList.total (SlotList.map (Mask.play μ).slot (Block.slots A)) wrate
   let q4 := SlotList.total (SlotList.map (Mask.play μ).slot (Block.slots A)) werr
   have q5 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q6 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q5
   have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q8 := Grains.Proof.lower _ _ _ q7 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q9 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q10 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q11 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q8 q9) (Grains.Proof.head _ _ _ _ q10)
   have q12 := Grains.Proof.pre_pos _ 5 _ q11 Grains.Proof.eps_pos
   have q13 := Grains.Proof.pre_pos _ 1 _ q11 Grains.Proof.eps_pos
   let q14 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q15 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q16 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q14 q15)
   have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 (@Eq.refl Bool true)
   let q18 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q19 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q14 q18)
   have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 (@Eq.refl Bool true)
   let q21 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q15)
   let q22 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q18)
   have q23 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q17 q20 (@RankCircuits.Cash.Proof.ajs ℝ q14 q21 q22)
   have q24 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q14 q2) (@RankCircuits.Cash.Proof.normAdd ℝ _ q3 q4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3) (@RankCircuits.Cash.Proof.normAtom ℝ _ q4)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q23
   have q25 := @RankCircuits.Cash.Proof.epsL ℝ q14 RankCircuits.Cash.Proof.eps
   have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q25) rfl
   have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ q14 q2)) q26
   have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q25) rfl
   have q29 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q27 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q2) q28
   have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q25) rfl
   have q31 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q29 q30
   have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 6 q25) rfl
   have q33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q31 q32
   have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 (RankCircuits.Cash.Proof.pre q2 12 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q24 (RankCircuits.Cash.Proof.normNeg _ _ _ q33 q34) (@RankCircuits.Cash.Proof.left0 ℝ _ q22 q21 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q22 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q21))
   have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 11 q25) rfl
   have q38 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q20 q37 (@RankCircuits.Cash.Proof.aj ℝ _ q22 _)
   have q39 := @RankCircuits.Cash.Proof.ajs ℝ q14 q21 (RankCircuits.Cash.Proof.node q22 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 12 RankCircuits.Cash.Proof.eps)))
   have q40 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q17 q38 q39
   have q42 := @RankCircuits.Cash.Proof.normAtom ℝ q14 (Nat.cast (SlotList.size (Block.slots A)))
   have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q25) rfl
   have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q25) rfl
   have q45 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q27 q44
   have q46 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q45 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q2) q43
   let q47 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Block.slots A))) 1 RankCircuits.Cash.Proof.eps
   have q48 := RankCircuits.Cash.Proof.preR q2 _ _ _ 5 (@RankCircuits.Cash.Proof.epsR ℝ q14 q47)
   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
   have q50 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q42 q46 q49
   have q51 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18)
   have q52 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q14 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q14 q4) q51
   have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q55 := @RankCircuits.Cash.Proof.azl ℝ q14 RankCircuits.Cash.Proof.z
   let q56 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18
   have q57 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q15) q56 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q53 q54 q55
   let q58 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 5 q47)
   have q59 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15) (RankCircuits.Cash.Proof.node q56 q58)
   have q60 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q14 q58 q56) q59
   have q61 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q50 (RankCircuits.Cash.Proof.normNeg _ _ _ q52 q57) q60
   have q62 := total_le r (Cabinet.Small.fits (Cabinet.Probe.toSmall h))
   have q63 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q61 q62
   have q64 := @RankCircuits.Cash.Proof.right0 ℝ _ q56 q58 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18) RankCircuits.Cash.Proof.z q58 q54 (@RankCircuits.Cash.Proof.azl ℝ q14 q58)
   let q65 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 11 RankCircuits.Cash.Proof.eps)
   have q66 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q64 (@RankCircuits.Cash.Proof.aj ℝ q14 q58 q65)
   have q67 := @RankCircuits.Cash.Proof.azl ℝ q14 (RankCircuits.Cash.Proof.node q58 q65)
   have q68 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q53 q66 q67
   have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 6 q25) rfl
   have q71 := RankCircuits.Cash.Proof.preL q2 _ _ _ 5 (@RankCircuits.Cash.Proof.epsL ℝ q14 q47)
   have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
   have q73 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q70 q72 (@RankCircuits.Cash.Proof.ajs ℝ q14 q65 q58)
   have q75 := @RankCircuits.Cash.Proof.sendCmp ℝ q14 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (Block.slots A)) (P.s.M ^ 5 :) (Cabinet.Small.size (Cabinet.Probe.toSmall h))
   have q76 := @RankCircuits.Cash.Rules.castNatPow ℝ q14 P.s.M 5
   have q77 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q78 := @RankCircuits.Cash.Proof.ajs ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 5 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47)
   have q79 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q76 q46) (RankCircuits.Cash.Proof.normNeg _ _ _ q42 q77) q78
   have q81 := @RankCircuits.Cash.Proof.epsR ℝ q14 (RankCircuits.Cash.Proof.pre q2 5 RankCircuits.Cash.Proof.eps)
   have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
   have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 1 q25) rfl
   have q84 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q82 q83 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q86 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q8 q9) (Grains.Proof.head _ _ _ _ q10) 0 1 _ 1 _ _ (Grains.Proof.nil q2) rfl
   let q87 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   have q88 := Grains.Proof.step _ _ _ q8 q9 0 0 _ 64 RankCircuits.Cash.Proof.eps q87 q86 rfl
   have q89 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2048 RankCircuits.Cash.Proof.eps q87 q88 rfl
   have q90 := Grains.Proof.step _ _ _ q6 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536 RankCircuits.Cash.Proof.eps q87 q89 rfl
   have q91 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q5 0 0 _ 65536 RankCircuits.Cash.Proof.eps q87 q90 rfl
   let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q87
   have q93 := Grains.Proof.repay 1000000 65536 13 RankCircuits.Cash.Proof.eps q87 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q92) (Grains.Proof.b_one 1000000 rfl) q91 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q94 := @RankCircuits.Cash.Proof.hpos ℝ q14 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) q25 rfl
   have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q14 q87) rfl
   have q97 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q87)
   have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q95 q96 q97
   have q99 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q93 q94 q98
   have q100 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q13 rfl
   have q101 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q92
   have q102 := @RankCircuits.Cash.Proof.aLeaf ℝ q14 q87 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q103 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q102 q101
   have q104 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q99 q100 q103
   have q106 := fun (q1 : (¬q2 * (q3 + q4) ≤ q2 ^ 12 :)) => have q36 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q35 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q41 := (Grains.Proof.reduce _ _ _ _
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q13 rfl) q36 q40 :); have q69 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q41 q63 q68 :); have q74 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q12 rfl) q69 q73 :); have q80 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q74 (RankCircuits.Cash.Proof.certify _ _ _ _ q79 q75) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q77 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q85 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q12 rfl) q80 q84 :); have q105 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q85 q104 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q92 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q87 _ _ (@Eq.refl Bool true)) q55) :); (RankCircuits.Cash.Proof.hfalse q105 :)
   exact Classical.byContradiction q106)

theorem Ready.decreases (r : Ready C μ x d) {A : P.QueryBlock} (h : C.Small A.slots)
    (cheap : x.Below e y) (low : e ≤ d/2) :
    y.value μ A ≤ x.value μ A :=
  (cheap.gap.preserves (s := d) (t := d/2) (by (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                have q4 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q4 rfl
                                                have q6 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 2) q5
                                                have q7 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
                                                have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q7 rfl
                                                have q9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) q6 q8
                                                have q10 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 d 2) q9
                                                have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre e 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q12 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e) q11
                                                have q13 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                                  (RankCircuits.Cash.Proof.pre e 1 RankCircuits.Cash.Proof.eps))
                                                have q14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q10 q12 q13
                                                have q15 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q14 low
                                                have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q17 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) q16
                                                have q18 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                  (RankCircuits.Cash.Proof.pre e 1 RankCircuits.Cash.Proof.eps))
                                                have q19 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.normAtom ℝ q3 e) q18
                                                have q20 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                                have q21 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                  (RankCircuits.Cash.Proof.pre e 1 RankCircuits.Cash.Proof.eps))
                                                have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q19 q17 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q20 q21)
                                                have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre e 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q26 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                                have q27 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q24 q25 q26
                                                have q29 := fun (q1 : ¬d / 2 + e ≤ d) => have q23 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q22 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                  have q28 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q15 q23 q27 :); (RankCircuits.Cash.Proof.hfalse q28 :)
                                                exact Classical.byContradiction q29))).cold
    (r.rich h.fits) (by
      change (A.slots.size : ℝ) ≤ d/2
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q4 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
       let q5 : ℝ := Nat.cast (Scale.T P.s)
       have q6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q4) rfl
       have q7 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q6
       have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q4) rfl
       have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 4 4 q4) rfl
       have q10 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q7 q8) q9
       have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 8 1 q4) rfl
       have q12 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q5) q11
       have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 9 9 q4) rfl
       have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q12 q13
       have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 18 18 q4) rfl
       have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q14 q15
       have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 36 1 q4) rfl
       have q18 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q5) q17
       have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 37 37 q4) rfl
       have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
       have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 74 1 q4) rfl
       have q22 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q5) q21
       have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 75 75 q4) rfl
       have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
       have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 150 150 q4) rfl
       have q26 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q24 q25
       let q27 := RankCircuits.Cash.Proof.pre q5 300 RankCircuits.Cash.Proof.eps
       have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) (RankCircuits.Cash.Proof.normNeg _ _ _ q26 q28) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q30 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q29 (deep r)
       have q31 := Grains.Proof.pos (⟨1, 0, 1⟩) _ Grains.Proof.eps_pos rfl
       have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q27) rfl
       have q33 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
       have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q33 rfl
       have q35 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q32 q34 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q36 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q30 q31 q35
       have q37 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (SlotList.size (Block.slots A)))
       have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q4 rfl
       have q39 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 2) q38
       have q40 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) q39 q34
       have q41 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 d 2) q40
       have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       have q43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q37 (RankCircuits.Cash.Proof.normNeg _ _ _ q41 q42) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       let q46 : ℝ := Nat.cast P.s.M
       have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q46 _ _ _ 2 2 q4) rfl
       have q48 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _))
         (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q4) rfl)) q47
       have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q46 _ _ _ 4 1 q4) rfl
       have q50 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q48 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q46) q49
       have q51 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q3 P.s.M 5) q50
       have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Block.slots A))) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q53 := RankCircuits.Cash.Proof.pre q46 5 RankCircuits.Cash.Proof.eps
       have q54 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size
         (Block.slots A))) 1 RankCircuits.Cash.Proof.eps))
       have q55 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q51 (RankCircuits.Cash.Proof.normNeg _ _ _ q37 q52) q54
       have q56 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (Block.slots A)) (P.s.M ^ 5 :) (Cabinet.Small.size h)
       have q58 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
       have q59 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q58
       have q60 := Grains.Proof.lower _ _ _ q59 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
       have q61 := Grains.Proof.lower _ _ _ q60 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q62 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q63 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q64 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q61 q62) (Grains.Proof.head _ _ _ _ q63)
       have q65 := Grains.Proof.step _ _ _ q64 (@Grains.Proof.head q46 q5 1000000 _ (@Grains.Proof.tail _ q46 64 _ q63)) 0 300 _ 300 _ _ (Grains.Proof.nil q5) rfl
       have q66 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q61 q62) (Grains.Proof.head _ _ _ _ q63) 5 0 _ 299999995 RankCircuits.Cash.Proof.eps q27 q65 rfl
       have q67 := Grains.Proof.step _ _ _ q61 q62 0 0 _ 19199999680 q53 q27 q66 rfl
       have q68 := Grains.Proof.step _ _ _ q60 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 614399989760 q53 q27 q67 rfl
       have q69 := Grains.Proof.step _ _ _ q59 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 19660799672320 q53 q27 q68 rfl
       have q70 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 19660799672320 q53 q27 q69 rfl
       have q71 := Grains.Proof.repay 1000000 19660799672320 13 q53 q27 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27) (RankCircuits.Cash.Proof.leaf
         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q53)) (Grains.Proof.b_one 1000000 rfl) q70 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q72 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
       have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q27) rfl
       have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q53) rfl
       have q75 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q27) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53)
       have q76 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q73 q74 q75
       have q77 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q71 q72 q76
       have q78 := Grains.Proof.lower _ _ _ q64 (@Grains.Proof.head q46 q5 1000000 _ (@Grains.Proof.tail _ q46 64 _ q63))
       have q79 := Grains.Proof.pre_pos _ 300 _ q78 Grains.Proof.eps_pos
       have q80 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q79 rfl
       have q81 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q27 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 1⟩) rfl
       have q82 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q27) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53)
       have q83 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q77 q80 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q81 q82)
       have q85 := fun (q1 : ¬Nat.cast (SlotList.size (Block.slots A)) ≤ d / 2) => have q44 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q43 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
         have q45 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q36 q44 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q42 (@RankCircuits.Cash.Proof.azr ℝ _ _))
         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q57 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q45 (RankCircuits.Cash.Proof.certify _ _ _ _ q55 q56) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
         (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q52 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
         have q84 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q57 q83 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q27 _ _ rfl)
         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q53 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q84 :)
       exact Classical.byContradiction q85))

/-- Single mask ready throughout forward ball (including d-plenty throughout). -/
structure Tower (C : P.Cabinet) (μ : P.Mask) (x : State W) (d : ℝ) : Prop where
  nn : 0 ≤ d
  below {y : State W} : x.Below d y → Ready C μ y d

namespace Tower

theorem ready (t : Tower C μ x d) : Ready C μ x d :=
  t.below (x.below_refl.mono t.nn)

end Tower

/-- Stability inside a ball. -/
def Calm (μ : P.Mask) (x : State W) (d : ℝ) (A : P.QueryBlock) : Prop :=
  ∀ ⦃y z : State W⦄, x.Below d y → x.Below d z →
    y.value μ A ≤ z.value μ A + (P.s.F : ℝ)⁻¹

theorem Calm.sub {A : P.QueryBlock} (h : Calm μ x d A) (c : x.Below e y)
    {r : ℝ} (low : e+r ≤ d) : Calm μ y r A :=
  fun _ _ c₁ c₂ => h ((c.trans c₁).mono low) ((c.trans c₂).mono low)

/-- Within readiness radius, settle sum of given cold probe values.
Individual prices can't increase; so each stabilizes in the resulting ball. -/
theorem Tower.stabilize (t : Tower C μ x d) (scores : Finset P.QueryBlock)
    (card : scores.card ≤ P.s.T^10) (probe : ∀ A ∈ scores, C.Probe A) :
    ∃ y, x.Below (d/4) y ∧ ∀ A ∈ scores, Calm μ y (d / (P.s.F : ℝ)^3) A := by
  let f (z : State W) := ∑ A ∈ scores, z.value μ A
  have bd (z) (c : x.Below d z) : |f z| ≤ (P.s.T : ℝ)^20 := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ _ <|
      fun A a => (t.below c).bound (probe A a)).trans ?_)
    rw [nsmul_eq_mul]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : ℝ := Nat.cast P.s.M
     let q3 : ℝ := Nat.cast (Scale.T P.s)
     have q4 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q5 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q4
     have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q8 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q9 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q10 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q9)
     have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head q2 q3 1000000 _ (@Grains.Proof.tail _ q2 64 _ q9))
     have q12 := Grains.Proof.pre_pos _ 10 _ q11 Grains.Proof.eps_pos
     let q13 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q14 := @RankCircuits.Cash.Proof.normAtom ℝ q13 (Nat.cast (Finset.card scores))
     have q15 := @RankCircuits.Cash.Proof.epsL ℝ q13 RankCircuits.Cash.Proof.eps
     have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q15) rfl
     have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q16
     have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q15) rfl
     have q19 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q2) q18
     have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q15) rfl
     have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
     have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 6 q15) rfl
     have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
     have q24 := @RankCircuits.Cash.Proof.epsR ℝ q13 (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card scores)) 1 RankCircuits.Cash.Proof.eps)
     have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 12 q24) rfl
     have q26 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q14 q23 q25
     have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q15) rfl
     have q28 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3))
       (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q3 _ _ _ 1 1 q15) rfl)) q27
     have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 1 q15) rfl
     have q30 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q28 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q3) q29
     have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 5 5 q15) rfl
     have q32 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q30 q31
     have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 10 10 q15) rfl
     have q34 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q32 q33
     have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 (RankCircuits.Cash.Proof.pre q3 20 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q36 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q26 (RankCircuits.Cash.Proof.normNeg _ _ _ q34 q35) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q38 := @RankCircuits.Cash.Proof.sendCmp ℝ q13 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Finset.card scores) (Scale.T P.s ^ 10 :) card
     have q39 := @RankCircuits.Cash.Rules.castNatPow ℝ q13 (Scale.T P.s) 10
     have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card scores)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q41 := RankCircuits.Cash.Proof.pre q3 10 RankCircuits.Cash.Proof.eps
     have q42 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q41) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card scores)) 1 RankCircuits.Cash.Proof.eps))
     have q43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q39 q32) (RankCircuits.Cash.Proof.normNeg _ _ _ q14 q40) q42
     have q44 := Grains.Proof.pre_pos _ 12 _ q10 Grains.Proof.eps_pos
     have q45 := RankCircuits.Cash.Proof.preR q2 _ _ _ 12 (@RankCircuits.Cash.Proof.epsR ℝ q13 q41)
     have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
     have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 12 q24) rfl
     have q48 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 12 q41)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 12 (RankCircuits.Cash.Proof.pre
       (Nat.cast (Finset.card scores)) 1 RankCircuits.Cash.Proof.eps)))
     have q49 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q46 q47 q48
     have q50 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q43 q38) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q44 rfl) q49
     have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 10 10 q15) rfl
     have q53 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q46 q52 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q55 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head q2 q3 1000000 _ (@Grains.Proof.tail _ q2 64 _ q9)) 0 10 _ 10 _ _ (Grains.Proof.nil q3) rfl
     have q56 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q9) 12 0 _ 9999988 RankCircuits.Cash.Proof.eps q41 q55 rfl
     let q57 := RankCircuits.Cash.Proof.pre q2 12 RankCircuits.Cash.Proof.eps
     have q58 := Grains.Proof.step _ _ _ q7 q8 0 0 _ 639999232 q57 q41 q56 rfl
     have q59 := Grains.Proof.step _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 20479975424 q57 q41 q58 rfl
     have q60 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 655359213568 q57 q41 q59 rfl
     have q61 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q4 0 0 _ 655359213568 q57 q41 q60 rfl
     have q62 := Grains.Proof.repay 1000000 655359213568 13 q57 q41 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q57)
       (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q41)) (Grains.Proof.b_one 1000000 rfl) q61 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q63 := @RankCircuits.Cash.Proof.hpos ℝ q13 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q13 q57) rfl
     have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q13 q41) rfl
     have q66 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q57) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q41)
     have q67 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q64 q65 q66
     have q68 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q62 q63 q67
     have q69 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q12 rfl
     have q70 := @RankCircuits.Cash.Proof.aLeaf ℝ q13 q41 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q71 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q57) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q41)
     have q72 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q68 q69 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q70 q71)
     have q74 := fun (q1 : (¬Nat.cast (Finset.card scores) * q2 ^ 12 ≤ q3 ^ 20 :)) => have q37 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q36 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q51 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q37 q50 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
       (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q54 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q12 rfl) q51 q53 :);
       have q73 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q54 q72 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q57 _ _ rfl)
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q41 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q73 :)
     exact Classical.byContradiction q74)
  obtain ⟨y,c,set⟩ := x.settle t.nn f bd
  have r := t.below (c.mono (by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                 let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 have q4 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                 have q5 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q4
                                 let q6 := RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps
                                 have q7 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                 have q8 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) q5 q7
                                 have q9 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q8 (nn t)
                                 have q10 := Grains.Proof.pos (⟨3, 0, 3⟩) _ Grains.Proof.eps_pos rfl
                                 have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 3⟩) (⟨3, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q6) rfl
                                 have q12 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q9 q10 q11
                                 have q13 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                 have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) q13 rfl
                                 have q15 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 4) q14
                                 have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q6) rfl
                                 have q17 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) q15 q16
                                 have q18 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 d 4) q17
                                 have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q20 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) q19
                                 have q21 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q6 (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (⟨0, 3, 3⟩) rfl
                                 have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q18 q20 q21
                                 have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨3, 0, 3⟩) (⟨0, 3, 3⟩) rfl
                                 have q26 := fun (q1 : ¬d / 4 ≤ d) => have q23 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q22 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                   have q25 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q12 q23 q24 :); (RankCircuits.Cash.Proof.hfalse q25 :)
                                 exact Classical.byContradiction q26)))

  refine ⟨y,c,?_⟩
  intro A a v z cv cz
  apply (r.decreases (probe A a).toSmall cv (by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 : ℝ := Nat.cast (Scale.F P.s)
                                                 have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                 have q5 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                                 have q6 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q5
                                                 have q7 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps))
                                                 have q8 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 d) q6 q7
                                                 have q9 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q8 (nn t)
                                                 have q10 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                 have q11 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q10
                                                 have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                 have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                 have q14 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                 have q15 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                 have q16 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q15)
                                                 have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q15))
                                                 have q18 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q15))) 0 3 _ 3 _ _ (Grains.Proof.nil q2) rfl
                                                 let q19 := RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps
                                                 have q20 := Grains.Proof.step _ _ _ q16 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q15)) 0 0 _ 3000000 RankCircuits.Cash.Proof.eps q19 q18 rfl
                                                 have q21 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q15) 0 0 _ 3000000000000 RankCircuits.Cash.Proof.eps q19 q20 rfl
                                                 have q22 := Grains.Proof.step _ _ _ q13 q14 0 0 _ 192000000000000 RankCircuits.Cash.Proof.eps q19 q21 rfl
                                                 have q23 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                   (Scale.grain P.s))))) 0 0 _ 6144000000000000 RankCircuits.Cash.Proof.eps q19 q22 rfl
                                                 have q24 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                   (Scale.grain P.s)))) 0 0 _ 196608000000000000 RankCircuits.Cash.Proof.eps q19 q23 rfl
                                                 have q25 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                                   (@Scale.grain _))) 0 0 _ 196608000000000000 RankCircuits.Cash.Proof.eps q19 q24 rfl
                                                 have q26 := Grains.Proof.repay 1000000 196608000000000000 13 RankCircuits.Cash.Proof.eps q19 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                   ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19))
                                                   (Grains.Proof.b_one 1000000 rfl) q25 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                 have q27 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                 have q28 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                                 have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                   (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q28 rfl
                                                 have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                   (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q19) rfl
                                                 have q31 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                   ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q19)
                                                 have q32 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q29 q30 q31
                                                 have q33 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q26 q27 q32
                                                 have q34 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q15)))
                                                 have q35 := Grains.Proof.pre_pos _ 3 _ q34 Grains.Proof.eps_pos
                                                 have q36 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q35 rfl
                                                 have q37 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q19 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                   (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 1⟩) rfl
                                                 have q38 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q19)
                                                 have q39 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q33 q36 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q37 q38)
                                                 have q40 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
                                                 have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q40 rfl
                                                 have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 3 q40) rfl
                                                 have q43 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩
                                                   (RankCircuits.Cash.Proof.pre q2 3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)))
                                                 have q44 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q41 q42 q43
                                                 have q45 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q9 q39 q44
                                                 have q46 := @RankCircuits.Cash.Rules.div_rule ℝ q4 d (q2 ^ 3 :)
                                                 have q47 := @RankCircuits.Cash.Proof.normAtom ℝ q4 ((q2 ^ 3)⁻¹ :)
                                                 have q48 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (q2 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps :)
                                                 have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL d _ _ _ 1 q48) (@Eq.refl Bool true)
                                                 have q50 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 d) q47 q49
                                                 have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q28 rfl
                                                 have q52 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q51
                                                 have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q40 rfl
                                                 have q54 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 d) q52 q53
                                                 have q55 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 d 2) q54
                                                 have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                 have q57 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q46 q50) (RankCircuits.Cash.Proof.normNeg _ _ _ q55 q56) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                 have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 3 q40) rfl
                                                 have q60 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre d 1 (RankCircuits.Cash.Proof.pre (q2 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps) :)
                                                 have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 3 q60) (@Eq.refl Bool true)
                                                 have q62 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre q2 3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)))
                                                   (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3 (RankCircuits.Cash.Proof.pre d 1 (RankCircuits.Cash.Proof.pre (q2 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps))) :)
                                                 have q63 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q59 q61 q62
                                                 have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q28) rfl
                                                 have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q28) rfl
                                                 have q67 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2)) q66
                                                 have q68 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q67 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q65
                                                 have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q2 _ _ _ 3 q48) rfl
                                                 have q70 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3 (RankCircuits.Cash.Proof.pre
                                                   (q2 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps)) :) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                 have q71 := Grains.Proof.invert _ _ _ _ _ q68 q47 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q35 rfl) q69 q70
                                                 have q72 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
                                                 have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q72 rfl
                                                 have q74 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (q2 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps :)
                                                 have q75 := RankCircuits.Cash.Proof.preL q2 _ _ _ 3 (RankCircuits.Cash.Proof.preR d _ _ _ 1 q74)
                                                 have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q75 (@Eq.refl Bool true)
                                                 have q77 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q73 q76 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                 have q80 := fun (q1 : (¬d / q2 ^ 3 ≤ d / 2 :)) => have q58 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q57 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                   have q64 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q58 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q35 rfl) q63 :);
                                                   have q78 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q64 (RankCircuits.Cash.Proof.heqMul _ _ _ q71 q77) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                   (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                                   (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q79 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q45 q78
                                                   (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q5) :);
                                                   (RankCircuits.Cash.Proof.hfalse q79 :)
                                                 exact Classical.byContradiction q80))).trans
  rw [← sub_le_iff_le_add']
  refine (Finset.single_le_sum (f := fun B => y.value μ B - z.value μ B)
    (fun B b => sub_nonneg.mpr (r.decreases (probe B b).toSmall cz (by (set_option backward.isDefEq.respectTransparency false in
                                                                        let q2 : ℝ := Nat.cast (Scale.F P.s)
                                                                        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                        let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                        have q5 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                                                        have q6 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q5
                                                                        have q7 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps))
                                                                        have q8 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 d) q6 q7
                                                                        have q9 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q8 (nn t)
                                                                        have q10 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                        have q11 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q10
                                                                        have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                        have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                          (Scale.grain P.s)))))
                                                                        have q14 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                          (Scale.grain P.s)))))
                                                                        have q15 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                          (Scale.grain P.s)))))
                                                                        have q16 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q15)
                                                                        have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q15))
                                                                        have q18 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q15))) 0 3 _ 3 _ _
                                                                          (Grains.Proof.nil q2) rfl
                                                                        let q19 := RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps
                                                                        have q20 := Grains.Proof.step _ _ _ q16 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q15)) 0 0 _ 3000000 RankCircuits.Cash.Proof.eps q19 q18 rfl
                                                                        have q21 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q15) 0 0 _ 3000000000000 RankCircuits.Cash.Proof.eps q19 q20 rfl
                                                                        have q22 := Grains.Proof.step _ _ _ q13 q14 0 0 _ 192000000000000 RankCircuits.Cash.Proof.eps q19 q21 rfl
                                                                        have q23 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                          (Scale.grain P.s))))) 0 0 _ 6144000000000000 RankCircuits.Cash.Proof.eps q19 q22 rfl
                                                                        have q24 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                          (Scale.grain P.s)))) 0 0 _ 196608000000000000 RankCircuits.Cash.Proof.eps q19 q23 rfl
                                                                        have q25 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                                                          (@Scale.grain _))) 0 0 _ 196608000000000000 RankCircuits.Cash.Proof.eps q19 q24 rfl
                                                                        have q26 := Grains.Proof.repay 1000000 196608000000000000 13 RankCircuits.Cash.Proof.eps q19 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                          ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19))
                                                                          (Grains.Proof.b_one 1000000 rfl) q25 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                        have q27 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                        have q28 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                                                        have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                          (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q28 rfl
                                                                        have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                          (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q19) rfl
                                                                        have q31 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                          ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q19)
                                                                        have q32 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q29 q30 q31
                                                                        have q33 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q26 q27 q32
                                                                        have q34 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q15)))
                                                                        have q35 := Grains.Proof.pre_pos _ 3 _ q34 Grains.Proof.eps_pos
                                                                        have q36 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q35 rfl
                                                                        have q37 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q19 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                          (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                          (⟨1, 0, 1⟩) rfl
                                                                        have q38 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q19)
                                                                        have q39 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q33 q36 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q37 q38)
                                                                        have q40 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
                                                                        have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q40 rfl
                                                                        have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 3 q40) rfl
                                                                        have q43 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps))
                                                                          (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre q2 3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)))
                                                                        have q44 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q41 q42 q43
                                                                        have q45 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q9 q39 q44
                                                                        have q46 := @RankCircuits.Cash.Rules.div_rule ℝ q4 d (q2 ^ 3 :)
                                                                        have q47 := @RankCircuits.Cash.Proof.normAtom ℝ q4 ((q2 ^ 3)⁻¹ :)
                                                                        have q48 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (q2 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps :)
                                                                        have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL d _ _ _ 1 q48) (@Eq.refl Bool true)
                                                                        have q50 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 d) q47 q49
                                                                        have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q28 rfl
                                                                        have q52 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q51
                                                                        have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q40 rfl
                                                                        have q54 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 d) q52 q53
                                                                        have q55 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 d 2) q54
                                                                        have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                        have q57 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q46 q50) (RankCircuits.Cash.Proof.normNeg _ _ _ q55 q56) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                        have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 3 q40) rfl
                                                                        have q60 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre d 1 (RankCircuits.Cash.Proof.pre (q2 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps) :)
                                                                        have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 3 q60) (@Eq.refl Bool true)
                                                                        have q62 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre q2 3
                                                                          (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3
                                                                          (RankCircuits.Cash.Proof.pre d 1 (RankCircuits.Cash.Proof.pre (q2 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps))) :)
                                                                        have q63 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q59 q61 q62
                                                                        have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q28) rfl
                                                                        have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q28) rfl
                                                                        have q67 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2)) q66
                                                                        have q68 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q67 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q65
                                                                        have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q2 _ _ _ 3 q48) rfl
                                                                        have q70 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3 (RankCircuits.Cash.Proof.pre
                                                                          (q2 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps)) :) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                        have q71 := Grains.Proof.invert _ _ _ _ _ q68 q47 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q35 rfl) q69 q70
                                                                        have q72 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
                                                                        have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q72 rfl
                                                                        have q74 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (q2 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps :)
                                                                        have q75 := RankCircuits.Cash.Proof.preL q2 _ _ _ 3 (RankCircuits.Cash.Proof.preR d _ _ _ 1 q74)
                                                                        have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q75 (@Eq.refl Bool true)
                                                                        have q77 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q73 q76 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                        have q80 := fun (q1 : (¬d / q2 ^ 3 ≤ d / 2 :)) => have q58 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q57
                                                                          (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q64 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q58 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q35 rfl) q63 :);
                                                                          have q78 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q64 (RankCircuits.Cash.Proof.heqMul _ _ _ q71 q77)
                                                                          (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                                          (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                          have q79 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q45 q78
                                                                          (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
                                                                          (@Eq.refl Bool true)) q5) :); (RankCircuits.Cash.Proof.hfalse q79 :)
                                                                        exact Classical.byContradiction q80)))) a).trans ?_
  rw [Finset.sum_sub_distrib]
  exact sub_le_iff_le_add'.mpr (set z cz)

end OAI.NumberTheory.EllipticRank.Inv.Palette
