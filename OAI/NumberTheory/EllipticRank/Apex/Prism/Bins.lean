-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.Prism.API
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Tint

open Real Set
variable (T : Tint)

def step := (1+100*T.q)*T.h
def n := ⌊(1-500*T.q)*log 2/T.h⌋₊
abbrev Bin := Fin T.n
def c (i : T.Bin) := exp (32*T.q + i.val*T.step)

lemma c_pos (i) : 0 < T.c i := exp_pos _

namespace Good

variable {T} (g : T.Good)
include g

lemma tiny : 0 < T.h ∧ T.h ≤ T.q ∧ 0 < T.δ ∧ T.δ ≤ T.q ∧ T.q ≤ 1/10^6 :=
  ⟨g.h_pos,g.h_le,g.δ_pos,g.δ_le,g.q_le⟩

lemma q_pos : 0 < T.q := g.h_pos.trans_le g.h_le

omit g in
lemma log2 : 1/2 ≤ log 2 := by
  linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

lemma count : (1-600*T.q)*log 2 ≤ T.n*T.h := by (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 598)
                                                 have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                 have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 498)
                                                 let q6 := (1 - 500 * T.q) * log 2 / T.h
                                                 let q7 := ⌊q6⌋
                                                 let q8 : ℝ := Int.cast q7
                                                 have q9 := And.left (@RankCircuits.Cash.Rules.max_rule ℝ q4 q8 0)
                                                 let q10 := max q8 0
                                                 let q11 := RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps
                                                 have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q13 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q8) q12
                                                 have q14 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                                   ⟨0, 1, 0⟩ q11)
                                                 have q15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q10) q13 q14
                                                 have q16 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q15 q9
                                                 have q17 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                                 have q18 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q17
                                                 let q19 := RankCircuits.Cash.Proof.pre T.h 1 RankCircuits.Cash.Proof.eps
                                                 have q20 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19)
                                                 have q21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 T.h) q18 q20
                                                 have q22 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q21 (And.left (tiny g))
                                                 have q23 := @RankCircuits.Cash.Proof.preR ℝ _ T.h q11 RankCircuits.Cash.Proof.eps q11 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q11)
                                                 have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q23 (@Eq.refl Bool true)
                                                 have q25 := RankCircuits.Cash.Proof.preL q10 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q19)
                                                 have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 (@Eq.refl Bool true)
                                                 let q27 := RankCircuits.Cash.Proof.pre T.h 1 q11
                                                 let q28 := RankCircuits.Cash.Proof.pre q10 1 q19
                                                 let q29 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                                                 have q30 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q27) q29
                                                 have q31 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q24 q26 q30
                                                 have q32 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q16 q22 q31
                                                 have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q34 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 T.h) q33
                                                 let q35 := RankCircuits.Cash.Proof.pre T.q 1 RankCircuits.Cash.Proof.eps
                                                 let q36 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35
                                                 let q37 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q19
                                                 have q38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 T.q) q34 (@RankCircuits.Cash.Proof.aj ℝ q4 q36 q37)
                                                 have q39 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q38 (And.left (And.right (tiny g)))
                                                 have q40 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨49, 0, 0⟩) rfl
                                                 have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨49, 0, 0⟩) (⟨49, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q35) rfl
                                                 have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨49, 0, 0⟩) (⟨0, 49, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q19) rfl
                                                 let q43 := RankCircuits.Cash.Proof.leaf ⟨49, 0, 0⟩ q35
                                                 let q44 := RankCircuits.Cash.Proof.leaf ⟨0, 49, 0⟩ q19
                                                 have q45 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q41 q42 (@RankCircuits.Cash.Proof.aj ℝ q4 q43 q44)
                                                 have q46 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q39 q40 q45
                                                 have q48 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q34 (@RankCircuits.Cash.Proof.azl ℝ q4 q37)
                                                 have q50 := fun (q47 : T.h = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q48 q47
                                                 let q52 := RankCircuits.Cash.Proof.pre T.h⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                 have q53 := RankCircuits.Cash.Proof.preL T.h _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q52)
                                                 have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
                                                 have q55 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 T.h) (@RankCircuits.Cash.Proof.normAtom ℝ q4 (T.h⁻¹)) q54
                                                 let q56 := RankCircuits.Cash.Proof.pre T.h 1 q52
                                                 have q57 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q58 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q55 q57) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                 have q60 := fun (q51 : T.h * T.h⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q58 q51
                                                 have q61 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q4 T.h)
                                                 have q62 := Or.imp q50 q60 (And.right (And.right (And.right q61)))
                                                 have q64 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q66 := fun (q63 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q37) => have q65 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q63 q22 q64 :);
                                                   (RankCircuits.Cash.Proof.hfalse q65 :)
                                                 have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q56) (@Eq.refl Bool true)
                                                 have q68 := RankCircuits.Cash.Proof.preR (log 2) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q52)
                                                 have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL T.h _ _ _ 1 q68) (@Eq.refl Bool true)
                                                 let q70 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q56
                                                 let q71 := RankCircuits.Cash.Proof.pre (log 2) 1 q52
                                                 let q72 := RankCircuits.Cash.Proof.pre T.h 1 q71
                                                 let q73 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q72
                                                 have q74 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q67 q69 (@RankCircuits.Cash.Proof.ajs ℝ q4 q70 q73)
                                                 have q75 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                                 have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
                                                 have q77 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps)
                                                 have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q77 rfl
                                                 have q79 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q76 q78 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                 have q80 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q73
                                                 have q81 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps)) q70
                                                 have q82 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q73) (RankCircuits.Cash.Proof.node q70
                                                   (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps)))
                                                 have q83 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q80 q81 q82
                                                 have q84 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q79 q74 q83
                                                 have q85 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q62 q66) q84
                                                 have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 11⟩) (⟨1, 0, 11⟩) q75 rfl
                                                 have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 11⟩) (⟨1, 0, 5⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q72) (@Eq.refl Bool true)
                                                 let q88 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q72
                                                 have q89 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 11⟩ RankCircuits.Cash.Proof.eps) q88
                                                 have q90 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q86 q87 q89
                                                 have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 11⟩) (⟨0, 1, 11⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q56) rfl
                                                 have q92 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps)
                                                 have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 11⟩) (⟨0, 1, 5⟩) q92 rfl
                                                 let q94 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 11⟩ q56
                                                 have q95 := @RankCircuits.Cash.Proof.aj ℝ q4 q94 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps))
                                                 have q96 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q91 q93 q95
                                                 let q97 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 11⟩ RankCircuits.Cash.Proof.eps) q88
                                                 have q98 := @RankCircuits.Cash.Proof.aj ℝ q4 q97 (RankCircuits.Cash.Proof.node q94 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ (RankCircuits.Cash.Proof.pre
                                                   (log 2) 1 RankCircuits.Cash.Proof.eps)))
                                                 have q99 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q90 q96 q98
                                                 have q100 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q46 (RankCircuits.Cash.Proof.heqMul _ _ _ q85 q99) (@RankCircuits.Cash.Proof.right0 ℝ _ q97 _ _ _ _
                                                   (@RankCircuits.Cash.Proof.left0 ℝ _ q43 q44 q97 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q43 q97) (@RankCircuits.Cash.Proof.aj ℝ _ _ q44)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                 have q101 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                 have q102 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                                                 have q103 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 10)
                                                 have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q75 rfl
                                                 have q105 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q103 q104
                                                 have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q75 rfl
                                                 have q107 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q105 (@RankCircuits.Cash.Proof.normNat ℝ q4 10) q106
                                                 have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q75 rfl
                                                 have q109 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q107 q108
                                                 have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q75 rfl
                                                 have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q75 rfl
                                                 have q112 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) (RankCircuits.Cash.Proof.invConst _ _ _ q109 q110) q111
                                                 have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q114 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 T.q) q113
                                                 let q115 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35
                                                 have q116 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q115
                                                 have q117 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q102 q112) q114 q116
                                                 have q118 := And.right (And.right (And.right (And.right (tiny g))))
                                                 have q119 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q117 q118
                                                 have q120 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
                                                 have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
                                                 have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q35) rfl
                                                 have q123 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q35)
                                                 have q124 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q121 q122 q123
                                                 have q125 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q119 q120 q124
                                                 have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨600, 0, 0⟩) (⟨1, 0, 0⟩) (⟨600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q35) rfl
                                                 have q127 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 600) (@RankCircuits.Cash.Proof.normAtom ℝ q4 T.q) q126
                                                 have q128 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q35 (⟨600, 0, 0⟩) (⟨0, 600, 0⟩) rfl
                                                 have q129 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 600, 0⟩ q35)
                                                 have q130 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q127 q128) q129
                                                 have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
                                                 have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 600, 0⟩) (⟨1, 0, 0⟩) (⟨0, 600, 0⟩) (RankCircuits.Cash.Proof.preL T.q _ _ _ 1 q77) rfl
                                                 let q133 := RankCircuits.Cash.Proof.pre T.q 1 (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps)
                                                 let q134 := RankCircuits.Cash.Proof.leaf ⟨0, 600, 0⟩ q133
                                                 have q135 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps)) q134
                                                 have q136 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q131 q132 q135
                                                 have q137 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q130 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (log 2)) q136
                                                 have q138 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.realNFloor q6) (@Eq.trans ℝ _ q10 _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ q7)
                                                   (@RankCircuits.Cash.Proof.normAtom ℝ q4 q10))) (@RankCircuits.Cash.Proof.normAtom ℝ q4 T.h) q26
                                                 have q139 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 let q140 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q28
                                                 have q141 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast (n T) * T.h) q29 q140 q138 q139
                                                 have q142 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q137 q141 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q140)
                                                 have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q28) (@Eq.refl Bool true)
                                                 have q145 := RankCircuits.Cash.Proof.preR T.h _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q35)
                                                 have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (RankCircuits.Cash.Proof.preR q10 _ _ _ 1 q145) (@Eq.refl Bool true)
                                                 let q147 := RankCircuits.Cash.Proof.pre T.h 1 q35
                                                 let q148 := RankCircuits.Cash.Proof.pre q10 1 q147
                                                 let q149 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q148
                                                 have q150 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q144 q146 (@RankCircuits.Cash.Proof.ajs ℝ q4 q140 q149)
                                                 have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 600, 0⟩) (⟨0, 600, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q133) (@Eq.refl Bool true)
                                                 have q152 := @RankCircuits.Cash.Proof.aj ℝ q4 q134 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps))
                                                 have q153 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q151 q131 q152
                                                 have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (RankCircuits.Cash.Proof.preL T.q _ _ _ 1 q77) rfl
                                                 have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 600, 0⟩) (⟨600000000, 0, 0⟩) (RankCircuits.Cash.Proof.preB T.q _ _ _ 1 1 q77) rfl
                                                 let q156 := RankCircuits.Cash.Proof.pre T.q 2 (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps)
                                                 let q157 := RankCircuits.Cash.Proof.leaf ⟨600000000, 0, 0⟩ q156
                                                 let q158 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q133
                                                 have q159 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q155 q154 (@RankCircuits.Cash.Proof.ajs ℝ q4 q157 q158)
                                                 have q160 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q133 (⟨0, 600, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000600, 0⟩) rfl
                                                 have q161 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps)) q157
                                                 let q162 := RankCircuits.Cash.Proof.leaf ⟨0, 1000600, 0⟩ q133
                                                 have q163 := @RankCircuits.Cash.Proof.aj ℝ q4 q162 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                   (log 2) 1 RankCircuits.Cash.Proof.eps)) q157)
                                                 have q164 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q160 q161 q163
                                                 have q165 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q153 q159 q164
                                                 have q166 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q150 q165 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                 let q168 := RankCircuits.Cash.Proof.node q94 q149
                                                 have q169 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q94 q149) (@RankCircuits.Cash.Proof.aj ℝ q4 q168 q140)
                                                 have q170 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 5⟩) (⟨1, 0, 0⟩) (⟨5, 0, 5⟩) rfl
                                                 have q171 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨5, 0, 5⟩ (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps)) q157
                                                 have q172 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q170 q171
                                                 let q173 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨5, 0, 5⟩ (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps)) q157
                                                 have q174 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q172 (@RankCircuits.Cash.Proof.aj ℝ q4 q162 q173)
                                                 let q175 := RankCircuits.Cash.Proof.node q168 q140
                                                 let q176 := RankCircuits.Cash.Proof.node q162 q173
                                                 have q177 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q169 q174 (@RankCircuits.Cash.Proof.aj ℝ q4 q175 q176)
                                                 have q178 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q97 q43) q44) (RankCircuits.Cash.Proof.node q175 q176)
                                                 have q179 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q177 q178
                                                 have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB T.h _ _ _ 1 1 q75) rfl
                                                 have q182 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q22 q22 q181
                                                 have q183 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨49000000, 0, 0⟩) rfl
                                                 let q184 := RankCircuits.Cash.Proof.pre T.h 2 RankCircuits.Cash.Proof.eps
                                                 have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨49000000, 0, 0⟩) (⟨49000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q184) rfl
                                                 have q186 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q182 q183 q185
                                                 have q187 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q28) rfl
                                                 have q188 := RankCircuits.Cash.Proof.preB T.h _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q52)
                                                 have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q10 _ _ _ 1 q188) (@Eq.refl Bool true)
                                                 let q190 := RankCircuits.Cash.Proof.pre q10 1 (RankCircuits.Cash.Proof.pre T.h 2 q52)
                                                 let q191 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q190
                                                 have q192 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q187 q189 (@RankCircuits.Cash.Proof.ajs ℝ q4 q29 q191)
                                                 have q193 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q62 q66) q192
                                                 have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 5, 5⟩) (⟨5, 0, 5⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q190) (@Eq.refl Bool true)
                                                 have q195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5, 5⟩) (⟨0, 5, 5⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q28) (@Eq.refl Bool true)
                                                 let q196 := RankCircuits.Cash.Proof.leaf ⟨5, 0, 5⟩ q190
                                                 let q197 := RankCircuits.Cash.Proof.leaf ⟨0, 5, 5⟩ q28
                                                 have q198 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q194 q195 (@RankCircuits.Cash.Proof.aj ℝ q4 q196 q197)
                                                 have q199 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q186 (RankCircuits.Cash.Proof.heqMul _ _ _ q193 q198) (@RankCircuits.Cash.Proof.right0 ℝ _ q196 q197 _ _ _
                                                   (@RankCircuits.Cash.Proof.aj ℝ _ _ q196) (@RankCircuits.Cash.Proof.aj ℝ _ _ q197))
                                                 have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q19) rfl
                                                 have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) q145 rfl
                                                 have q202 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q200 q201 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                 have q203 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q125 q22 q202
                                                 have q204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨49, 0, 0⟩) (⟨0, 49000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q147) rfl
                                                 have q205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨49, 0, 0⟩) (⟨49, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q19) rfl
                                                 have q206 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q204 q205 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                 have q207 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q203 q40 q206
                                                 let q208 := RankCircuits.Cash.Proof.leaf ⟨49, 0, 0⟩ q19
                                                 let q209 := RankCircuits.Cash.Proof.leaf ⟨0, 49000000, 0⟩ q147
                                                 let q210 := RankCircuits.Cash.Proof.node q196 q208
                                                 have q211 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q196 q208) (@RankCircuits.Cash.Proof.aj ℝ q4 q209 q210)
                                                 let q212 := RankCircuits.Cash.Proof.leaf ⟨49000000, 0, 0⟩ q184
                                                 let q213 := RankCircuits.Cash.Proof.node q209 q210
                                                 have q214 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q211 (@RankCircuits.Cash.Proof.aj ℝ q4 q212 q213)
                                                 have q215 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q212 q213) q197
                                                 have q216 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q214 q215
                                                 have q217 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q199 q207 q216
                                                 let q218 := RankCircuits.Cash.Proof.node q212 q43
                                                 have q219 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q43 q212) (@RankCircuits.Cash.Proof.aj ℝ q4 q97 q218)
                                                 have q220 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q19 (⟨0, 49, 0⟩) (⟨49, 0, 0⟩) rfl
                                                 have q221 := @RankCircuits.Cash.Proof.right1 ℝ _ q196 q208 q44 RankCircuits.Cash.Proof.z q196 q220 (@RankCircuits.Cash.Proof.azr ℝ q4 q196)
                                                 let q222 := RankCircuits.Cash.Proof.node q209 q196
                                                 have q223 := @RankCircuits.Cash.Proof.right1 ℝ _ q209 q210 q44 q196 q222 q221 (@RankCircuits.Cash.Proof.aj ℝ q4 q209 q196)
                                                 let q224 := RankCircuits.Cash.Proof.node q97 q218
                                                 have q225 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q219 q223 (@RankCircuits.Cash.Proof.aj ℝ q4 q224 q222)
                                                 have q226 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q28 (⟨0, 1, 0⟩) (⟨0, 5, 5⟩) (⟨0, 11, 5⟩) rfl
                                                 let q227 := RankCircuits.Cash.Proof.leaf ⟨0, 11, 5⟩ q28
                                                 have q228 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q226 (@RankCircuits.Cash.Proof.aj ℝ q4 q168 q227)
                                                 let q229 := RankCircuits.Cash.Proof.node q168 q227
                                                 have q230 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q228 (@RankCircuits.Cash.Proof.aj ℝ q4 q229 q176)
                                                 have q231 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q224 q222) (RankCircuits.Cash.Proof.node q229 q176)
                                                 have q232 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q225 q230 q231
                                                 have q234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q145 rfl
                                                 have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB T.h _ _ _ 1 1 q75) rfl
                                                 have q236 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q234 q235 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                 have q237 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q39 q22 q236
                                                 have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨49000000, 0, 0⟩) (⟨0, 49000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q184) rfl
                                                 have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨49000000, 0, 0⟩) (⟨49000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q147) rfl
                                                 have q240 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q238 q239 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                 have q241 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q237 q183 q240
                                                 have q242 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL T.h _ _ _ 1 q68) rfl
                                                 let q243 := RankCircuits.Cash.Proof.pre T.q 1 q71
                                                 have q244 := @RankCircuits.Cash.Proof.preL ℝ _ T.h q52 q133 q243 1 (RankCircuits.Cash.Proof.preR T.q _ _ _ 1 q68)
                                                 have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨600, 0, 0⟩) (⟨0, 600, 0⟩) q244 (@Eq.refl Bool true)
                                                 let q246 := RankCircuits.Cash.Proof.pre T.h 1 q243
                                                 let q247 := RankCircuits.Cash.Proof.leaf ⟨0, 600, 0⟩ q246
                                                 let q248 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q72
                                                 have q249 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q245 q242 (@RankCircuits.Cash.Proof.ajs ℝ q4 q247 q248)
                                                 have q250 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q189 q249 (@RankCircuits.Cash.Proof.ajs ℝ _ q191 _)
                                                 have q251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨600, 0, 0⟩) (⟨600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q133) rfl
                                                 have q252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q77 rfl
                                                 let q253 := RankCircuits.Cash.Proof.leaf ⟨600, 0, 0⟩ q133
                                                 have q254 := @RankCircuits.Cash.Proof.aj ℝ q4 q253 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps))
                                                 have q255 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q251 q252 q254
                                                 let q256 := RankCircuits.Cash.Proof.node q253 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps))
                                                 have q257 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q187 q255 (@RankCircuits.Cash.Proof.aj ℝ q4 q29 q256)
                                                 have q258 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.node q29 q256) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q248 q247) q191)
                                                 have q259 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q257 q250 q258
                                                 have q260 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q62 q66) q259
                                                 have q261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 5⟩) (⟨0, 5, 5⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q190) rfl
                                                 have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 5⟩) (⟨5, 0, 5⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q72) rfl
                                                 have q263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 600, 0⟩) (⟨5, 0, 5⟩) (⟨0, 500, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q246) (@Eq.refl Bool true)
                                                 let q264 := RankCircuits.Cash.Proof.leaf ⟨5, 0, 5⟩ q72
                                                 let q265 := RankCircuits.Cash.Proof.leaf ⟨0, 500, 0⟩ q246
                                                 have q266 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q262 q263 (@RankCircuits.Cash.Proof.aj ℝ q4 q264 q265)
                                                 let q267 := RankCircuits.Cash.Proof.leaf ⟨0, 5, 5⟩ q190
                                                 have q268 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q264 q265) q267
                                                 have q269 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q266 q261 q268
                                                 have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 5⟩) (⟨5, 0, 5⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q28) rfl
                                                 have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨600, 0, 0⟩) (⟨5, 0, 5⟩) (⟨500, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q133) (@Eq.refl Bool true)
                                                 have q272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 5⟩) (⟨0, 5, 5⟩) q92 rfl
                                                 let q273 := RankCircuits.Cash.Proof.leaf ⟨500, 0, 0⟩ q133
                                                 have q274 := @RankCircuits.Cash.Proof.aj ℝ q4 q273 (RankCircuits.Cash.Proof.leaf ⟨0, 5, 5⟩ (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps))
                                                 have q275 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q271 q272 q274
                                                 let q276 := RankCircuits.Cash.Proof.leaf ⟨5, 0, 5⟩ q28
                                                 have q277 := @RankCircuits.Cash.Proof.aj ℝ q4 q276 (RankCircuits.Cash.Proof.node q273 (RankCircuits.Cash.Proof.leaf ⟨0, 5, 5⟩ (RankCircuits.Cash.Proof.pre
                                                   (log 2) 1 RankCircuits.Cash.Proof.eps)))
                                                 have q278 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q270 q275 q277
                                                 have q279 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q269 q278 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                 have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q75 rfl
                                                 have q281 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q280
                                                 have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q75 rfl
                                                 have q283 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q281 q282
                                                 have q284 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 1 2) q283
                                                 have q285 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                 have q286 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (log 2)) (RankCircuits.Cash.Proof.normNeg _ _ _ q284 q285)
                                                   (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                 have q287 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q286 log2
                                                 have q288 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                                                 have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q75 rfl
                                                 have q290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q92 rfl
                                                 have q291 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q289 q290 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                 have q292 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q287 q288 q291
                                                 have q293 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q64 (@RankCircuits.Cash.Proof.azr ℝ q4 q36)
                                                 have q294 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q39 q22 q293
                                                 have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q35) rfl
                                                 have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL T.q _ _ _ 1 q77) rfl
                                                 have q297 := @RankCircuits.Cash.Proof.aj ℝ q4 q115 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q133)
                                                 have q298 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q295 q296 q297
                                                 have q299 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q294 q292 q298
                                                 have q300 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50, 0, 0⟩) rfl
                                                 have q301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q35) rfl
                                                 have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨50, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q133) rfl
                                                 let q303 := RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ q35
                                                 have q304 := @RankCircuits.Cash.Proof.aj ℝ q4 q303 (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ q133)
                                                 have q305 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q301 q302 q304
                                                 have q306 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q299 q300 q305
                                                 let q307 := RankCircuits.Cash.Proof.node q265 q303
                                                 have q308 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q265 q303) (@RankCircuits.Cash.Proof.aj ℝ q4 q264 q307)
                                                 let q309 := RankCircuits.Cash.Proof.node q264 q307
                                                 have q310 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q308 (@RankCircuits.Cash.Proof.aj ℝ q4 q309 q267)
                                                 have q311 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q133 (⟨500, 0, 0⟩) (⟨100, 0, 0⟩) (⟨600, 0, 0⟩) rfl
                                                 have q312 := @RankCircuits.Cash.Proof.aj ℝ q4 q253 (RankCircuits.Cash.Proof.leaf ⟨0, 5, 5⟩ (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps))
                                                 have q313 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q311 q312
                                                 let q314 := RankCircuits.Cash.Proof.node q253 (RankCircuits.Cash.Proof.leaf ⟨0, 5, 5⟩ (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps))
                                                 have q315 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q313 (@RankCircuits.Cash.Proof.aj ℝ q4 q276 q314)
                                                 let q316 := RankCircuits.Cash.Proof.node q276 q314
                                                 have q317 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q309 q267) q316
                                                 have q318 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q310 q315 q317
                                                 have q319 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q260 q279) q306 q318
                                                 let q320 := RankCircuits.Cash.Proof.leaf ⟨0, 49000000, 0⟩ q184
                                                 let q321 := RankCircuits.Cash.Proof.node q320 q265
                                                 have q322 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q320 q265) (@RankCircuits.Cash.Proof.aj ℝ q4 q321 q303)
                                                 let q323 := RankCircuits.Cash.Proof.node q321 q303
                                                 have q324 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q322 (@RankCircuits.Cash.Proof.aj ℝ q4 q264 q323)
                                                 let q325 := RankCircuits.Cash.Proof.leaf ⟨49000000, 0, 0⟩ q147
                                                 let q326 := RankCircuits.Cash.Proof.node q264 q323
                                                 let q327 := RankCircuits.Cash.Proof.node q325 q267
                                                 have q328 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q324 (@RankCircuits.Cash.Proof.aj ℝ q4 q325 q267) (@RankCircuits.Cash.Proof.aj ℝ q4 q326 q327)
                                                 have q329 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q326 q327) q316
                                                 have q330 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q328 q329
                                                 have q331 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q241 q319 q330
                                                 have q332 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q72 (⟨1, 0, 5⟩) (⟨5, 0, 5⟩) (⟨1, 0, 0⟩) rfl
                                                 have q333 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 11⟩ RankCircuits.Cash.Proof.eps) q248
                                                 let q334 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 11⟩ RankCircuits.Cash.Proof.eps) q248
                                                 have q335 := @RankCircuits.Cash.Proof.left1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 11⟩ RankCircuits.Cash.Proof.eps) q88 q264 q248 q334 q332 q333
                                                 have q336 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q184 (⟨49000000, 0, 0⟩) (⟨0, 49000000, 0⟩) rfl
                                                 have q337 := @RankCircuits.Cash.Proof.right0 ℝ _ q320 q265 q212 RankCircuits.Cash.Proof.z q265 q336 (@RankCircuits.Cash.Proof.azl ℝ q4 q265)
                                                 have q338 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q35 (⟨49, 0, 0⟩) (⟨0, 50, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 let q339 := RankCircuits.Cash.Proof.node q265 q115
                                                 have q340 := @RankCircuits.Cash.Proof.both ℝ _ q212 q43 q321 q303 q265 q115 q339 q337 q338 (@RankCircuits.Cash.Proof.aj ℝ q4 q265 q115)
                                                 have q341 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q335 q340 (@RankCircuits.Cash.Proof.aj ℝ q4 q334 q339)
                                                 have q342 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q147 (⟨0, 49000000, 0⟩) (⟨49000000, 0, 0⟩) rfl
                                                 have q343 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q190 (⟨5, 0, 5⟩) (⟨0, 5, 5⟩) rfl
                                                 have q344 := @RankCircuits.Cash.Proof.both ℝ _ q209 q196 q325 q267 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q342 q343 q17
                                                 have q345 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.node q334 q339)
                                                 have q346 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q341 q344 q345
                                                 have q347 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q28 (⟨0, 11, 5⟩) (⟨5, 0, 5⟩) (⟨0, 1, 0⟩) rfl
                                                 have q348 := @RankCircuits.Cash.Proof.left1 ℝ _ q168 q227 q276 q140 q175 q347 (@RankCircuits.Cash.Proof.aj ℝ q4 q168 q140)
                                                 have q349 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q133 (⟨0, 1000600, 0⟩) (⟨600, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                                 have q350 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 5⟩) (⟨0, 5, 5⟩) rfl
                                                 have q351 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨5, 0, 5⟩ (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps)) q157 (RankCircuits.Cash.Proof.leaf
                                                   ⟨0, 5, 5⟩ (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q157 q350 (@RankCircuits.Cash.Proof.azl ℝ q4 q157)
                                                 have q352 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q349 q351 (@RankCircuits.Cash.Proof.aj ℝ q4 q158 q157)
                                                 let q353 := RankCircuits.Cash.Proof.node q158 q157
                                                 have q354 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q348 q352 (@RankCircuits.Cash.Proof.aj ℝ q4 q175 q353)
                                                 have q355 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q346 q354 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                 have q357 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q10 _ _ _ 1 q145) rfl
                                                 have q358 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 600, 0⟩) (⟨0, 600, 0⟩) (RankCircuits.Cash.Proof.preB T.q _ _ _ 1 1 q77) rfl
                                                 have q359 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL T.q _ _ _ 1 q77) rfl
                                                 let q360 := RankCircuits.Cash.Proof.leaf ⟨0, 600, 0⟩ q156
                                                 let q361 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q133
                                                 have q362 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q358 q359 (@RankCircuits.Cash.Proof.ajs ℝ q4 q360 q361)
                                                 have q363 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q148) (RankCircuits.Cash.Proof.node q361 q360)
                                                 have q364 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q357 q362 q363
                                                 have q366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q148) (@Eq.refl Bool true)
                                                 have q367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q133) rfl
                                                 have q368 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 600, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 600000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q156) (@Eq.refl Bool true)
                                                 let q369 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q133
                                                 let q370 := RankCircuits.Cash.Proof.leaf ⟨0, 600000000, 0⟩ q156
                                                 have q371 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q367 q368 (@RankCircuits.Cash.Proof.aj ℝ q4 q369 q370)
                                                 let q372 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q148
                                                 let q373 := RankCircuits.Cash.Proof.node q369 q370
                                                 have q374 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q366 q371 (@RankCircuits.Cash.Proof.aj ℝ q4 q372 q373)
                                                 have q376 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 11⟩) (⟨0, 1, 11⟩) q75 rfl
                                                 have q377 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 11⟩) (⟨1, 0, 11⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q56) rfl
                                                 let q378 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 11⟩ q56
                                                 have q379 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 11⟩ RankCircuits.Cash.Proof.eps) q378
                                                 have q380 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q376 q377 q379
                                                 have q381 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q62 q66) q380
                                                 let q382 := RankCircuits.Cash.Proof.node q378 q372
                                                 have q383 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q378 q372) (@RankCircuits.Cash.Proof.aj ℝ q4 q382 q373)
                                                 let q384 := RankCircuits.Cash.Proof.node q382 q373
                                                 have q385 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 11⟩ RankCircuits.Cash.Proof.eps) q384
                                                 have q386 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q383 q385
                                                 have q388 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨500, 0, 0⟩) (⟨1, 0, 0⟩) (⟨500, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q35) rfl
                                                 have q389 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 500) (@RankCircuits.Cash.Proof.normAtom ℝ q4 T.q) q388
                                                 have q390 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q35 (⟨500, 0, 0⟩) (⟨0, 500, 0⟩) rfl
                                                 have q391 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 500, 0⟩ q35)
                                                 have q392 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q389 q390) q391
                                                 have q393 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 500, 0⟩) (⟨1, 0, 0⟩) (⟨0, 500, 0⟩) (RankCircuits.Cash.Proof.preL T.q _ _ _ 1 q77) rfl
                                                 have q394 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                                   ⟨0, 500, 0⟩ q133)
                                                 have q395 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q131 q393 q394
                                                 have q396 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q392 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (log 2)) q395
                                                 have q397 := RankCircuits.Cash.Proof.preL (log 2) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q52)
                                                 have q398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 500, 0⟩) (⟨1, 0, 0⟩) (⟨0, 500, 0⟩) (RankCircuits.Cash.Proof.preL T.q _ _ _ 1 q397) (@Eq.refl Bool true)
                                                 have q399 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q397 rfl
                                                 let q400 := RankCircuits.Cash.Proof.leaf ⟨0, 500, 0⟩ q243
                                                 let q401 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71
                                                 have q402 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q398 q399 (@RankCircuits.Cash.Proof.ajs ℝ q4 q400 q401)
                                                 have q403 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q396 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (T.h⁻¹)) q402
                                                 have q404 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ _) q403
                                                 have q405 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q404 q13 (@RankCircuits.Cash.Proof.left0 ℝ _ q401 q400 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q401 _)
                                                   (@RankCircuits.Cash.Proof.aj ℝ _ _ q400))
                                                 let q406 : ℝ := Int.cast q7
                                                 have q407 := @And.left (q406 ≤ q6) (q6 < q406 + 1) (RankCircuits.Cash.Rules.realFloor q6)
                                                 have q408 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q405 q407
                                                 have q409 := @RankCircuits.Cash.Proof.preL ℝ _ T.q RankCircuits.Cash.Proof.eps q71 q71 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q71)
                                                 have q410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q409 (@Eq.refl Bool true)
                                                 have q411 := @RankCircuits.Cash.Proof.preL ℝ _ T.q RankCircuits.Cash.Proof.eps q11 q11 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q11)
                                                 have q412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q411 (@Eq.refl Bool true)
                                                 let q413 := RankCircuits.Cash.Proof.pre T.q 1 q11
                                                 let q414 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q413
                                                 let q415 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q243
                                                 have q416 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q412 q410 (@RankCircuits.Cash.Proof.ajs ℝ q4 q414 q415)
                                                 have q417 := RankCircuits.Cash.Proof.preB T.q _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q71)
                                                 have q418 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 500, 0⟩) (⟨0, 500, 0⟩) q417 (@Eq.refl Bool true)
                                                 let q419 := RankCircuits.Cash.Proof.node q415 q414
                                                 let q420 := RankCircuits.Cash.Proof.pre T.q 2 q71
                                                 let q421 := RankCircuits.Cash.Proof.leaf ⟨0, 500, 0⟩ q420
                                                 have q422 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q416 q418 (@RankCircuits.Cash.Proof.ajs ℝ q4 q419 q421)
                                                 have q423 := @RankCircuits.Cash.Proof.preL ℝ _ T.h RankCircuits.Cash.Proof.eps q243 q243 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q243)
                                                 have q424 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 500, 0⟩) (⟨500, 0, 0⟩) q423 (@Eq.refl Bool true)
                                                 have q425 := RankCircuits.Cash.Proof.preL T.h _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q11)
                                                 have q426 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q425 (@Eq.refl Bool true)
                                                 have q427 := RankCircuits.Cash.Proof.preL T.h _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q71)
                                                 have q428 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q427 (@Eq.refl Bool true)
                                                 let q429 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                                                 let q430 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q72
                                                 have q431 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q426 q428 (@RankCircuits.Cash.Proof.ajs ℝ q4 q429 q430)
                                                 let q432 := RankCircuits.Cash.Proof.node q430 q429
                                                 let q433 := RankCircuits.Cash.Proof.leaf ⟨500, 0, 0⟩ q246
                                                 have q434 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q431 q424 (@RankCircuits.Cash.Proof.aj ℝ q4 q432 q433)
                                                 have q435 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q422 q434 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                 have q436 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q39 q408 q435
                                                 have q437 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q8) (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                 have q438 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q439 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q243 (⟨0, 500, 0⟩) (⟨500, 0, 0⟩) rfl
                                                 let q440 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q71
                                                 let q441 := RankCircuits.Cash.Proof.leaf ⟨500, 0, 0⟩ q243
                                                 have q442 := @RankCircuits.Cash.Proof.both ℝ _ q401 q400 q440 q441 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q438 q439 q17
                                                 let q443 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                 let q444 := RankCircuits.Cash.Proof.node q443 q440
                                                 have q445 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q443 q440) (@RankCircuits.Cash.Proof.aj ℝ q4 q444 q441)
                                                 have q446 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q444 q441)
                                                 have q447 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q445 q446
                                                 have q448 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q437 (RankCircuits.Cash.Proof.normNeg _ _ _ q404 q442) q447
                                                 have q449 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q448 (And.right (RankCircuits.Cash.Rules.realFloor q6))
                                                 have q450 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q35) rfl
                                                 have q451 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨500, 0, 0⟩) (⟨500, 0, 0⟩) q417 rfl
                                                 have q452 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q411 rfl
                                                 have q453 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q409 rfl
                                                 let q454 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q413
                                                 let q455 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q243
                                                 have q456 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q452 q453 (@RankCircuits.Cash.Proof.ajs ℝ q4 q454 q455)
                                                 let q457 := RankCircuits.Cash.Proof.node q455 q454
                                                 let q458 := RankCircuits.Cash.Proof.leaf ⟨500, 0, 0⟩ q420
                                                 have q459 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q456 q451 (@RankCircuits.Cash.Proof.ajs ℝ q4 q457 q458)
                                                 have q460 := @RankCircuits.Cash.Proof.aj ℝ q4 q36 (RankCircuits.Cash.Proof.node q458 q457)
                                                 have q461 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q450 q459 q460
                                                 have q462 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q294 q449 q461
                                                 have q463 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q420 (⟨0, 500, 0⟩) (⟨500, 0, 0⟩) rfl
                                                 have q464 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q243 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q465 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q413 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q466 := @RankCircuits.Cash.Proof.both ℝ _ q415 q414 q455 q454 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q464 q465 q17
                                                 have q467 := @RankCircuits.Cash.Proof.both ℝ _ q421 q419 q458 q457 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q463 q466 q17
                                                 let q468 := RankCircuits.Cash.Proof.node q433 q36
                                                 have q469 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q433 q36) (@RankCircuits.Cash.Proof.aj ℝ q4 q432 q468)
                                                 have q470 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.node q432 q468)
                                                 have q471 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q469 q467 q470
                                                 have q472 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q436 q462 q471
                                                 have q473 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 11⟩ RankCircuits.Cash.Proof.eps) q430
                                                 let q474 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 11⟩ RankCircuits.Cash.Proof.eps) q430
                                                 have q475 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q473 (@RankCircuits.Cash.Proof.aj ℝ q4 q474 q429)
                                                 let q476 := RankCircuits.Cash.Proof.node q474 q429
                                                 have q477 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q475 (@RankCircuits.Cash.Proof.aj ℝ q4 q476 q468)
                                                 have q478 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q476 q468) q384
                                                 have q479 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q477 q478
                                                 have q481 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 11⟩) (⟨0, 1, 11⟩) rfl
                                                 have q482 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q483 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 11⟩ RankCircuits.Cash.Proof.eps) q248 (RankCircuits.Cash.Proof.leaf
                                                   ⟨0, 1, 11⟩ RankCircuits.Cash.Proof.eps) q430 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q481 q482 q17
                                                 have q484 := @RankCircuits.Cash.Proof.right0 ℝ _ q474 q429 q334 RankCircuits.Cash.Proof.z q429 q483 (@RankCircuits.Cash.Proof.azl ℝ q4 q429)
                                                 have q485 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q246 (⟨0, 500, 0⟩) (⟨500, 0, 0⟩) rfl
                                                 have q486 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q487 := @RankCircuits.Cash.Proof.both ℝ _ q265 q115 q433 q36 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q485 q486 q17
                                                 have q488 := @RankCircuits.Cash.Proof.both ℝ _ q334 q339 q476 q468 q429 RankCircuits.Cash.Proof.z q429 q484 q487 (@RankCircuits.Cash.Proof.azr ℝ q4 q429)
                                                 have q489 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q56 (⟨0, 1, 11⟩) (⟨1, 0, 11⟩) rfl
                                                 have q490 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q148 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                                 have q491 := @RankCircuits.Cash.Proof.both ℝ _ q94 q149 q378 q372 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q489 q490 q17
                                                 have q492 := @RankCircuits.Cash.Proof.left0 ℝ _ q168 q140 q382 RankCircuits.Cash.Proof.z q140 q491 (@RankCircuits.Cash.Proof.azl ℝ q4 q140)
                                                 have q493 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q133 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                                 have q494 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q156 (⟨600000000, 0, 0⟩) (⟨0, 600000000, 0⟩) rfl
                                                 have q495 := @RankCircuits.Cash.Proof.both ℝ _ q158 q157 q369 q370 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q493 q494 q17
                                                 have q496 := @RankCircuits.Cash.Proof.both ℝ _ q175 q353 q382 q373 q140 RankCircuits.Cash.Proof.z q140 q492 q495 (@RankCircuits.Cash.Proof.azr ℝ q4 q140)
                                                 have q497 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q488 q496 (@RankCircuits.Cash.Proof.aj ℝ q4 q429 q140)
                                                 have q500 := fun (q1 : ¬(1 - 600 * T.q) * log 2 ≤ Nat.cast (n T) * T.h) => have q143 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q142
                                                   (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q167 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q125 q143 q166 :);
                                                   have q180 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q100 q167 q179 :);
                                                   have q233 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q180 q217 q232 :);
                                                   have q356 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q233 q331 q355 :);
                                                   have q365 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q294 q143 q364 :);
                                                   have q375 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q365 q120 q374 :);
                                                   have q387 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q381 q375 q386 :);
                                                   have q480 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q387 q472 q479 :);
                                                   have q498 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q356 q480 q497 :);
                                                   have q499 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q32 q498 (@RankCircuits.Cash.Proof.both ℝ _ _ q29 q429 q140 _ _ _
                                                   (@RankCircuits.Cash.Proof.cLeaf ℝ _ q27 _ _ (@Eq.refl Bool true)) q139 q17) :); (RankCircuits.Cash.Proof.hfalse q499 :)
                                                 exact Classical.byContradiction q500)

lemma left (i : T.Bin) : 1+32*T.q ≤ T.c i :=
  le_trans (by (set_option backward.isDefEq.respectTransparency false in
                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                let q3 := 32 * T.q + Nat.cast i.val * step T
                let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                have q5 := And.left (@RankCircuits.Cash.Rules.fin_bound ℝ q4 (n T) i)
                have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast i.val)
                have q7 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                have q8 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q7
                have q9 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast i.val) 1 RankCircuits.Cash.Proof.eps))
                have q10 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ q6 q8 q9
                have q11 := @RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.ge _ _ _ q10 q5
                have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                have q13 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                have q14 := @RankCircuits.Cash.Proof.normPowOne _ q4 _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 10)
                have q15 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                have q16 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q15 rfl
                have q17 := @RankCircuits.Cash.Proof.powDouble _ q4 _ _ _ _ q14 q16
                have q18 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q15 rfl
                have q19 := @RankCircuits.Cash.Proof.powSucc _ q4 _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normNat ℝ q4 10) q18
                have q20 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q15 rfl
                have q21 := @RankCircuits.Cash.Proof.powDouble _ q4 _ _ _ _ q19 q20
                have q22 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q15 rfl
                have q23 := @RankCircuits.Cash.Proof.invConst _ q4 _ _ _ q21 q22
                have q24 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q15 rfl
                have q25 := @RankCircuits.Cash.Proof.normMul _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q23 q24
                let q26 := RankCircuits.Cash.Proof.pre T.q (nat_lit 1) RankCircuits.Cash.Proof.eps
                have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q28 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 T.q) q27
                have q29 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
                have q30 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ (Eq.trans q13 q25) q28 q29
                have q31 := And.right (And.right (And.right (And.right (tiny g))))
                have q32 := @RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.ge _ _ _ q30 q31
                have q33 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
                have q34 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                have q35 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q26) rfl
                have q36 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q26)
                have q37 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q34 q35 q36
                have q38 := @RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q32 q33 q37
                have q39 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q7
                let q40 := RankCircuits.Cash.Proof.pre T.h (nat_lit 1) RankCircuits.Cash.Proof.eps
                have q41 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q40)
                have q42 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 T.h) q39 q41
                have q43 := @RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.gt _ _ _ q42 (And.left (tiny g))
                have q44 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000100, 0, 0⟩) rfl
                have q45 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1000100, 0, 0⟩) (⟨1000100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q40) rfl
                have q46 := @RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q43 q44 q45
                have q47 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1000100, 0, 0⟩ q40)
                have q48 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1000100, 0, 0⟩ q40))
                  (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q26)
                have q49 := @RankCircuits.Cash.Proof.left0 _ q4 _ _ _ _ _ q47 q48
                have q50 := @RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q38 q46 q49
                have q51 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q52 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 T.h) q51
                have q53 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
                have q54 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 T.q) q52 q53
                have q55 := @RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.ge _ _ _ q54 (And.left (And.right (tiny g)))
                have q56 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨1000100, 0, 0⟩) (⟨0, 1000100, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q40) rfl
                have q57 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1000100, 0, 0⟩) (⟨1000100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q26) rfl
                have q58 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1000100, 0⟩ q40) (RankCircuits.Cash.Proof.leaf ⟨1000100, 0, 0⟩ q26)
                have q59 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q56 q57 q58
                have q60 := @RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q55 q44 q59
                have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q40 (⟨1000100, 0, 0⟩) (⟨0, 1000100, 0⟩) rfl
                have q62 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                have q63 := @RankCircuits.Cash.Proof.left1 _ q4 _ _ _ _ _ q61 q62
                have q64 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q26 (⟨0, 1000000, 0⟩) (⟨1000100, 0, 0⟩) (⟨100, 0, 0⟩) rfl
                have q65 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ q26)
                have q66 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q63 q64 q65
                have q67 := @RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q50 q60 q66
                have q68 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q40) rfl
                have q69 := @RankCircuits.Cash.Proof.preL _ q4 T.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q40)
                have q70 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) q69 rfl
                have q71 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q40) (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ (RankCircuits.Cash.Proof.pre T.q 1 q40))
                have q72 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q68 q70 q71
                have q73 := @RankCircuits.Cash.Proof.hmul _ q4 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q67 q43 q72
                have q74 := @RankCircuits.Cash.Proof.preL _ q4 (Nat.cast i.val) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q40)
                have q75 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
                have q76 := @RankCircuits.Cash.Proof.preR _ q4 T.q _ _ _ 1 q74
                have q77 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) q76 (@Eq.refl Bool true)
                let q78 := RankCircuits.Cash.Proof.pre (Nat.cast i.val) (nat_lit 1) q40
                let q79 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q78
                let q80 := RankCircuits.Cash.Proof.pre T.q (nat_lit 1) q78
                let q81 := RankCircuits.Cash.Proof.leaf { p := nat_lit 100, n := nat_lit 0, d := nat_lit 0 } q80
                have q82 := @RankCircuits.Cash.Proof.mulR _ q4 _ _ _ _ _ _ q75 q77 (@RankCircuits.Cash.Proof.aj ℝ q4 q79 q81)
                have q83 := @RankCircuits.Cash.Proof.hmul _ q4 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q11 q73 q82
                have q84 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q26) rfl
                have q85 := @RankCircuits.Cash.Proof.normMul _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 32) (@RankCircuits.Cash.Proof.normAtom ℝ q4 T.q) q84
                let q86 := RankCircuits.Cash.Proof.leaf { p := nat_lit 32, n := nat_lit 0, d := nat_lit 0 } q26
                have q87 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q86
                have q88 := @RankCircuits.Cash.Proof.normAdd _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q85 q87
                have q89 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q26) rfl
                have q90 := @RankCircuits.Cash.Proof.normMul _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 100) (@RankCircuits.Cash.Proof.normAtom ℝ q4 T.q) q89
                have q91 := @RankCircuits.Cash.Proof.normAdd _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q90 q65
                have q92 := @RankCircuits.Cash.Proof.normMul _ q4 _ _ _ _ _ q91 (@RankCircuits.Cash.Proof.normAtom ℝ q4 T.h) q72
                have q93 := @RankCircuits.Cash.Proof.normMul _ q4 _ _ _ _ _ q6 q92 q82
                let q94 := RankCircuits.Cash.Proof.node q81 q86
                have q95 := @RankCircuits.Cash.Proof.right1 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q86 q81) (@RankCircuits.Cash.Proof.aj ℝ q4 q79 q94)
                have q96 := @RankCircuits.Cash.Proof.normAdd _ q4 _ _ _ _ _ q85 q93 q95
                have q97 := @RankCircuits.Cash.Proof.ajs ℝ q4 q79 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                have q98 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q79) q94
                have q99 := @RankCircuits.Cash.Proof.left0 _ q4 _ _ _ _ _ q97 q98
                have q100 := @RankCircuits.Cash.Proof.normAdd _ q4 q3 _ _ _ _ q96 (@RankCircuits.Cash.Proof.normOne ℝ q4) q99
                have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q102 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                let q103 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q78
                have q104 := @RankCircuits.Cash.Proof.both ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q79 (RankCircuits.Cash.Proof.leaf
                  ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q103 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q101 q102 q7
                have q105 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q80 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
                have q106 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q26 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                let q107 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 100, d := nat_lit 0 } q80
                let q108 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q26
                have q109 := @RankCircuits.Cash.Proof.both ℝ q4 q81 q86 q107 q108 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q105 q106 q7
                have q110 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q104 q109 q7
                have q111 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ q100 q110
                have q112 := @RankCircuits.Cash.Proof.right0 ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q103 (RankCircuits.Cash.Proof.leaf
                  ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q103 q101 (@RankCircuits.Cash.Proof.azl ℝ q4 q103)
                have q113 := @RankCircuits.Cash.Proof.right1 ℝ q4 q107 q108 q86 RankCircuits.Cash.Proof.z q107 q106 (@RankCircuits.Cash.Proof.azr ℝ q4 q107)
                let q114 := RankCircuits.Cash.Proof.node q103 q107
                have q115 := @RankCircuits.Cash.Proof.both ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q86 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                  ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q103) (RankCircuits.Cash.Proof.node q107 q108) q103 q107 q114 q112 q113 (@RankCircuits.Cash.Proof.aj ℝ q4 q103 q107)
                have q116 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ q88 q111 q115
                have q118 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q102 q105 q7
                have q120 := fun (q1 : ¬1 + 32 * T.q ≤ q3 + 1) => have q117 := (@RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.gt _ _ _ q116 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                  have q119 := (@RankCircuits.Cash.Proof.hadd ℝ q4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node q79 q81) q114 RankCircuits.Cash.Proof.z q83 q117 q118 :);
                  (@RankCircuits.Cash.Proof.hfalse _ q4 q119 :)
                exact Classical.byContradiction q120)) (add_one_le_exp _)

set_option maxHeartbeats 4000000 in
lemma right (i : T.Bin) : T.c i ≤ 2-32*T.q := by
  have k : 32*T.q + i.val*T.step + 32*T.q ≤ log 2 := by
    have d : i.val*T.h ≤ (1-500*T.q)*log 2 := by
      have j := i.isLt
      change i.val < ⌊(1-500*T.q)*log 2/T.h⌋₊ at j
      (set_option backward.isDefEq.respectTransparency false in
       let q2 : ℝ := Nat.cast i.val
       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 498)
       have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q5 := (1 - 500 * T.q) * log 2
       let q7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       let q8 := RankCircuits.Cash.Proof.pre T.h 1 RankCircuits.Cash.Proof.eps
       have q9 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q10 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 T.h) q9
       let q11 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8
       have q12 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q10 (@RankCircuits.Cash.Proof.azl ℝ q7 q11)
       have q14 := fun (q6 : T.h = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q12 q6
       let q16 := RankCircuits.Cash.Proof.pre T.h⁻¹ 1 RankCircuits.Cash.Proof.eps
       have q17 := RankCircuits.Cash.Proof.preL T.h _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q16)
       have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
       have q19 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 T.h) (@RankCircuits.Cash.Proof.normAtom ℝ q7 (T.h⁻¹)) q18
       let q20 := RankCircuits.Cash.Proof.pre T.h 1 q16
       have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q7) (RankCircuits.Cash.Proof.normNeg _ _ _ q19 q21) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q24 := fun (q15 : T.h * T.h⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q22 q15
       have q25 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q7 T.h)
       have q26 := Or.imp q14 q24 (And.right (And.right (And.right q25)))
       have q28 := @RankCircuits.Cash.Proof.azl ℝ q7 RankCircuits.Cash.Proof.z
       have q29 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q28
       have q30 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
       have q31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 T.h) q29 q30
       have q32 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q31 (And.left (tiny g))
       have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q35 := fun (q27 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q11) => have q34 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q27 q32 q33 :); (RankCircuits.Cash.Proof.hfalse q34 :)
       let q36 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
       have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q36) rfl
       have q38 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q20 RankCircuits.Cash.Proof.eps q20 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q20)
       have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q38 (@Eq.refl Bool true)
       let q40 := RankCircuits.Cash.Proof.pre q2 1 q20
       have q41 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
       have q42 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q37 q39 q41
       have q43 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q26 q35) q42
       have q44 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
       have q45 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
       have q46 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q7 10)
       have q47 := @RankCircuits.Cash.Proof.epsL ℝ q7 RankCircuits.Cash.Proof.eps
       have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q47 rfl
       have q49 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q46 q48
       have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q47 rfl
       have q51 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q49 (@RankCircuits.Cash.Proof.normNat ℝ q7 10) q50
       have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q47 rfl
       have q53 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q51 q52
       have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q47 rfl
       have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q47 rfl
       have q56 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q7) (RankCircuits.Cash.Proof.invConst _ _ _ q53 q54) q55
       let q57 := RankCircuits.Cash.Proof.pre T.q 1 RankCircuits.Cash.Proof.eps
       have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q59 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 T.q) q58
       have q60 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q57)
       have q61 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q45 q56) q59 q60
       have q62 := And.right (And.right (And.right (And.right (tiny g))))
       have q63 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q61 q62
       have q64 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1000000, 0, 0⟩) rfl
       have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
       have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q57) rfl
       let q67 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q57
       have q68 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q67
       have q69 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q65 q66 q68
       have q70 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q63 q64 q69
       have q71 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q8)
       have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
       have q73 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q7 T.h) q72
       have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨500, 0, 0⟩) (⟨1, 0, 0⟩) (⟨500, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q57) rfl
       have q75 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q7 500) (@RankCircuits.Cash.Proof.normAtom ℝ q7 T.q) q74
       have q76 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q57 (⟨500, 0, 0⟩) (⟨0, 500, 0⟩) rfl
       have q77 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 500, 0⟩ q57)
       have q78 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q7) (RankCircuits.Cash.Proof.normNeg _ _ _ q75 q76) q77
       have q79 := @RankCircuits.Cash.Proof.epsL ℝ q7 (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps)
       have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
       have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 500, 0⟩) (⟨1, 0, 0⟩) (⟨0, 500, 0⟩) (RankCircuits.Cash.Proof.preL T.q _ _ _ 1 q79) rfl
       have q82 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 500, 0⟩ (RankCircuits.Cash.Proof.pre T.q 1
         (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps)))
       have q83 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q80 q81 q82
       have q84 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q78 (@RankCircuits.Cash.Proof.normAtom ℝ q7 (log 2)) q83
       have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre T.q 1 (RankCircuits.Cash.Proof.pre (log 2) 1 RankCircuits.Cash.Proof.eps)) (⟨0, 500, 0⟩) (⟨500, 0, 0⟩) rfl
       have q87 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q85 q86 q28
       have q88 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q73 (RankCircuits.Cash.Proof.normNeg _ _ _ q84 q87) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have q92 := fun (q90 : 0 < T.h⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (T.h⁻¹))
         (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q28) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q90
       have q95 := fun (q93 : T.h ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q12 q93
       have q98 := fun (q96 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q11) => have q97 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q96 q32 q33 :); (RankCircuits.Cash.Proof.hfalse q97 :)
       have q99 := Or.resolve_right (Or.imp q92 q95 (And.left (And.right q25))) q98
       have q100 := RankCircuits.Cash.Proof.preL (log 2) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q16)
       have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨500, 0, 0⟩) (⟨1, 0, 0⟩) (⟨500, 0, 0⟩) (RankCircuits.Cash.Proof.preL T.q _ _ _ 1 q100) (@Eq.refl Bool true)
       have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q17) (@Eq.refl Bool true)
       let q103 := RankCircuits.Cash.Proof.pre (log 2) 1 q16
       let q104 := RankCircuits.Cash.Proof.pre T.q 1 q103
       let q105 := RankCircuits.Cash.Proof.leaf ⟨500, 0, 0⟩ q104
       let q106 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q40
       have q107 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q101 q102 (@RankCircuits.Cash.Proof.ajs ℝ q7 q105 q106)
       have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q100 rfl
       let q109 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q103
       have q110 := @RankCircuits.Cash.Proof.ajs ℝ q7 q109 (RankCircuits.Cash.Proof.node q106 q105)
       have q111 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q108 q107 q110
       have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 rfl
       have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 500, 0⟩) (⟨1, 0, 0⟩) (⟨0, 500, 0⟩) (RankCircuits.Cash.Proof.preL T.q _ _ _ 1 q100) rfl
       let q116 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q103
       let q117 := RankCircuits.Cash.Proof.leaf ⟨0, 500, 0⟩ q104
       have q118 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q114 q115 (@RankCircuits.Cash.Proof.ajs ℝ q7 q116 q117)
       have q119 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q84 (@RankCircuits.Cash.Proof.normAtom ℝ q7 (T.h⁻¹)) q118
       have q120 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q7 q5 T.h) q119
       let q121 := q5 / T.h
       let q122 := ⌊q121⌋
       let q123 : ℝ := Int.cast q122
       let q124 := RankCircuits.Cash.Proof.pre q123 1 RankCircuits.Cash.Proof.eps
       have q125 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q124 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q126 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q123) q125
       let q127 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q124
       have q128 := @RankCircuits.Cash.Proof.aj ℝ q7 q117 (RankCircuits.Cash.Proof.node q127 q116)
       have q129 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q116 q127) q128
       have q130 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q120 q126 q129
       let q131 : ℝ := Int.cast q122
       have q132 := @And.left (q131 ≤ q121) (q121 < q131 + 1) (RankCircuits.Cash.Rules.realFloor q121)
       have q133 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q130 q132
       have q134 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q104 (⟨500, 0, 0⟩) (⟨0, 500, 0⟩) rfl
       let q135 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q106
       have q136 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q134 (@RankCircuits.Cash.Proof.azr ℝ q7 q135)
       have q137 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q138 := @RankCircuits.Cash.Proof.left0 ℝ _ q109 q67 q116 RankCircuits.Cash.Proof.z q67 q137 (@RankCircuits.Cash.Proof.azl ℝ q7 q67)
       have q139 := @RankCircuits.Cash.Proof.right1 ℝ _ q127 q116 (RankCircuits.Cash.Proof.node q109 q67) q67 (RankCircuits.Cash.Proof.node q127 q67) q138 (@RankCircuits.Cash.Proof.aj ℝ q7 q127 q67)
       have q140 := @RankCircuits.Cash.Proof.aj ℝ q7 q135 (RankCircuits.Cash.Proof.node q127 q67)
       have q141 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q136 q139 q140
       have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB T.h _ _ _ 1 1 q47) rfl
       have q144 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q32 q32 q143
       have q145 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1000000000000, 0, 0⟩) rfl
       let q146 := RankCircuits.Cash.Proof.pre T.h 2 RankCircuits.Cash.Proof.eps
       have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q146) rfl
       have q148 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q144 q145 q147
       have q149 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ q11 _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 T.q) q10 (@RankCircuits.Cash.Proof.aj ℝ _ _ q11)) (And.left
         (And.right (tiny g)))
       have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q57) rfl
       have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q8) rfl
       let q152 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q57
       let q153 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q8
       have q154 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q150 q151 (@RankCircuits.Cash.Proof.aj ℝ q7 q152 q153)
       have q155 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q149 q64 q154
       have q156 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q148 q155 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q157 := @RankCircuits.Cash.Proof.aj ℝ q7 q135 (RankCircuits.Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ q146)
       have q158 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q57 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
       have q159 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q158 (@RankCircuits.Cash.Proof.azl ℝ q7 q153)
       let q160 := RankCircuits.Cash.Proof.node q127 q153
       have q161 := @RankCircuits.Cash.Proof.left1 ℝ _ q127 q67 (RankCircuits.Cash.Proof.node q152 q153) q153 q160 q159 (@RankCircuits.Cash.Proof.aj ℝ q7 q127 q153)
       let q162 := RankCircuits.Cash.Proof.node q135 (RankCircuits.Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ q146)
       have q163 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q157 q161 (@RankCircuits.Cash.Proof.aj ℝ q7 q162 q160)
       let q165 := max q123 0
       have q166 := Eq.trans (@RankCircuits.Cash.Rules.castIntToNat ℝ q7 q122) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q165)
       have q167 := Eq.trans (RankCircuits.Cash.Rules.realNFloor q121) q166
       have q168 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) (@RankCircuits.Cash.Proof.normOne ℝ q7) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q169 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q170 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q171 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q169 q170 q28
       have q172 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node q2 RankCircuits.Cash.Proof.eps) _ _ q168 q171
       let q173 := RankCircuits.Cash.Proof.pre q165 1 RankCircuits.Cash.Proof.eps
       let q174 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q173
       let q175 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q36
       let q176 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q175
       have q177 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q167 q172 (@RankCircuits.Cash.Proof.ajs ℝ q7 q174 q176)
       have q178 := RankCircuits.Cash.Proof.certify _ _ _ _ q177 (@RankCircuits.Cash.Proof.sendGap ℝ _ ℕ _ _ _ (@Eq.refl Bool true) j)
       have q180 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q173 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q181 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q173
       have q182 := @RankCircuits.Cash.Proof.normNeg ℝ _ q165 q174 q181 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q165) q180
       let q183 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q124
       have q184 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q123) q182 (@RankCircuits.Cash.Proof.ajs ℝ q7 q183 q181)
       have q186 := fun (q179 : q165 = q123) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q184 q179
       have q188 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q182 (@RankCircuits.Cash.Proof.azl ℝ q7 q181)
       have q190 := fun (q187 : q165 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q188 q187
       have q191 := And.right (@RankCircuits.Cash.Rules.max_rule ℝ q7 q123 0)
       have q193 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q175 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q175 q169
         (@RankCircuits.Cash.Proof.azl ℝ q7 q175)
       let q194 := RankCircuits.Cash.Proof.node q175 q174
       have q195 := @RankCircuits.Cash.Proof.right0 ℝ _ q176 q174 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q175 q194 q193 (@RankCircuits.Cash.Proof.aj ℝ q7 q175 q174)
       have q196 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q195 (@RankCircuits.Cash.Proof.aj ℝ q7 q194 q67)
       have q197 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q70 q178 q196
       have q198 := And.left (@RankCircuits.Cash.Rules.fin_bound ℝ q7 (n T) i)
       have q199 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
         (@RankCircuits.Cash.Proof.normZero ℝ q7) q28) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q198
       have q200 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q197 q199 (@RankCircuits.Cash.Proof.left0 ℝ _ q194 q67 _ q174 _ (@RankCircuits.Cash.Proof.left0 ℝ _ q175 q174 _ _ q174
         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q36 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q174)) (@RankCircuits.Cash.Proof.aj ℝ _ q174 q67))
       have q201 := @RankCircuits.Cash.Proof.left1 ℝ _ q174 q67 q152 RankCircuits.Cash.Proof.z q174 q158 (@RankCircuits.Cash.Proof.azr ℝ q7 q174)
       have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q8) rfl
       have q203 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q32 q64 q202
       have q204 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
       have q205 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q204 (@RankCircuits.Cash.Proof.azr ℝ q7 q152)
       have q206 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q155 q203 q205
       have q207 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q200 q206 q201
       have q208 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q173 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q210 := fun (q192 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q181) => have q209 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q192 q207 q208 :);
         (RankCircuits.Cash.Proof.hfalse q209 :)
       have q211 := Or.resolve_right (Or.imp q186 q190 (And.right q191)) q210
       have q212 := RankCircuits.Cash.Proof.preL T.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q8)
       have q213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q212 rfl
       have q214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB T.h _ _ _ 1 1 q47) rfl
       have q215 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q213 q214 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q216 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q149 q32 q215
       have q217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q146) rfl
       let q218 := RankCircuits.Cash.Proof.pre T.q 1 q8
       have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q218) rfl
       have q220 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q217 q219 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q221 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q216 q145 q220
       have q222 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q211 q221 (@RankCircuits.Cash.Proof.left0 ℝ _ q181 q183 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q181 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q183))
       let q223 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ q146
       let q224 := RankCircuits.Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ q218
       let q225 := RankCircuits.Cash.Proof.node q223 q224
       have q226 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q180 (@RankCircuits.Cash.Proof.azl ℝ q7 q225)
       have q227 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q226 (@RankCircuits.Cash.Proof.aj ℝ q7 q176 q225)
       have q228 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q176 q225) q183
       have q229 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q227 q228
       have q230 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q178 q222 q229
       have q231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q8) rfl
       have q232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) q212 rfl
       have q233 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q231 q232 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q234 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q70 q32 q233
       have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q218) rfl
       have q236 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q235 q202 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q237 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q234 q64 q236
       let q238 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q8
       have q239 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q218 (⟨1000000000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) rfl
       have q240 := @RankCircuits.Cash.Proof.left1 ℝ _ q223 q224 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ q218) RankCircuits.Cash.Proof.z q223 q239 (@RankCircuits.Cash.Proof.azr ℝ q7 q223)
       have q241 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q240 (@RankCircuits.Cash.Proof.aj ℝ q7 q176 q223)
       let q242 := RankCircuits.Cash.Proof.node q176 q223
       let q243 := RankCircuits.Cash.Proof.node q183 q238
       have q244 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q241 (@RankCircuits.Cash.Proof.aj ℝ q7 q183 q238) (@RankCircuits.Cash.Proof.aj ℝ q7 q242 q243)
       have q245 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q230 q237 q244
       have q246 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q146 (⟨1000000000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) rfl
       have q247 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q106 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q106 q169
         (@RankCircuits.Cash.Proof.azl ℝ q7 q106)
       let q248 := RankCircuits.Cash.Proof.node q106 q175
       have q249 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q175 q135 q106 q248 q247 (@RankCircuits.Cash.Proof.aj ℝ q7 q106 q175)
       have q250 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q249 q246 (@RankCircuits.Cash.Proof.azr ℝ q7 q248)
       have q251 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q124 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q252 := @RankCircuits.Cash.Proof.both ℝ _ q127 q153 q183 q238 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q251 q204 q28
       have q253 := @RankCircuits.Cash.Proof.both ℝ _ q162 q160 q242 q243 q248 RankCircuits.Cash.Proof.z q248 q250 q252 (@RankCircuits.Cash.Proof.azr ℝ q7 q248)
       have q256 := fun (q1 : ¬q2 * T.h ≤ q5) => have q89 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q88 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
         have q112 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q89 q99 q111 :); have q113 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q70 q112
         (@RankCircuits.Cash.Proof.both ℝ _ _ q67 _ q109 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q106 q105 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q106) (@RankCircuits.Cash.Proof.aj ℝ _ _ q105))
         (@RankCircuits.Cash.Proof.ajs ℝ _ q67 q109) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q142 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q113 q133 q141 :);
         have q164 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q142 q156 q163 :);
         have q254 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q164 q245 q253 :); have q255 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q43 q254
         (@RankCircuits.Cash.Proof.both ℝ _ _ _ q106 q175 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q40 _ _ (@Eq.refl Bool true)) q170 q28) :); (RankCircuits.Cash.Proof.hfalse q255 :)
       exact Classical.byContradiction q256)
    have tiny := g.tiny
    have e : (1+100*T.q)*(1-500*T.q) ≤ 1-400*T.q := by (set_option backward.isDefEq.respectTransparency false in
                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                                        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 498)
                                                        have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 398)
                                                        have q11 := fun (q1 : ¬(1 + 100 * T.q) * (1 - 500 * T.q) ≤ 1 - 400 * T.q) => have q5 : (0 : ℝ) < T.h := ((And.left tiny) :); have q6 : (T.h : ℝ) ≤ T.q := ((And.left
                                                          (And.right tiny)) :); have q7 : (0 : ℝ) < T.h := ((And.left tiny) :); have q8 : (T.h : ℝ) ≤ T.q := ((And.left (And.right tiny)) :);
                                                          have q9 : ((1 - 400 * T.q) : ℝ) < ((1 + 100 * T.q) * (1 - 500 * T.q)) := ((not_le.mp q1) :);
                                                          (lt_irrefl _ (by linear_combination (mul_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr q5) (sub_nonneg.mpr q6)) (add_pos_of_pos_of_nonneg (sub_pos.mpr q7)
                                                                             (sub_nonneg.mpr q8))) + (1 / 50000) * q9 : (0 : ℝ) < 0) :)
                                                        exact Classical.byContradiction q11)
    have f := mul_le_mul_of_nonneg_left d (show 0 ≤ 1+100*T.q by (set_option backward.isDefEq.respectTransparency false in
                                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                                                  have q7 := fun (q1 : ¬0 ≤ 1 + 100 * T.q) => have q3 : (T.h : ℝ) ≤ T.q := ((And.left (And.right tiny)) :); have q4 : (0 : ℝ) < T.h := ((And.left tiny) :);
                                                                    have q5 : ((1 + 100 * T.q) : ℝ) < 0 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + q4 + (1 / 100) * q5 : (0 : ℝ) < 0) :)
                                                                  exact Classical.byContradiction q7))
    have z := mul_le_mul_of_nonneg_right e (show 0 ≤ log 2 by positivity)
    unfold step
    nlinarith only [f,z,mul_le_mul_of_nonneg_left log2 g.q_pos.le,g.q_pos]
  have e := exp_le_exp.mpr k
  rw [exp_add,exp_log (by norm_num)] at e
  change T.c i * _ ≤ _ at e
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := c T i
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
   let q5 := 32 * T.q
   let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q8 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
   have q9 := @RankCircuits.Cash.Proof.normPowOne _ q6 _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 10)
   have q10 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
   have q11 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q10 rfl
   have q12 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q9 q11
   have q13 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q10 rfl
   have q14 := @RankCircuits.Cash.Proof.powSucc _ q6 _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.normNat ℝ q6 10) q13
   have q15 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q10 rfl
   have q16 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q14 q15
   have q17 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q10 rfl
   have q18 := @RankCircuits.Cash.Proof.invConst _ q6 _ _ _ q16 q17
   have q19 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q10 rfl
   have q20 := @RankCircuits.Cash.Proof.normMul _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q18 q19
   let q21 := RankCircuits.Cash.Proof.pre T.q (nat_lit 1) RankCircuits.Cash.Proof.eps
   have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 T.q) q22
   let q24 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q21
   have q25 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q24
   have q26 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (Eq.trans q8 q20) q23 q25
   have q27 := And.right (And.right (And.right (And.right (tiny g))))
   have q28 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ q26 q27
   have q29 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨2000000, 0, 0⟩) rfl
   have q30 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 999999⟩) (⟨2000000, 0, 0⟩) (⟨2, 0, 0⟩) q10 rfl
   have q31 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨2000000, 0, 0⟩) (⟨0, 2000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q21) rfl
   have q32 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2000000, 0⟩ q21)
   have q33 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q30 q31 q32
   have q34 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q28 q29 q33
   have q35 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
   have q36 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q35
   let q37 := RankCircuits.Cash.Proof.pre T.h (nat_lit 1) RankCircuits.Cash.Proof.eps
   let q38 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q37
   have q39 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 T.h) q36 (@RankCircuits.Cash.Proof.azr ℝ q6 q38)
   have q40 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ q39 (And.left (tiny g))
   have q41 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1999968, 0, 0⟩) rfl
   have q42 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1999968, 0, 0⟩) (⟨1999968, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q37) rfl
   have q43 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q40 q41 q42
   let q44 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1999968, n := nat_lit 0, d := nat_lit 0 } q37
   have q45 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q44
   have q46 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q44) (RankCircuits.Cash.Proof.leaf ⟨0, 2000000, 0⟩ q21)
   have q47 := @RankCircuits.Cash.Proof.left0 _ q6 _ _ _ _ _ q45 q46
   have q48 := @RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q34 q43 q47
   have q49 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q21) rfl
   have q50 := @RankCircuits.Cash.Proof.normMul _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 32) (@RankCircuits.Cash.Proof.normAtom ℝ q6 T.q) q49
   have q51 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q21 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q52 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ q50 q51
   let q53 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 32, d := nat_lit 0 } q21
   have q54 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q53
   have q55 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 2) q52 q54
   have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q57 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q21 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q58 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q56 q57 q35
   have q59 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ q55 q58
   let q60 := RankCircuits.Cash.Proof.pre q2 (nat_lit 1) RankCircuits.Cash.Proof.eps
   let q61 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q60
   have q62 := @RankCircuits.Cash.Proof.ajs ℝ q6 q61 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps)
   let q63 := RankCircuits.Cash.Proof.leaf { p := nat_lit 32, n := nat_lit 0, d := nat_lit 0 } q21
   have q64 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q61) q63
   have q65 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ q62 q64
   have q66 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q59 q65
   have q68 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q21 (⟨0, 2000000, 0⟩) (⟨32, 0, 0⟩) (⟨0, 1999968, 0⟩) rfl
   have q69 := @RankCircuits.Cash.Proof.left0 _ q6 _ _ _ _ _ q56 (@RankCircuits.Cash.Proof.azl ℝ q6 q44)
   have q70 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ q69 (@RankCircuits.Cash.Proof.aj ℝ q6 q44 q61)
   have q71 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q44 q61) (RankCircuits.Cash.Proof.leaf ⟨0, 1999968, 0⟩ q21)
   have q72 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q70 q68 q71
   have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q75 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 T.h) q74
   let q76 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q21
   let q77 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q37
   have q78 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 T.q) q75 (@RankCircuits.Cash.Proof.ajs ℝ q6 q76 q77)
   have q79 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ q78 (And.left (And.right (tiny g)))
   have q80 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1999968, 0, 0⟩) (⟨0, 1999968, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q37) rfl
   have q81 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1999968, 0, 0⟩) (⟨1999968, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q21) rfl
   have q82 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1999968, 0⟩ q37) (RankCircuits.Cash.Proof.leaf ⟨1999968, 0, 0⟩ q21)
   have q83 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q80 q81 q82
   have q84 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q79 q41 q83
   have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q37 (⟨1999968, 0, 0⟩) (⟨0, 1999968, 0⟩) rfl
   have q86 := @RankCircuits.Cash.Proof.left0 _ q6 _ _ _ _ _ q85 (@RankCircuits.Cash.Proof.azl ℝ q6 q61)
   have q87 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q21 (⟨0, 1999968, 0⟩) (⟨1999968, 0, 0⟩) rfl
   have q88 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q86 q87 (@RankCircuits.Cash.Proof.azr ℝ q6 q61)
   let q90 := rexp q5
   have q91 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q92 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q91 q51 q35
   have q93 := @RankCircuits.Cash.Proof.ajs ℝ q6 q63 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q94 := @RankCircuits.Cash.Proof.normAdd _ q6 _ _ _ _ _ q50 (@RankCircuits.Cash.Proof.normOne ℝ q6) q93
   have q95 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ q94 q92
   let q96 := RankCircuits.Cash.Proof.pre q90 (nat_lit 1) RankCircuits.Cash.Proof.eps
   let q97 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q96
   have q98 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q53 q97)
   have q99 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q97 q53) q98
   have q100 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q90) q95 q99
   have q101 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ q100 (add_one_le_exp q5)
   have q102 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q60) rfl
   have q103 := @RankCircuits.Cash.Proof.preR _ q6 T.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q60)
   have q104 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) q103 rfl
   have q105 := @RankCircuits.Cash.Proof.preL ℝ q6 q2 RankCircuits.Cash.Proof.eps q96 q96 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q96)
   have q106 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 (@Eq.refl Bool true)
   let q107 := RankCircuits.Cash.Proof.pre T.q (nat_lit 1) q60
   let q108 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 32, d := nat_lit 0 } q107
   let q109 := RankCircuits.Cash.Proof.pre q2 (nat_lit 1) q96
   let q110 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q109
   have q111 := @RankCircuits.Cash.Proof.mulR _ q6 _ _ _ _ _ _ q104 q106 (@RankCircuits.Cash.Proof.ajs ℝ q6 q108 q110)
   let q112 := RankCircuits.Cash.Proof.node q110 q108
   have q113 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q60) q112
   have q114 := @RankCircuits.Cash.Proof.mulR _ q6 _ _ _ _ _ _ q102 q111 q113
   have q116 := @RankCircuits.Cash.Proof.preB _ q6 T.h _ _ _ 1 1 q10
   have q117 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q116 rfl
   have q118 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q40 q40 q117
   have q119 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨31998976, 0, 0⟩) rfl
   let q120 := RankCircuits.Cash.Proof.pre T.h (nat_lit 2) RankCircuits.Cash.Proof.eps
   have q121 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨31998976, 0, 0⟩) (⟨31998976, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q120) rfl
   have q122 := @RankCircuits.Cash.Proof.hmul _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q118 q119 q121
   have q123 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q37) rfl
   have q124 := @RankCircuits.Cash.Proof.preL _ q6 T.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q37)
   have q125 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) q124 rfl
   let q126 := RankCircuits.Cash.Proof.pre T.q (nat_lit 1) q37
   have q127 := @RankCircuits.Cash.Proof.aj ℝ q6 q38 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q126)
   have q128 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q123 q125 q127
   have q129 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1000000, 0, 0⟩) rfl
   have q130 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
   have q131 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q21) rfl
   have q132 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q21)
   have q133 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q130 q131 q132
   have q134 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q28 q129 q133
   have q135 := @RankCircuits.Cash.Proof.hmul _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q134 q40 q128
   have q136 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨32, 0, 0⟩) rfl
   have q137 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q37) rfl
   have q138 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1000000, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q126) rfl
   let q139 := RankCircuits.Cash.Proof.leaf { p := nat_lit 32, n := nat_lit 0, d := nat_lit 0 } q37
   let q140 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 32000000, d := nat_lit 0 } q126
   have q141 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q137 q138 (@RankCircuits.Cash.Proof.aj ℝ q6 q139 q140)
   have q142 := @RankCircuits.Cash.Proof.hmul _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q135 q136 q141
   have q143 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨31998976, 0, 0⟩ q120) q139
   have q144 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨31998976, 0, 0⟩ q120) q139) q140
   have q145 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ q143 q144
   have q146 := @RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q122 q142 q145
   have q147 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q116 rfl
   have q148 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q124 rfl
   have q149 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q120) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q126)
   have q150 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q147 q148 q149
   have q151 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q79 q40 q150
   have q152 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨31998976, 0, 0⟩) (⟨0, 31998976, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q120) rfl
   have q153 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨31998976, 0, 0⟩) (⟨31998976, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q126) rfl
   let q154 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 31998976, d := nat_lit 0 } q120
   have q155 := @RankCircuits.Cash.Proof.aj ℝ q6 q154 (RankCircuits.Cash.Proof.leaf ⟨31998976, 0, 0⟩ q126)
   have q156 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q152 q153 q155
   have q157 := @RankCircuits.Cash.Proof.hmul _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q151 q119 q156
   have q158 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl
   have q159 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 1⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q21) rfl
   have q160 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q10 rfl
   have q161 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q60) rfl
   have q162 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q60)
   have q163 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q160 q161 q162
   have q164 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q60)) (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q21)
   have q165 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q163 q159 q164
   have q167 := @RankCircuits.Cash.Proof.preR _ q6 T.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q37)
   have q168 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) q167 rfl
   have q169 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q37) rfl
   have q170 := @RankCircuits.Cash.Proof.preR _ q6 q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q37)
   have q171 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q170 rfl
   let q172 := RankCircuits.Cash.Proof.pre q2 (nat_lit 1) q37
   let q173 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q172
   have q174 := @RankCircuits.Cash.Proof.mulR _ q6 _ _ _ _ _ _ q169 q171 (@RankCircuits.Cash.Proof.aj ℝ q6 q77 q173)
   have q175 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q77 q173) (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q126)
   have q176 := @RankCircuits.Cash.Proof.mulR _ q6 _ _ _ _ _ _ q174 q168 q175
   have q178 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨64, 0, 0⟩) rfl
   have q179 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨16, 0, 0⟩) (⟨64, 0, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q126) rfl
   have q180 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q37) rfl
   have q181 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 1⟩) (⟨64, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q172) rfl
   let q182 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 64, d := nat_lit 0 } q37
   let q183 := RankCircuits.Cash.Proof.leaf { p := nat_lit 32, n := nat_lit 0, d := nat_lit 0 } q172
   have q184 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q180 q181 (@RankCircuits.Cash.Proof.aj ℝ q6 q182 q183)
   let q185 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1024, n := nat_lit 0, d := nat_lit 0 } q126
   have q186 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q182 q183) q185
   have q187 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q184 q179 q186
   have q189 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q182
   let q190 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q182
   let q191 := RankCircuits.Cash.Proof.node q183 q61
   have q192 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q189 (@RankCircuits.Cash.Proof.ajs ℝ q6 q61 q183) (@RankCircuits.Cash.Proof.aj ℝ q6 q190 q191)
   let q193 := RankCircuits.Cash.Proof.node q185 q63
   have q194 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q190 q191) q193
   have q195 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q192 (@RankCircuits.Cash.Proof.ajs ℝ q6 q63 q185) q194
   have q197 := @RankCircuits.Cash.Proof.ajs ℝ q6 q154 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps)
   let q198 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q154
   have q199 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ q197 (@RankCircuits.Cash.Proof.aj ℝ q6 q198 q182)
   let q200 := RankCircuits.Cash.Proof.node q198 q182
   have q201 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ q199 (@RankCircuits.Cash.Proof.aj ℝ q6 q200 q191)
   have q202 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q126 (⟨31998976, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨32000000, 0, 0⟩) rfl
   let q203 := RankCircuits.Cash.Proof.leaf { p := nat_lit 32000000, n := nat_lit 0, d := nat_lit 0 } q126
   have q204 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ q202 (@RankCircuits.Cash.Proof.aj ℝ q6 q203 q63)
   have q205 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q200 q191) (RankCircuits.Cash.Proof.node q203 q63)
   have q206 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q201 q204 q205
   have q208 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q37 (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 32, 0⟩) rfl
   let q209 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 32, d := nat_lit 0 } q37
   have q210 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q209
   have q211 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q120 (⟨31998976, 0, 0⟩) (⟨0, 31998976, 0⟩) rfl
   have q212 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps)
   have q213 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ q211 q212
   have q214 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q213 q208 q210
   let q215 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q209
   have q216 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ q214 (@RankCircuits.Cash.Proof.aj ℝ q6 q215 q191)
   have q217 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q126 (⟨0, 32000000, 0⟩) (⟨32000000, 0, 0⟩) rfl
   have q218 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ q217 (@RankCircuits.Cash.Proof.azl ℝ q6 q63)
   let q219 := RankCircuits.Cash.Proof.node q215 q191
   have q220 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q216 q218 (@RankCircuits.Cash.Proof.aj ℝ q6 q219 q63)
   have q222 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q21) rfl
   have q223 := @RankCircuits.Cash.Proof.preL _ q6 T.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q60)
   have q224 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q223 rfl
   let q225 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q107
   have q226 := @RankCircuits.Cash.Proof.mulR _ q6 _ _ _ _ _ _ q222 q224 (@RankCircuits.Cash.Proof.ajs ℝ q6 q24 q225)
   have q227 := @RankCircuits.Cash.Proof.preB _ q6 T.q _ _ _ 1 1 q10
   have q228 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) q227 rfl
   let q229 := RankCircuits.Cash.Proof.pre T.q (nat_lit 2) RankCircuits.Cash.Proof.eps
   let q230 := RankCircuits.Cash.Proof.leaf { p := nat_lit 16, n := nat_lit 0, d := nat_lit 0 } q229
   have q231 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.node q225 q24) q230
   have q232 := @RankCircuits.Cash.Proof.mulR _ q6 _ _ _ _ _ _ q226 q228 q231
   have q233 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) q167 rfl
   have q234 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q37) rfl
   have q235 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q170 rfl
   let q236 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q172
   have q237 := @RankCircuits.Cash.Proof.mulR _ q6 _ _ _ _ _ _ q234 q235 (@RankCircuits.Cash.Proof.aj ℝ q6 q38 q236)
   let q238 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 16, d := nat_lit 0 } q126
   have q239 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q38 q236) q238
   have q240 := @RankCircuits.Cash.Proof.mulR _ q6 _ _ _ _ _ _ q237 q233 q239
   let q241 := RankCircuits.Cash.Proof.node q236 q230
   have q242 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q236 q230) (@RankCircuits.Cash.Proof.aj ℝ q6 q38 q241)
   let q243 := RankCircuits.Cash.Proof.node q238 q24
   have q244 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q238 q24) (@RankCircuits.Cash.Proof.aj ℝ q6 q225 q243)
   have q245 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q38 q241) (RankCircuits.Cash.Proof.node q225 q243)
   have q246 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q242 q244 q245
   have q247 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q240 q232 q246
   have q249 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q37) rfl
   have q250 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 1⟩) (⟨64, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q172) rfl
   have q251 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨16, 0, 0⟩) (⟨64, 0, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q229) rfl
   let q252 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 32, d := nat_lit 0 } q172
   let q253 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1024, n := nat_lit 0, d := nat_lit 0 } q229
   have q254 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q250 q251 (@RankCircuits.Cash.Proof.aj ℝ q6 q252 q253)
   let q255 := RankCircuits.Cash.Proof.node q252 q253
   have q256 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q37) q255
   have q257 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q249 q254 q256
   have q258 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 1⟩) (⟨64, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q107) rfl
   have q259 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 16, 0⟩) (⟨64, 0, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q126) rfl
   have q260 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q21) rfl
   let q261 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1024, d := nat_lit 0 } q126
   have q262 := @RankCircuits.Cash.Proof.aj ℝ q6 q261 (RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q21)
   have q263 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q259 q260 q262
   let q264 := RankCircuits.Cash.Proof.leaf { p := nat_lit 32, n := nat_lit 0, d := nat_lit 0 } q107
   let q265 := RankCircuits.Cash.Proof.node q261 (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 64, d := nat_lit 0 } q21)
   have q266 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q258 q263 (@RankCircuits.Cash.Proof.aj ℝ q6 q264 q265)
   have q267 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q37) q255) (RankCircuits.Cash.Proof.node q264 q265)
   have q268 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q257 q266 q267
   have q270 := @RankCircuits.Cash.Proof.normMul _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q90) q106
   have q271 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q272 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q109
   have q273 := @RankCircuits.Cash.Proof.normNeg ℝ q6 (q2 * q90) q110 q272 q270 q271
   have q274 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q272
   have q275 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 2) q273 q274
   have q276 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ q275 e
   have q277 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q37) rfl
   have q278 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q21) rfl
   have q279 := @RankCircuits.Cash.Proof.mulR _ q6 _ _ _ _ _ _ q277 q278 (@RankCircuits.Cash.Proof.aj ℝ q6 q77 q76)
   have q280 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) q124 rfl
   have q281 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) q227 rfl
   let q282 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1000000, n := nat_lit 0, d := nat_lit 0 } q126
   let q283 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1000000, d := nat_lit 0 } q229
   have q284 := @RankCircuits.Cash.Proof.mulR _ q6 _ _ _ _ _ _ q280 q281 (@RankCircuits.Cash.Proof.ajs ℝ q6 q282 q283)
   have q285 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q77 q283) (RankCircuits.Cash.Proof.node q282 q76)
   have q286 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q77 q283) (@RankCircuits.Cash.Proof.ajs ℝ q6 q76 q282) q285
   have q287 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q279 q284 q286
   have q288 := @RankCircuits.Cash.Proof.hmul _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q134 q79 q287
   have q289 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨16, 0, 15624⟩) rfl
   have q290 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 15624⟩) (⟨0, 16, 15624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q37) rfl
   have q291 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1000000, 0⟩) (⟨16, 0, 15624⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q229) rfl
   let q292 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 16, d := nat_lit 15624 } q37
   let q293 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1024, d := nat_lit 0 } q229
   have q294 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q290 q291 (@RankCircuits.Cash.Proof.aj ℝ q6 q292 q293)
   have q295 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1000000, 0, 0⟩) (⟨16, 0, 15624⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q126) rfl
   have q296 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 15624⟩) (⟨16, 0, 15624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q21) rfl
   let q297 := RankCircuits.Cash.Proof.leaf { p := nat_lit 16, n := nat_lit 0, d := nat_lit 15624 } q21
   let q298 := RankCircuits.Cash.Proof.node q185 q297
   have q299 := @RankCircuits.Cash.Proof.mulL ℝ q6 q282 q76 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 15624⟩ RankCircuits.Cash.Proof.eps) q185 q297 q298 q295 q296 (@RankCircuits.Cash.Proof.aj ℝ q6 q185 q297)
   have q300 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q292 q293) q298
   have q301 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q294 q299 q300
   have q302 := @RankCircuits.Cash.Proof.hmul _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q288 q289 q301
   have q303 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q292
   let q304 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q292
   have q305 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ q303 (@RankCircuits.Cash.Proof.aj ℝ q6 q304 q293)
   have q306 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q304 q293) (RankCircuits.Cash.Proof.node q272 q298)
   have q307 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q305 (@RankCircuits.Cash.Proof.aj ℝ q6 q272 q298) q306
   have q308 := @RankCircuits.Cash.Proof.hadd _ q6 _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q276 q302 q307
   have q309 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q37 (⟨0, 499984, 15624⟩) (⟨0, 16, 15624⟩) (⟨0, 32, 0⟩) rfl
   have q310 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q209
   have q311 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ q309 q310
   let q312 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q209
   have q313 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ q311 (@RankCircuits.Cash.Proof.aj ℝ q6 q312 q293)
   have q314 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q21 (⟨499984, 0, 15624⟩) (⟨16, 0, 15624⟩) (⟨32, 0, 0⟩) rfl
   have q315 := @RankCircuits.Cash.Proof.right1 ℝ q6 q185 q297 (RankCircuits.Cash.Proof.leaf ⟨499984, 0, 15624⟩ q21) q63 q193 q314 (@RankCircuits.Cash.Proof.aj ℝ q6 q185 q63)
   have q316 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ q315 (@RankCircuits.Cash.Proof.aj ℝ q6 q272 q193)
   have q317 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q312 q293) (RankCircuits.Cash.Proof.node q272 q193)
   have q318 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q313 q316 q317
   have q319 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨499984, 0, 15624⟩) rfl
   have q320 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨499984, 0, 15624⟩) (⟨0, 499984, 15624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q37) rfl
   have q321 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨499984, 0, 15624⟩) (⟨499984, 0, 15624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q21) rfl
   have q322 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 499984, 15624⟩ q37) (RankCircuits.Cash.Proof.leaf ⟨499984, 0, 15624⟩ q21)
   have q323 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q320 q321 q322
   have q324 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q79 q319 q323
   have q325 := @RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q324 q308 q318
   have q326 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q229 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
   have q327 := @RankCircuits.Cash.Proof.left1 ℝ q6 q252 q253 q293 RankCircuits.Cash.Proof.z q252 q326 (@RankCircuits.Cash.Proof.azr ℝ q6 q252)
   have q328 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q37 (⟨64, 0, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q329 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q139
   have q330 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ q328 q329
   let q331 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q139
   have q332 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q330 q327 (@RankCircuits.Cash.Proof.aj ℝ q6 q331 q252)
   have q333 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q126 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
   have q334 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q21 (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q335 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q333 q334 (@RankCircuits.Cash.Proof.azl ℝ q6 q53)
   let q336 := RankCircuits.Cash.Proof.node q272 q264
   have q337 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q264 q272) q335 (@RankCircuits.Cash.Proof.aj ℝ q6 q336 q53)
   let q338 := RankCircuits.Cash.Proof.node q331 q252
   let q339 := RankCircuits.Cash.Proof.node q336 q53
   have q340 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q332 q337 (@RankCircuits.Cash.Proof.aj ℝ q6 q338 q339)
   have q342 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q343 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q37 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q344 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q342 q343 q35
   have q345 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q172 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q346 := @RankCircuits.Cash.Proof.left0 _ q6 _ _ _ _ _ q345 (@RankCircuits.Cash.Proof.azl ℝ q6 q61)
   have q347 := @RankCircuits.Cash.Proof.both ℝ q6 q215 q191 q331 q252 RankCircuits.Cash.Proof.z q61 q61 q344 q346 (@RankCircuits.Cash.Proof.azl ℝ q6 q61)
   have q348 := @RankCircuits.Cash.Proof.right1 ℝ q6 q336 q53 q63 RankCircuits.Cash.Proof.z q336 q51 (@RankCircuits.Cash.Proof.azr ℝ q6 q336)
   have q349 := @RankCircuits.Cash.Proof.both ℝ q6 q219 q63 q338 q339 q61 q336 (RankCircuits.Cash.Proof.node q61 q336) q347 q348 (@RankCircuits.Cash.Proof.aj ℝ q6 q61 q336)
   have q351 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q352 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q107 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q353 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q271 q352 q35
   have q354 := @RankCircuits.Cash.Proof.both ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q60) q112 q61 q336 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q351 q353 q35
   have q356 := fun (q1 : ¬q2 ≤ 2 - q5) => have q67 := (@RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ q66 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
     have q73 := (@RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q48 q67 q72 :);
     have q89 := (@RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q73 q84 q88 :);
     have q115 := (@RankCircuits.Cash.Proof.hmul _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q89 q101 q114 :); have q166 := (@RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q67 q158 q165 :);
     have q177 := (@RankCircuits.Cash.Proof.hmul _ q6 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q40 q166 q176 :); have q188 := (@RankCircuits.Cash.Proof.hmul _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q177 q178 q187 :);
     have q196 := (@RankCircuits.Cash.Proof.hadd _ q6 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q67 q188 q195 :);
     have q207 := (@RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q157 q196 q206 :);
     have q221 := (@RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q146 q207 q220 :);
     have q248 := (@RankCircuits.Cash.Proof.hmul _ q6 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q79 q166 q247 :); have q269 := (@RankCircuits.Cash.Proof.hmul _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q248 q178 q268 :);
     have q341 := (@RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q269 q325 q340 :);
     have q350 := (@RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q221 q341 q349 :);
     have q355 := (@RankCircuits.Cash.Proof.hadd ℝ q6 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q60) q112)
     (RankCircuits.Cash.Proof.node q61 q336) RankCircuits.Cash.Proof.z q115 q350 q354 :); (@RankCircuits.Cash.Proof.hfalse _ q6 q355 :)
   exact Classical.byContradiction q356)

lemma gap_aux {i j : T.Bin} (hij : i < j) :
    T.c i * (1+T.step) ≤ T.c j := by
  refine (mul_le_mul_of_nonneg_left
    (by simpa only [add_comm] using add_one_le_exp T.step)
    (T.c_pos i).le).trans ?_
  change T.c i * exp T.step ≤ _
  rw [c,c,← exp_add,exp_le_exp]
  change i.val < j.val at hij
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
   let q3 := 32 * T.q + Nat.cast i.val * step T
   let q4 : ℝ := Nat.cast j.val
   let q5 := 32 * T.q + q4 * step T
   let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q8 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
   have q9 := @RankCircuits.Cash.Proof.normPowOne _ q6 _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 10)
   have q10 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
   have q11 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q10 rfl
   have q12 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q9 q11
   have q13 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q10 rfl
   have q14 := @RankCircuits.Cash.Proof.powSucc _ q6 _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.normNat ℝ q6 10) q13
   have q15 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q10 rfl
   have q16 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q14 q15
   have q17 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q10 rfl
   have q18 := @RankCircuits.Cash.Proof.invConst _ q6 _ _ _ q16 q17
   have q19 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q10 rfl
   have q20 := @RankCircuits.Cash.Proof.normMul _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q18 q19
   let q21 := RankCircuits.Cash.Proof.pre T.q (nat_lit 1) RankCircuits.Cash.Proof.eps
   have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 T.q) q22
   have q24 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
   have q25 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (Eq.trans q8 q20) q23 q24
   have q26 := And.right (And.right (And.right (And.right (tiny g))))
   have q27 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ q25 q26
   have q28 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1000000, 0, 0⟩) rfl
   have q29 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
   have q30 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q21) rfl
   have q31 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q21)
   have q32 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q29 q30 q31
   have q33 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q27 q28 q32
   have q34 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
   have q35 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q34
   let q36 := RankCircuits.Cash.Proof.pre T.h (nat_lit 1) RankCircuits.Cash.Proof.eps
   let q37 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q36
   have q38 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 T.h) q35 (@RankCircuits.Cash.Proof.azr ℝ q6 q37)
   have q39 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ q38 (And.left (tiny g))
   have q40 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1000100, 0, 0⟩) rfl
   have q41 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1000100, 0, 0⟩) (⟨1000100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q36) rfl
   have q42 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q39 q40 q41
   have q43 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1000100, 0, 0⟩ q36)
   have q44 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1000100, 0, 0⟩ q36)) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1000000, 0⟩ q21)
   have q45 := @RankCircuits.Cash.Proof.left0 _ q6 _ _ _ _ _ q43 q44
   have q46 := @RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q33 q42 q45
   have q47 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 T.h) q47
   let q49 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q36
   have q50 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21) q49
   have q51 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 T.q) q48 q50
   have q52 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ q51 (And.left (And.right (tiny g)))
   have q53 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1000100, 0, 0⟩) (⟨0, 1000100, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q36) rfl
   have q54 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1000100, 0, 0⟩) (⟨1000100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q21) rfl
   have q55 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1000100, 0⟩ q36) (RankCircuits.Cash.Proof.leaf ⟨1000100, 0, 0⟩ q21)
   have q56 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q53 q54 q55
   have q57 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q52 q40 q56
   have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q36 (⟨1000100, 0, 0⟩) (⟨0, 1000100, 0⟩) rfl
   have q59 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q60 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q58 q59
   have q61 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q21 (⟨0, 1000000, 0⟩) (⟨1000100, 0, 0⟩) (⟨100, 0, 0⟩) rfl
   have q62 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ q21)
   have q63 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q60 q61 q62
   have q64 := @RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q46 q57 q63
   have q65 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q36) rfl
   have q66 := @RankCircuits.Cash.Proof.preL _ q6 T.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q36)
   have q67 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) q66 rfl
   let q68 := RankCircuits.Cash.Proof.pre T.q (nat_lit 1) q36
   let q69 := RankCircuits.Cash.Proof.leaf { p := nat_lit 100, n := nat_lit 0, d := nat_lit 0 } q68
   have q70 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q65 q67 (@RankCircuits.Cash.Proof.aj ℝ q6 q37 q69)
   have q71 := @RankCircuits.Cash.Proof.hmul _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q64 q39 q70
   have q72 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast i.val)
   let q73 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast i.val) (nat_lit 1) RankCircuits.Cash.Proof.eps
   have q74 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q73) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q75 := @RankCircuits.Cash.Proof.normAdd _ q6 _ RankCircuits.Cash.Proof.eps _ _ _ q72 (@RankCircuits.Cash.Proof.normOne ℝ q6) q74
   have q76 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q77 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q78 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q76 q77 q34
   have q79 := @RankCircuits.Cash.Proof.normNeg _ q6 (RankCircuits.Cash.Proof.node (Nat.cast i.val) RankCircuits.Cash.Proof.eps) _ _ q75 q78
   let q80 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (RankCircuits.Cash.Proof.pre q4 (nat_lit 1) RankCircuits.Cash.Proof.eps)
   have q81 := @RankCircuits.Cash.Proof.ajs ℝ q6 q80 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q82 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q80) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q73)
   have q83 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ q81 q82
   have q84 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q79 q83
   have q85 := @RankCircuits.Cash.Proof.sendGap ℝ q6 ℕ (RankCircuits.Cash.embeddingNat ℝ) i.val j.val rfl hij
   have q86 := @RankCircuits.Cash.Proof.certify _ q6 _ _ _ _ q84 q85
   have q87 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q36) rfl
   have q88 := @RankCircuits.Cash.Proof.preR _ q6 q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q36)
   have q89 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 rfl
   let q90 := RankCircuits.Cash.Proof.pre q4 (nat_lit 1) q36
   let q91 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q90
   have q92 := @RankCircuits.Cash.Proof.mulR _ q6 _ _ _ _ _ _ q87 q89 (@RankCircuits.Cash.Proof.aj ℝ q6 q49 q91)
   have q93 := @RankCircuits.Cash.Proof.preL _ q6 T.h _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q73)
   have q94 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q93 rfl
   let q95 := RankCircuits.Cash.Proof.pre T.h (nat_lit 1) q73
   let q96 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q95
   have q97 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q49 q91) q96
   have q98 := @RankCircuits.Cash.Proof.mulR _ q6 _ _ _ _ _ _ q92 q94 q97
   have q99 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨100, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 100, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q68) rfl
   have q100 := @RankCircuits.Cash.Proof.preL _ q6 T.q _ _ _ 1 q88
   have q101 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) q100 (@Eq.refl Bool true)
   let q102 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 100, d := nat_lit 0 } q68
   let q103 := RankCircuits.Cash.Proof.pre T.q (nat_lit 1) q90
   let q104 := RankCircuits.Cash.Proof.leaf { p := nat_lit 100, n := nat_lit 0, d := nat_lit 0 } q103
   have q105 := @RankCircuits.Cash.Proof.mulR _ q6 _ _ _ _ _ _ q99 q101 (@RankCircuits.Cash.Proof.ajs ℝ q6 q102 q104)
   have q106 := @RankCircuits.Cash.Proof.preL _ q6 T.q _ _ _ 1 q93
   have q107 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨100, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 100, 0⟩) q106 (@Eq.refl Bool true)
   let q108 := RankCircuits.Cash.Proof.pre T.q (nat_lit 1) q95
   let q109 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 100, d := nat_lit 0 } q108
   have q110 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.node q104 q102) q109
   have q111 := @RankCircuits.Cash.Proof.mulR _ q6 _ _ _ _ _ _ q105 q107 q110
   let q112 := RankCircuits.Cash.Proof.node q91 q109
   have q113 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q91 q109) (@RankCircuits.Cash.Proof.aj ℝ q6 q49 q112)
   let q114 := RankCircuits.Cash.Proof.node q96 q102
   have q115 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q96 q102) (@RankCircuits.Cash.Proof.aj ℝ q6 q104 q114)
   let q116 := RankCircuits.Cash.Proof.node q49 q112
   let q117 := RankCircuits.Cash.Proof.node q104 q114
   have q118 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q113 q115 (@RankCircuits.Cash.Proof.aj ℝ q6 q116 q117)
   have q119 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q98 q111 q118
   have q120 := @RankCircuits.Cash.Proof.hmul _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q71 q86 q119
   have q121 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q21) rfl
   have q122 := @RankCircuits.Cash.Proof.normMul _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 32) (@RankCircuits.Cash.Proof.normAtom ℝ q6 T.q) q121
   have q123 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q21) rfl
   have q124 := @RankCircuits.Cash.Proof.normMul _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 100) (@RankCircuits.Cash.Proof.normAtom ℝ q6 T.q) q123
   have q125 := @RankCircuits.Cash.Proof.normAdd _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q124 q62
   have q126 := @RankCircuits.Cash.Proof.normMul _ q6 _ _ _ _ _ q125 (@RankCircuits.Cash.Proof.normAtom ℝ q6 T.h) q70
   have q127 := @RankCircuits.Cash.Proof.preR _ q6 T.h _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q73)
   have q128 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 rfl
   have q129 := @RankCircuits.Cash.Proof.preR _ q6 T.q _ _ _ 1 q127
   have q130 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) q129 (@Eq.refl Bool true)
   let q131 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q95
   let q132 := RankCircuits.Cash.Proof.leaf { p := nat_lit 100, n := nat_lit 0, d := nat_lit 0 } q108
   have q133 := @RankCircuits.Cash.Proof.mulR _ q6 _ _ _ _ _ _ q128 q130 (@RankCircuits.Cash.Proof.ajs ℝ q6 q131 q132)
   have q134 := @RankCircuits.Cash.Proof.normMul _ q6 _ _ _ _ _ q72 q126 q133
   let q135 := RankCircuits.Cash.Proof.leaf { p := nat_lit 32, n := nat_lit 0, d := nat_lit 0 } q21
   have q136 := @RankCircuits.Cash.Proof.aj ℝ q6 q132 (RankCircuits.Cash.Proof.node q131 q135)
   have q137 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q135 q131) q136
   have q138 := @RankCircuits.Cash.Proof.normAdd _ q6 _ _ _ _ _ q122 q134 q137
   let q139 := RankCircuits.Cash.Proof.node q131 q69
   have q140 := @RankCircuits.Cash.Proof.left0 _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q131 q69) (@RankCircuits.Cash.Proof.aj ℝ q6 q139 q135)
   let q141 := RankCircuits.Cash.Proof.node q139 q135
   have q142 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q37 q132) q141
   have q143 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q132 q37) q140 q142
   have q144 := @RankCircuits.Cash.Proof.normAdd _ q6 q3 _ _ _ _ q138 q126 q143
   have q145 := @RankCircuits.Cash.Proof.preL _ q6 q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q36)
   have q146 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q145 rfl
   have q147 := @RankCircuits.Cash.Proof.preR _ q6 T.q _ _ _ 1 q145
   have q148 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) q147 (@Eq.refl Bool true)
   have q149 := @RankCircuits.Cash.Proof.mulR ℝ q6 q37 q69 q80 q91 q104 (RankCircuits.Cash.Proof.node q91 q104) q146 q148 (@RankCircuits.Cash.Proof.aj ℝ q6 q91 q104)
   have q150 := @RankCircuits.Cash.Proof.normMul _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q126 q149
   have q151 := @RankCircuits.Cash.Proof.aj ℝ q6 q91 (RankCircuits.Cash.Proof.node q104 q135)
   have q152 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q135 q104) q151
   have q153 := @RankCircuits.Cash.Proof.normAdd _ q6 _ _ _ _ _ q122 q150 q152
   have q154 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q155 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q103 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
   have q156 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q21 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   let q157 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 100, d := nat_lit 0 } q103
   let q158 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q21
   have q159 := @RankCircuits.Cash.Proof.both ℝ q6 q104 q135 q157 q158 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q155 q156 q34
   have q160 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q154 q159 q34
   have q161 := @RankCircuits.Cash.Proof.normNeg _ q6 q5 _ _ q153 q160
   let q162 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q90
   let q163 := RankCircuits.Cash.Proof.node q162 q132
   have q164 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q132 q162) (@RankCircuits.Cash.Proof.aj ℝ q6 q37 q163)
   have q165 := @RankCircuits.Cash.Proof.left1 ℝ q6 q139 q135 q158 RankCircuits.Cash.Proof.z q139 q156 (@RankCircuits.Cash.Proof.azr ℝ q6 q139)
   let q166 := RankCircuits.Cash.Proof.node q157 q139
   have q167 := @RankCircuits.Cash.Proof.right1 ℝ q6 q157 q158 q141 q139 q166 q165 (@RankCircuits.Cash.Proof.aj ℝ q6 q157 q139)
   let q168 := RankCircuits.Cash.Proof.node q37 q163
   have q169 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q164 q167 (@RankCircuits.Cash.Proof.aj ℝ q6 q168 q166)
   have q170 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ q144 q161 q169
   have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q173 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q108 (⟨0, 100, 0⟩) (⟨100, 0, 0⟩) rfl
   have q174 := @RankCircuits.Cash.Proof.both ℝ q6 q91 q109 q162 q132 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q154 q173 q34
   have q175 := @RankCircuits.Cash.Proof.both ℝ q6 q49 q112 q37 q163 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q172 q174 q34
   have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q68 (⟨0, 100, 0⟩) (⟨100, 0, 0⟩) rfl
   have q178 := @RankCircuits.Cash.Proof.both ℝ q6 q96 q102 q131 q69 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q176 q177 q34
   have q179 := @RankCircuits.Cash.Proof.both ℝ q6 q104 q114 q157 q139 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q155 q178 q34
   have q180 := @RankCircuits.Cash.Proof.both ℝ q6 q116 q117 q168 q166 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q175 q179 q34
   have q182 := fun (q1 : ¬q3 + step T ≤ q5) => have q171 := (@RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ q170 (@RankCircuits.Cash.Proof.negLE ℝ _ _ q5 q1) :);
     have q181 := (@RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q120 q171 q180 :); (@RankCircuits.Cash.Proof.hfalse _ q6 q181 :)
   exact Classical.byContradiction q182)

lemma gap {i j : T.Bin} (hij : i ≠ j) :
    T.c i * (1+20*T.q)*T.h < |T.c i - T.c j| := by
  have q := g.tiny
  rcases hij.lt_or_gt with w | w
  · have e : (1+20*T.q)*T.h < T.step := by (set_option backward.isDefEq.respectTransparency false in
                                            have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                                            have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                            have qq9 := fun (qq1 : ¬(1 + 20 * T.q) * T.h < step T) => have qq4 : (((1 + 100 * T.q) * T.h) : ℝ) ≤ ((1 + 20 * T.q) * T.h) := ((not_lt.mp qq1) :); have qq5 : (0 : ℝ) < T.h := ((And.left q) :);
                                              have qq6 : (T.h : ℝ) ≤ T.q := ((And.left (And.right q)) :); have qq7 : (0 : ℝ) < T.h := ((And.left q) :);
                                              (lt_irrefl _ (by linear_combination qq4 + 80 * (mul_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr qq5) (sub_nonneg.mpr qq6)) (sub_pos.mpr qq7)) : (0 : ℝ) < 0) :)
                                            exact Classical.byContradiction qq9)
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
     have qq5 := @RankCircuits.Cash.Rules.abs_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (c T i - c T j)
     have qq9 := fun (qq1 : ¬c T i * (1 + 20 * T.q) * T.h < |c T i - c T j|) => have qq3 : ((c T i * (1 + step T)) : ℝ) ≤ (c T j) := ((gap_aux g w) :); have qq4 : (0 : ℝ) < (c T i) := ((c_pos T i) :);
       have qq6 : ((-(c T i - c T j)) : ℝ) ≤ (|c T i - c T j|) := ((And.left (And.right (And.right qq5))) :); have qq7 : ((|c T i - c T j|) : ℝ) ≤ (c T i * (1 + 20 * T.q) * T.h) := ((not_lt.mp qq1) :);
       (lt_irrefl _ (by linear_combination qq3 + (mul_pos (sub_pos.mpr qq4) (sub_pos.mpr e)) + qq6 + qq7 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction qq9)
  · have f : 0 < 1-(1+20*T.q)*T.h := by (set_option backward.isDefEq.respectTransparency false in
                                         have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                                         let qq3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                         have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                         have qq5 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                                         have qq6 := @RankCircuits.Cash.Proof.normPowOne _ qq3 _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 10)
                                         have qq7 := @RankCircuits.Cash.Proof.epsL ℝ qq3 RankCircuits.Cash.Proof.eps
                                         have qq8 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq7 rfl
                                         have qq9 := @RankCircuits.Cash.Proof.powDouble _ qq3 _ _ _ _ qq6 qq8
                                         have qq10 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) qq7 rfl
                                         have qq11 := @RankCircuits.Cash.Proof.powSucc _ qq3 _ _ _ _ _ qq9 (@RankCircuits.Cash.Proof.normNat ℝ qq3 10) qq10
                                         have qq12 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq7 rfl
                                         have qq13 := @RankCircuits.Cash.Proof.powDouble _ qq3 _ _ _ _ qq11 qq12
                                         have qq14 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq7 rfl
                                         have qq15 := @RankCircuits.Cash.Proof.invConst _ qq3 _ _ _ qq13 qq14
                                         have qq16 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq7 rfl
                                         have qq17 := @RankCircuits.Cash.Proof.normMul _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq15 qq16
                                         let qq18 := RankCircuits.Cash.Proof.pre T.q (nat_lit 1) RankCircuits.Cash.Proof.eps
                                         have qq19 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have qq20 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 T.q) qq19
                                         have qq21 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq18)
                                         have qq22 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ (Eq.trans qq5 qq17) qq20 qq21
                                         have qq23 := @RankCircuits.Cash.Proof.certify _ qq3 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq22 (And.right (And.right (And.right (And.right q))))
                                         have qq24 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨1000000, 0, 0⟩) rfl
                                         have qq25 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq7 rfl
                                         have qq26 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq18) rfl
                                         have qq27 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq18)
                                         have qq28 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq25 qq26 qq27
                                         have qq29 := @RankCircuits.Cash.Proof.hmul _ qq3 _ _ _ _ _ qq23 qq24 qq28
                                         have qq30 := @RankCircuits.Cash.Proof.azl ℝ qq3 RankCircuits.Cash.Proof.z
                                         have qq31 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq30
                                         let qq32 := RankCircuits.Cash.Proof.pre T.h (nat_lit 1) RankCircuits.Cash.Proof.eps
                                         let qq33 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq32
                                         have qq34 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 T.h) qq31 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq33)
                                         have qq35 := @RankCircuits.Cash.Proof.certify _ qq3 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq34 (And.left q)
                                         have qq36 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq32) rfl
                                         have qq37 := @RankCircuits.Cash.Proof.preL _ qq3 T.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq32)
                                         have qq38 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) qq37 rfl
                                         let qq39 := RankCircuits.Cash.Proof.pre T.q (nat_lit 1) qq32
                                         have qq40 := @RankCircuits.Cash.Proof.aj ℝ qq3 qq33 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq39)
                                         have qq41 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq36 qq38 qq40
                                         have qq42 := @RankCircuits.Cash.Proof.hmul _ qq3 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq29 qq35 qq41
                                         have qq43 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨50000000000, 0, 0⟩) rfl
                                         have qq44 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 999999⟩) (⟨50000000000, 0, 0⟩) (⟨50000, 0, 0⟩) qq7 rfl
                                         have qq45 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨50000000000, 0, 0⟩) (⟨0, 50000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq18) rfl
                                         have qq46 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨50000, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 50000000000, 0⟩ qq18)
                                         have qq47 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq44 qq45 qq46
                                         have qq48 := @RankCircuits.Cash.Proof.hmul _ qq3 _ _ _ _ _ qq23 qq43 qq47
                                         have qq49 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨49999949999, 0, 0⟩) rfl
                                         have qq50 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨49999949999, 0, 0⟩) (⟨49999949999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq32) rfl
                                         have qq51 := @RankCircuits.Cash.Proof.hmul _ qq3 _ _ _ _ _ qq35 qq49 qq50
                                         have qq52 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨50000, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨49999949999, 0, 0⟩ qq32)
                                         have qq53 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨50000, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                           ⟨49999949999, 0, 0⟩ qq32)) (RankCircuits.Cash.Proof.leaf ⟨0, 50000000000, 0⟩ qq18)
                                         have qq54 := @RankCircuits.Cash.Proof.left0 _ qq3 _ _ _ _ _ qq52 qq53
                                         have qq55 := @RankCircuits.Cash.Proof.hadd _ qq3 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq48 qq51 qq54
                                         have qq56 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq18) rfl
                                         have qq57 := @RankCircuits.Cash.Proof.normMul _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 20) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 T.q) qq56
                                         have qq58 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ qq18)
                                         have qq59 := @RankCircuits.Cash.Proof.normAdd _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq57 qq58
                                         have qq60 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) qq37 rfl
                                         let qq61 := RankCircuits.Cash.Proof.leaf { p := nat_lit 20, n := nat_lit 0, d := nat_lit 0 } qq39
                                         have qq62 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq36 qq60 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq33 qq61)
                                         have qq63 := @RankCircuits.Cash.Proof.normMul _ qq3 _ _ _ _ _ qq59 (@RankCircuits.Cash.Proof.normAtom ℝ qq3 T.h) qq62
                                         have qq64 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have qq65 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq39 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
                                         have qq66 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq64 qq65 qq30
                                         have qq67 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ qq63 qq66
                                         let qq68 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq32
                                         have qq69 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq68
                                         have qq70 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq68) (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ qq39)
                                         have qq71 := @RankCircuits.Cash.Proof.right0 _ qq3 _ _ _ _ _ qq69 qq70
                                         have qq72 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq67 qq71
                                         have qq73 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have qq74 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have qq75 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq73 qq74 qq30
                                         have qq76 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq39 (⟨0, 20, 0⟩) (⟨20, 0, 0⟩) rfl
                                         have qq77 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq75 qq76 qq30
                                         have qq78 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ qq72 qq77
                                         have qq79 := @RankCircuits.Cash.Proof.azl ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq33) qq61)
                                         have qq80 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq78 qq79
                                         have qq82 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨50000, 0, 0⟩) rfl
                                         have qq83 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨20, 0, 0⟩) (⟨50000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq39) rfl
                                         have qq84 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨50000, 0, 0⟩) (⟨0, 50000, 0⟩) qq7 rfl
                                         have qq85 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨50000, 0, 0⟩) (⟨50000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq32) rfl
                                         have qq86 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 50000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000, 0, 0⟩ qq32)
                                         have qq87 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq84 qq85 qq86
                                         let qq88 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1000000, n := nat_lit 0, d := nat_lit 0 } qq39
                                         have qq89 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 50000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                           ⟨50000, 0, 0⟩ qq32)) qq88
                                         have qq90 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq87 qq83 qq89
                                         have qq92 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 T.h) qq64
                                         have qq93 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq18) qq68
                                         have qq94 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 T.q) qq92 qq93
                                         have qq95 := @RankCircuits.Cash.Proof.certify _ qq3 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq94 (And.left (And.right q))
                                         have qq96 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨50000000000, 0, 0⟩) (⟨0, 50000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq32) rfl
                                         have qq97 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨50000000000, 0, 0⟩) (⟨50000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq18) rfl
                                         let qq98 := RankCircuits.Cash.Proof.leaf { p := nat_lit 50000000000, n := nat_lit 0, d := nat_lit 0 } qq18
                                         have qq99 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 50000000000, 0⟩ qq32) qq98
                                         have qq100 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq96 qq97 qq99
                                         have qq101 := @RankCircuits.Cash.Proof.hmul _ qq3 _ _ _ _ _ qq95 qq43 qq100
                                         have qq102 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq32 (⟨50000, 0, 0⟩) (⟨0, 50000000000, 0⟩) (⟨0, 49999950000, 0⟩) rfl
                                         have qq103 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 50000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 49999950000, 0⟩ qq32)
                                         have qq104 := @RankCircuits.Cash.Proof.left1 _ qq3 _ _ _ _ _ qq102 qq103
                                         have qq105 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 50000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                           ⟨0, 49999950000, 0⟩ qq32)) (RankCircuits.Cash.Proof.node qq88 qq98)
                                         have qq106 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq104 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq88 qq98) qq105
                                         have qq108 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 RankCircuits.Cash.Proof.eps (⟨50000, 0, 0⟩) (⟨0, 50000, 0⟩) rfl
                                         have qq109 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq32 (⟨49999949999, 0, 0⟩) (⟨0, 49999950000, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have qq110 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq108 qq109 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq68)
                                         have qq111 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq18 (⟨0, 50000000000, 0⟩) (⟨50000000000, 0, 0⟩) rfl
                                         have qq112 := @RankCircuits.Cash.Proof.right1 ℝ qq3 qq88 qq98 (RankCircuits.Cash.Proof.leaf ⟨0, 50000000000, 0⟩ qq18) RankCircuits.Cash.Proof.z qq88 qq111 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq88)
                                         have qq113 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq110 qq112 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq68 qq88)
                                         have qq115 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq39 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                         have qq116 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq64 qq115 qq30
                                         have qq118 := fun (qq1 : ¬0 < 1 - (1 + 20 * T.q) * T.h) => have qq81 := (@RankCircuits.Cash.Proof.certify _ qq3 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq80
                                           (@RankCircuits.Cash.Proof.negLT ℝ _ _ _ qq1) :); have qq91 := (@RankCircuits.Cash.Proof.hmul _ qq3 _ _ _ _ _ qq81 qq82 qq90 :);
                                           have qq107 := (@RankCircuits.Cash.Proof.hadd _ qq3 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq91 qq101 qq106 :);
                                           have qq114 := (@RankCircuits.Cash.Proof.hadd _ qq3 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq55 qq107 qq113 :);
                                           have qq117 := (@RankCircuits.Cash.Proof.hadd _ qq3 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq42 qq114 qq116 :); (@RankCircuits.Cash.Proof.hfalse _ qq3 qq117 :)
                                         exact Classical.byContradiction qq118)
    have e : 1 < (1+T.step)*(1-(1+20*T.q)*T.h) := by
      have w : (1+100*T.q)*(1+20*T.q)*T.h ≤ 4*T.q :=
        mul_le_mul (by (set_option backward.isDefEq.respectTransparency false in
                        have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                        have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                        have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                        let qq5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                        have qq6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                        have qq7 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                        have qq8 := @RankCircuits.Cash.Proof.normPowOne _ qq5 _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq5 10)
                        have qq9 := @RankCircuits.Cash.Proof.epsL ℝ qq5 RankCircuits.Cash.Proof.eps
                        have qq10 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq9 rfl
                        have qq11 := @RankCircuits.Cash.Proof.powDouble _ qq5 _ _ _ _ qq8 qq10
                        have qq12 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) qq9 rfl
                        have qq13 := @RankCircuits.Cash.Proof.powSucc _ qq5 _ _ _ _ _ qq11 (@RankCircuits.Cash.Proof.normNat ℝ qq5 10) qq12
                        have qq14 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq9 rfl
                        have qq15 := @RankCircuits.Cash.Proof.powDouble _ qq5 _ _ _ _ qq13 qq14
                        have qq16 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq9 rfl
                        have qq17 := @RankCircuits.Cash.Proof.invConst _ qq5 _ _ _ qq15 qq16
                        have qq18 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq9 rfl
                        have qq19 := @RankCircuits.Cash.Proof.normMul _ qq5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq5) qq17 qq18
                        let qq20 := RankCircuits.Cash.Proof.pre T.q (nat_lit 1) RankCircuits.Cash.Proof.eps
                        have qq21 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 qq20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have qq22 := @RankCircuits.Cash.Proof.normNeg _ qq5 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq5 T.q) qq21
                        let qq23 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq20
                        have qq24 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) qq23
                        have qq25 := @RankCircuits.Cash.Proof.normSub _ qq5 _ _ _ _ _ (Eq.trans qq7 qq19) qq22 qq24
                        have qq26 := @RankCircuits.Cash.Proof.certify _ qq5 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq25 (And.right (And.right (And.right (And.right q))))
                        have qq27 := @RankCircuits.Cash.Proof.hpos ℝ qq5 (⟨1000000, 0, 0⟩) rfl
                        have qq28 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq9 rfl
                        have qq29 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq5 qq20) rfl
                        have qq30 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq20)
                        have qq31 := @RankCircuits.Cash.Proof.mulL _ qq5 _ _ _ _ _ _ qq28 qq29 qq30
                        have qq32 := @RankCircuits.Cash.Proof.hmul _ qq5 _ _ _ _ _ qq26 qq27 qq31
                        let qq33 := RankCircuits.Cash.Proof.pre T.h (nat_lit 1) RankCircuits.Cash.Proof.eps
                        have qq34 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 qq33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have qq35 := @RankCircuits.Cash.Proof.normNeg _ qq5 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq5 T.h) qq34
                        let qq36 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq20
                        let qq37 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq33
                        have qq38 := @RankCircuits.Cash.Proof.normSub _ qq5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq5 T.q) qq35 (@RankCircuits.Cash.Proof.ajs ℝ qq5 qq36 qq37)
                        have qq39 := @RankCircuits.Cash.Proof.certify _ qq5 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq38 (And.left (And.right q))
                        have qq40 := @RankCircuits.Cash.Proof.preL _ qq5 T.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq5 qq33)
                        have qq41 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) qq40 rfl
                        have qq42 := @RankCircuits.Cash.Proof.preB _ qq5 T.q _ _ _ 1 1 qq9
                        have qq43 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) qq42 rfl
                        let qq44 := RankCircuits.Cash.Proof.pre T.q (nat_lit 1) qq33
                        let qq45 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1000000, n := nat_lit 0, d := nat_lit 0 } qq44
                        let qq46 := RankCircuits.Cash.Proof.pre T.q (nat_lit 2) RankCircuits.Cash.Proof.eps
                        let qq47 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1000000, d := nat_lit 0 } qq46
                        have qq48 := @RankCircuits.Cash.Proof.mulR _ qq5 _ _ _ _ _ _ qq41 qq43 (@RankCircuits.Cash.Proof.ajs ℝ qq5 qq45 qq47)
                        have qq49 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq5 qq33) rfl
                        have qq50 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq5 qq20) rfl
                        have qq51 := @RankCircuits.Cash.Proof.mulR _ qq5 _ _ _ _ _ _ qq49 qq50 (@RankCircuits.Cash.Proof.aj ℝ qq5 qq37 qq36)
                        let qq52 := RankCircuits.Cash.Proof.node qq37 qq47
                        let qq53 := RankCircuits.Cash.Proof.node qq45 qq36
                        have qq54 := @RankCircuits.Cash.Proof.both _ qq5 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq5 qq37 qq47) (@RankCircuits.Cash.Proof.ajs ℝ qq5 qq36 qq45) (@RankCircuits.Cash.Proof.aj ℝ qq5 qq52 qq53)
                        have qq55 := @RankCircuits.Cash.Proof.mulL _ qq5 _ _ _ _ _ _ qq51 qq48 qq54
                        have qq56 := @RankCircuits.Cash.Proof.hmul _ qq5 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq32 qq39 qq55
                        have qq57 := @RankCircuits.Cash.Proof.azl ℝ qq5 RankCircuits.Cash.Proof.z
                        have qq58 := @RankCircuits.Cash.Proof.normNeg _ qq5 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq5) qq57
                        let qq59 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq33
                        have qq60 := @RankCircuits.Cash.Proof.normSub _ qq5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq5 T.h) qq58 (@RankCircuits.Cash.Proof.azr ℝ qq5 qq59)
                        have qq61 := @RankCircuits.Cash.Proof.certify _ qq5 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq60 (And.left q)
                        have qq62 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq5 qq33) rfl
                        have qq63 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) qq40 rfl
                        let qq64 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1000000, d := nat_lit 0 } qq44
                        have qq65 := @RankCircuits.Cash.Proof.mulL _ qq5 _ _ _ _ _ _ qq62 qq63 (@RankCircuits.Cash.Proof.aj ℝ qq5 qq59 qq64)
                        have qq66 := @RankCircuits.Cash.Proof.hmul _ qq5 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq32 qq61 qq65
                        have qq67 := @RankCircuits.Cash.Proof.hpos ℝ qq5 (⟨1499940000, 0, 0⟩) rfl
                        have qq68 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1, 0, 0⟩) (⟨1499940000, 0, 0⟩) (⟨1499940000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq5 qq33) rfl
                        have qq69 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨0, 1000000, 0⟩) (⟨1499940000, 0, 0⟩) (⟨0, 1499940000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq5 qq44) rfl
                        let qq70 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1499940000, n := nat_lit 0, d := nat_lit 0 } qq33
                        let qq71 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1499940000000000, d := nat_lit 0 } qq44
                        have qq72 := @RankCircuits.Cash.Proof.mulL _ qq5 _ _ _ _ _ _ qq68 qq69 (@RankCircuits.Cash.Proof.aj ℝ qq5 qq70 qq71)
                        have qq73 := @RankCircuits.Cash.Proof.hmul _ qq5 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq66 qq67 qq72
                        have qq74 := @RankCircuits.Cash.Proof.hpos ℝ qq5 (⟨1500000000, 0, 0⟩) rfl
                        have qq75 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1, 0, 999999⟩) (⟨1500000000, 0, 0⟩) (⟨1500, 0, 0⟩) qq9 rfl
                        have qq76 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨0, 1, 0⟩) (⟨1500000000, 0, 0⟩) (⟨0, 1500000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq5 qq20) rfl
                        let qq77 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1500000000, d := nat_lit 0 } qq20
                        have qq78 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨1500, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq77
                        have qq79 := @RankCircuits.Cash.Proof.mulL _ qq5 _ _ _ _ _ _ qq75 qq76 qq78
                        have qq80 := @RankCircuits.Cash.Proof.hmul _ qq5 _ _ _ _ _ qq26 qq74 qq79
                        have qq81 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨1500, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq70
                        let qq82 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1500, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) qq70
                        have qq83 := @RankCircuits.Cash.Proof.aj ℝ qq5 qq82 (RankCircuits.Cash.Proof.node qq71 qq77)
                        have qq84 := @RankCircuits.Cash.Proof.both _ qq5 _ _ _ _ _ _ _ qq81 (@RankCircuits.Cash.Proof.ajs ℝ qq5 qq77 qq71) qq83
                        have qq85 := @RankCircuits.Cash.Proof.hadd _ qq5 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq80 qq73 qq84
                        have qq86 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq40 rfl
                        have qq87 := @RankCircuits.Cash.Proof.right0 _ qq5 _ _ _ _ _ qq34 (@RankCircuits.Cash.Proof.azl ℝ qq5 qq36)
                        have qq88 := @RankCircuits.Cash.Proof.hadd _ qq5 _ _ _ _ _ qq61 qq39 qq87
                        have qq89 := @RankCircuits.Cash.Proof.hmul _ qq5 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq88 qq61 qq86
                        have qq90 := @RankCircuits.Cash.Proof.hpos ℝ qq5 (⟨1499939999000000, 0, 0⟩) rfl
                        have qq91 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1, 0, 0⟩) (⟨1499939999000000, 0, 0⟩) (⟨1499939999000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq5 qq44) rfl
                        have qq92 := @RankCircuits.Cash.Proof.hmul _ qq5 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq89 qq90 qq91
                        have qq93 := @RankCircuits.Cash.Proof.aLeaf ℝ qq5 qq44 (⟨0, 1499940000000000, 0⟩) (⟨1499939999000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                        let qq94 := RankCircuits.Cash.Proof.node qq64 qq77
                        have qq95 := @RankCircuits.Cash.Proof.left0 ℝ qq5 qq71 qq77 (RankCircuits.Cash.Proof.leaf ⟨1499939999000000, 0, 0⟩ qq44) qq64 qq94 qq93 (@RankCircuits.Cash.Proof.aj ℝ qq5 qq64 qq77)
                        have qq96 := @RankCircuits.Cash.Proof.left1 _ qq5 _ _ _ _ _ qq95 (@RankCircuits.Cash.Proof.aj ℝ qq5 qq82 qq94)
                        have qq97 := @RankCircuits.Cash.Proof.hadd _ qq5 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq85 qq92 qq96
                        have qq98 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq5 qq20) rfl
                        have qq99 := @RankCircuits.Cash.Proof.normMul _ qq5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq5 100) (@RankCircuits.Cash.Proof.normAtom ℝ qq5 T.q) qq98
                        have qq100 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ qq20)
                        have qq101 := @RankCircuits.Cash.Proof.normAdd _ qq5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq5) qq99 qq100
                        have qq102 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq5 qq20) rfl
                        have qq103 := @RankCircuits.Cash.Proof.normMul _ qq5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq5 20) (@RankCircuits.Cash.Proof.normAtom ℝ qq5 T.q) qq102
                        have qq104 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ qq20)
                        have qq105 := @RankCircuits.Cash.Proof.normAdd _ qq5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq5) qq103 qq104
                        have qq106 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq9 rfl
                        have qq107 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq5 qq20) rfl
                        have qq108 := @RankCircuits.Cash.Proof.mulR _ qq5 _ _ _ _ _ _ qq106 qq107 qq104
                        have qq109 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq5 qq20) rfl
                        have qq110 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨100, 0, 0⟩) (⟨20, 0, 0⟩) (⟨2000, 0, 0⟩) qq42 rfl
                        let qq111 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2000, n := nat_lit 0, d := nat_lit 0 } qq46
                        have qq112 := @RankCircuits.Cash.Proof.ajs ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ qq20) qq111
                        have qq113 := @RankCircuits.Cash.Proof.mulR _ qq5 _ _ _ _ _ _ qq109 qq110 qq112
                        have qq114 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq111
                        have qq115 := @RankCircuits.Cash.Proof.aLeaf ℝ qq5 qq20 (⟨20, 0, 0⟩) (⟨100, 0, 0⟩) (⟨120, 0, 0⟩) rfl
                        have qq116 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq111) (RankCircuits.Cash.Proof.leaf ⟨120, 0, 0⟩ qq20)
                        have qq117 := @RankCircuits.Cash.Proof.both _ qq5 _ _ _ _ _ _ _ qq114 qq115 qq116
                        have qq118 := @RankCircuits.Cash.Proof.mulL _ qq5 _ _ _ _ _ _ qq108 qq113 qq117
                        have qq119 := @RankCircuits.Cash.Proof.normMul _ qq5 _ _ _ _ _ qq101 qq105 qq118
                        have qq120 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 RankCircuits.Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                        have qq121 := @RankCircuits.Cash.Proof.normNeg _ qq5 _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq5 4) qq120
                        have qq122 := @RankCircuits.Cash.Proof.aLeaf ℝ qq5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 3, 0⟩) rfl
                        have qq123 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ RankCircuits.Cash.Proof.eps) qq111
                        have qq124 := @RankCircuits.Cash.Proof.left0 _ qq5 _ _ _ _ _ qq122 qq123
                        have qq125 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ RankCircuits.Cash.Proof.eps) qq111) (RankCircuits.Cash.Proof.leaf ⟨120, 0, 0⟩ qq20)
                        have qq126 := @RankCircuits.Cash.Proof.left0 _ qq5 _ _ _ _ _ qq124 qq125
                        have qq127 := @RankCircuits.Cash.Proof.normSub _ qq5 _ _ _ _ _ qq119 qq121 qq126
                        have qq129 := @RankCircuits.Cash.Proof.hpos ℝ qq5 (⟨500, 0, 0⟩) rfl
                        have qq130 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨120, 0, 0⟩) (⟨500, 0, 0⟩) (⟨60000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq5 qq20) rfl
                        have qq131 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨0, 3, 0⟩) (⟨500, 0, 0⟩) (⟨0, 1500, 0⟩) qq9 rfl
                        have qq132 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨2000, 0, 0⟩) (⟨500, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq5 qq46) rfl
                        let qq133 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1000000, n := nat_lit 0, d := nat_lit 0 } qq46
                        have qq134 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨0, 1500, 0⟩ RankCircuits.Cash.Proof.eps) qq133
                        have qq135 := @RankCircuits.Cash.Proof.mulL _ qq5 _ _ _ _ _ _ qq131 qq132 qq134
                        have qq136 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1500, 0⟩ RankCircuits.Cash.Proof.eps) qq133) (RankCircuits.Cash.Proof.leaf ⟨60000, 0, 0⟩ qq20)
                        have qq137 := @RankCircuits.Cash.Proof.mulL _ qq5 _ _ _ _ _ _ qq135 qq130 qq136
                        have qq139 := @RankCircuits.Cash.Proof.hpos ℝ qq5 (⟨1499939999, 0, 0⟩) rfl
                        have qq140 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨0, 1, 0⟩) (⟨1499939999, 0, 0⟩) (⟨0, 1499939999, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq5 qq33) rfl
                        have qq141 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1, 0, 0⟩) (⟨1499939999, 0, 0⟩) (⟨1499939999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq5 qq20) rfl
                        let qq142 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1499939999, d := nat_lit 0 } qq33
                        have qq143 := @RankCircuits.Cash.Proof.aj ℝ qq5 qq142 (RankCircuits.Cash.Proof.leaf ⟨1499939999, 0, 0⟩ qq20)
                        have qq144 := @RankCircuits.Cash.Proof.mulL _ qq5 _ _ _ _ _ _ qq140 qq141 qq143
                        have qq145 := @RankCircuits.Cash.Proof.hmul _ qq5 _ _ _ _ _ qq39 qq139 qq144
                        have qq146 := @RankCircuits.Cash.Proof.aLeaf ℝ qq5 qq20 (⟨60000, 0, 0⟩) (⟨1499939999, 0, 0⟩) (⟨1499999999, 0, 0⟩) rfl
                        let qq147 := RankCircuits.Cash.Proof.node qq142 qq133
                        have qq148 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨0, 1500, 0⟩ RankCircuits.Cash.Proof.eps) qq147
                        have qq149 := @RankCircuits.Cash.Proof.left1 _ qq5 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq5 qq133 qq142) qq148
                        have qq150 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1500, 0⟩ RankCircuits.Cash.Proof.eps) qq147) (RankCircuits.Cash.Proof.leaf ⟨1499999999, 0, 0⟩ qq20)
                        have qq151 := @RankCircuits.Cash.Proof.both _ qq5 _ _ _ _ _ _ _ qq149 qq146 qq150
                        have qq153 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 RankCircuits.Cash.Proof.eps (⟨1500, 0, 0⟩) (⟨0, 1500, 0⟩) rfl
                        have qq154 := @RankCircuits.Cash.Proof.aLeaf ℝ qq5 qq33 (⟨1499940000, 0, 0⟩) (⟨0, 1499939999, 0⟩) (⟨1, 0, 0⟩) rfl
                        have qq155 := @RankCircuits.Cash.Proof.right0 _ qq5 _ _ _ _ _ qq154 (@RankCircuits.Cash.Proof.aj ℝ qq5 qq59 qq133)
                        let qq156 := RankCircuits.Cash.Proof.node qq59 qq133
                        have qq157 := @RankCircuits.Cash.Proof.both _ qq5 _ _ _ _ _ _ _ qq153 qq155 (@RankCircuits.Cash.Proof.azl ℝ qq5 qq156)
                        have qq158 := @RankCircuits.Cash.Proof.aLeaf ℝ qq5 qq20 (⟨0, 1500000000, 0⟩) (⟨1499999999, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        let qq159 := RankCircuits.Cash.Proof.node qq64 qq23
                        have qq160 := @RankCircuits.Cash.Proof.left1 ℝ qq5 qq64 qq77 (RankCircuits.Cash.Proof.leaf ⟨1499999999, 0, 0⟩ qq20) qq23 qq159 qq158 (@RankCircuits.Cash.Proof.aj ℝ qq5 qq64 qq23)
                        have qq161 := @RankCircuits.Cash.Proof.both _ qq5 _ _ _ _ _ _ _ qq157 qq160 (@RankCircuits.Cash.Proof.aj ℝ qq5 qq156 qq159)
                        have qq163 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 qq33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have qq164 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 qq46 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                        have qq165 := @RankCircuits.Cash.Proof.both _ qq5 _ _ _ _ _ _ _ qq163 qq164 qq57
                        have qq166 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 qq44 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                        have qq167 := @RankCircuits.Cash.Proof.both _ qq5 _ _ _ _ _ _ _ qq166 qq21 qq57
                        have qq168 := @RankCircuits.Cash.Proof.both ℝ qq5 qq52 qq53 qq156 qq159 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq165 qq167 qq57
                        have qq170 := fun (qq1 : ¬(1 + 100 * T.q) * (1 + 20 * T.q) ≤ 4) => have qq128 := (@RankCircuits.Cash.Proof.certify _ qq5 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq127 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ qq1) :);
                          have qq138 := (@RankCircuits.Cash.Proof.hmul _ qq5 _ _ _ _ _ qq128 qq129 qq137 :);
                          have qq152 := (@RankCircuits.Cash.Proof.hadd _ qq5 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq138 qq145 qq151 :);
                          have qq162 := (@RankCircuits.Cash.Proof.hadd _ qq5 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq97 qq152 qq161 :);
                          have qq169 := (@RankCircuits.Cash.Proof.hadd ℝ qq5 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node qq52 qq53)
                          (RankCircuits.Cash.Proof.node qq156 qq159) RankCircuits.Cash.Proof.z qq56 qq162 qq168 :); (@RankCircuits.Cash.Proof.hfalse _ qq5 qq169 :)
                        exact Classical.byContradiction qq170)) g.h_le g.h_pos.le (by norm_num)
      unfold step
      nlinarith only [mul_pos g.q_pos g.h_pos,
        mul_le_mul_of_nonneg_right w g.h_pos.le]
    have t := (mul_lt_mul_of_pos_left e (T.c_pos j))
    rw [mul_one,← mul_assoc] at t
    have k := t.trans_le (mul_le_mul_of_nonneg_right (g.gap_aux w) f.le)
    nlinarith only [k,le_abs_self (T.c i - T.c j)]

lemma middle (i : T.Bin) {x} (hx : |x-1| ≤ 2*T.q) :
    T.c i*x ∈ Ioo (1+10*T.q) (2-10*T.q) := by
  rw [mem_Ioo]
  have q := g.tiny
  have x0 : 0 ≤ x := by (set_option backward.isDefEq.respectTransparency false in
                         let qq2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                         let qq3 := RankCircuits.Cash.Proof.pre T.q (nat_lit 1) RankCircuits.Cash.Proof.eps
                         have qq4 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq3) rfl
                         have qq5 := @RankCircuits.Cash.Proof.normMul _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq2 2) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 T.q) qq4
                         have qq6 := @RankCircuits.Cash.Proof.normAtom ℝ qq2 (|x - 1|)
                         let qq7 := RankCircuits.Cash.Proof.pre |x - OfNat.ofNat (nat_lit 1)| (nat_lit 1) RankCircuits.Cash.Proof.eps
                         have qq8 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have qq9 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ qq6 qq8
                         have qq10 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq3) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq7)
                         have qq11 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ qq5 qq9 qq10
                         have qq12 := @RankCircuits.Cash.Proof.certify _ qq2 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq11 hx
                         have qq13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                         have qq14 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                         have qq15 := @RankCircuits.Cash.Proof.normPowOne _ qq2 _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq2 10)
                         have qq16 := @RankCircuits.Cash.Proof.epsL ℝ qq2 RankCircuits.Cash.Proof.eps
                         have qq17 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq16 rfl
                         have qq18 := @RankCircuits.Cash.Proof.powDouble _ qq2 _ _ _ _ qq15 qq17
                         have qq19 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) qq16 rfl
                         have qq20 := @RankCircuits.Cash.Proof.powSucc _ qq2 _ _ _ _ _ qq18 (@RankCircuits.Cash.Proof.normNat ℝ qq2 10) qq19
                         have qq21 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq16 rfl
                         have qq22 := @RankCircuits.Cash.Proof.powDouble _ qq2 _ _ _ _ qq20 qq21
                         have qq23 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq16 rfl
                         have qq24 := @RankCircuits.Cash.Proof.invConst _ qq2 _ _ _ qq22 qq23
                         have qq25 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq16 rfl
                         have qq26 := @RankCircuits.Cash.Proof.normMul _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq24 qq25
                         have qq27 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have qq28 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 T.q) qq27
                         have qq29 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq3)
                         have qq30 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ (Eq.trans qq14 qq26) qq28 qq29
                         have qq31 := @RankCircuits.Cash.Proof.certify _ qq2 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq30 (And.right (And.right (And.right (And.right q))))
                         have qq32 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨1000000, 0, 0⟩) rfl
                         have qq33 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq16 rfl
                         have qq34 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq3) rfl
                         have qq35 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq3)
                         have qq36 := @RankCircuits.Cash.Proof.mulL _ qq2 _ _ _ _ _ _ qq33 qq34 qq35
                         have qq37 := @RankCircuits.Cash.Proof.hmul _ qq2 _ _ _ _ _ qq31 qq32 qq36
                         let qq38 := RankCircuits.Cash.Proof.pre T.h (nat_lit 1) RankCircuits.Cash.Proof.eps
                         have qq39 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have qq40 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 T.h) qq39
                         have qq41 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq3) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq38)
                         have qq42 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 T.q) qq40 qq41
                         have qq43 := @RankCircuits.Cash.Proof.certify _ qq2 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq42 (And.left (And.right q))
                         have qq44 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨999998, 0, 0⟩) rfl
                         have qq45 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨999998, 0, 0⟩) (⟨999998, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq3) rfl
                         have qq46 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨0, 1, 0⟩) (⟨999998, 0, 0⟩) (⟨0, 999998, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq38) rfl
                         let qq47 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 999998, d := nat_lit 0 } qq38
                         have qq48 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨999998, 0, 0⟩ qq3) qq47
                         have qq49 := @RankCircuits.Cash.Proof.mulL _ qq2 _ _ _ _ _ _ qq45 qq46 qq48
                         have qq50 := @RankCircuits.Cash.Proof.hmul _ qq2 _ _ _ _ _ qq43 qq44 qq49
                         have qq51 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq3 (⟨0, 1000000, 0⟩) (⟨999998, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                         let qq52 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } qq3
                         have qq53 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq52
                         have qq54 := @RankCircuits.Cash.Proof.left1 _ qq2 _ _ _ _ _ qq51 qq53
                         let qq55 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) qq52
                         have qq56 := @RankCircuits.Cash.Proof.right0 _ qq2 _ _ _ _ _ qq54 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq55 qq47)
                         have qq57 := @RankCircuits.Cash.Proof.hadd _ qq2 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq37 qq50 qq56
                         have qq58 := @RankCircuits.Cash.Proof.azl ℝ qq2 RankCircuits.Cash.Proof.z
                         have qq59 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq58
                         have qq60 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq38)
                         have qq61 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 T.h) qq59 qq60
                         have qq62 := @RankCircuits.Cash.Proof.certify _ qq2 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq61 (And.left q)
                         have qq63 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨999998, 0, 0⟩) (⟨999998, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq38) rfl
                         have qq64 := @RankCircuits.Cash.Proof.hmul _ qq2 _ _ _ _ _ qq62 qq44 qq63
                         have qq65 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq38 (⟨0, 999998, 0⟩) (⟨999998, 0, 0⟩) rfl
                         have qq66 := @RankCircuits.Cash.Proof.left1 ℝ qq2 qq55 qq47 (RankCircuits.Cash.Proof.leaf ⟨999998, 0, 0⟩ qq38) RankCircuits.Cash.Proof.z qq55 qq65 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq55)
                         have qq67 := @RankCircuits.Cash.Proof.hadd ℝ qq2 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node qq55 qq47) (RankCircuits.Cash.Proof.leaf
                           ⟨999998, 0, 0⟩ qq38) qq55 qq57 qq64 qq66
                         have qq68 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have qq69 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 x) qq68
                         let qq70 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } (RankCircuits.Cash.Proof.pre x (nat_lit 1) RankCircuits.Cash.Proof.eps)
                         have qq71 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq69 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq70)
                         have qq73 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have qq74 := @RankCircuits.Cash.Proof.both _ qq2 _ _ _ _ _ _ _ qq73 qq68 qq58
                         have qq75 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have qq76 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq75
                         let qq77 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (RankCircuits.Cash.Proof.pre x (nat_lit 1) RankCircuits.Cash.Proof.eps)
                         have qq78 := @RankCircuits.Cash.Proof.ajs ℝ qq2 qq77 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                         have qq79 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 x) qq76 qq78
                         have qq80 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ qq79 qq74
                         have qq81 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have qq82 := @RankCircuits.Cash.Proof.both _ qq2 _ _ _ _ _ _ _ qq75 qq81 qq58
                         have qq83 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ qq80 qq82
                         let qq84 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq7
                         let qq85 := RankCircuits.Cash.Proof.node qq77 qq84
                         have qq86 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq85
                         have qq87 := @RankCircuits.Cash.Proof.right1 _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq84 qq77) qq86
                         have qq88 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ qq6 qq83 qq87
                         have qq89 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ qq2 (x - 1))
                         have qq90 := @RankCircuits.Cash.Proof.certify _ qq2 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq88 (And.left (And.right qq89))
                         have qq91 := @RankCircuits.Cash.Proof.right0 ℝ qq2 qq77 qq84 qq70 RankCircuits.Cash.Proof.z qq84 qq81 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq84)
                         have qq92 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq84
                         have qq93 := @RankCircuits.Cash.Proof.right1 ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq85 qq70 qq84 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                           ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq84) qq91 qq92
                         have qq95 := @RankCircuits.Cash.Proof.left0 _ qq2 _ _ _ _ _ qq75 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq52)
                         have qq96 := @RankCircuits.Cash.Proof.right0 ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq84 qq55 qq52 (RankCircuits.Cash.Proof.node qq52 qq84) qq95
                           (@RankCircuits.Cash.Proof.aj ℝ qq2 qq52 qq84)
                         have qq98 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq3 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                         have qq99 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have qq100 := @RankCircuits.Cash.Proof.both _ qq2 _ _ _ _ _ _ _ qq98 qq99 qq58
                         have qq102 := fun (qq1 : ¬0 ≤ x) => have qq72 := (@RankCircuits.Cash.Proof.certify _ qq2 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq71 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
                           have qq94 := (@RankCircuits.Cash.Proof.hadd _ qq2 _ _ _ _ _ qq72 qq90 qq93 :);
                           have qq97 := (@RankCircuits.Cash.Proof.hadd _ qq2 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq67 qq94 qq96 :);
                           have qq101 := (@RankCircuits.Cash.Proof.hadd _ qq2 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq12 qq97 qq100 :); (@RankCircuits.Cash.Proof.hfalse _ qq2 qq101 :)
                         exact Classical.byContradiction qq102)
  rw [abs_le] at hx
  constructor
  · have h := mul_le_mul (g.left i) (show 1-2*T.q ≤ x by (set_option backward.isDefEq.respectTransparency false in
                                                          have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          have qq6 := fun (qq1 : ¬1 - 2 * T.q ≤ x) => have qq3 : (x : ℝ) < (1 - 2 * T.q) := ((not_le.mp qq1) :); have qq4 : ((-(2 * T.q)) : ℝ) ≤ (x - 1) := ((And.left hx) :);
                                                            (lt_irrefl _ (by linear_combination qq3 + qq4 : (0 : ℝ) < 0) :)
                                                          exact Classical.byContradiction qq6))
      (by (set_option backward.isDefEq.respectTransparency false in
           have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
           let qq3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
           have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
           have qq5 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
           have qq6 := @RankCircuits.Cash.Proof.normPowOne _ qq3 _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 10)
           have qq7 := @RankCircuits.Cash.Proof.epsL ℝ qq3 RankCircuits.Cash.Proof.eps
           have qq8 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq7 rfl
           have qq9 := @RankCircuits.Cash.Proof.powDouble _ qq3 _ _ _ _ qq6 qq8
           have qq10 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) qq7 rfl
           have qq11 := @RankCircuits.Cash.Proof.powSucc _ qq3 _ _ _ _ _ qq9 (@RankCircuits.Cash.Proof.normNat ℝ qq3 10) qq10
           have qq12 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq7 rfl
           have qq13 := @RankCircuits.Cash.Proof.powDouble _ qq3 _ _ _ _ qq11 qq12
           have qq14 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq7 rfl
           have qq15 := @RankCircuits.Cash.Proof.invConst _ qq3 _ _ _ qq13 qq14
           have qq16 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq7 rfl
           have qq17 := @RankCircuits.Cash.Proof.normMul _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq15 qq16
           let qq18 := RankCircuits.Cash.Proof.pre T.q (nat_lit 1) RankCircuits.Cash.Proof.eps
           have qq19 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have qq20 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 T.q) qq19
           have qq21 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq18)
           have qq22 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ (Eq.trans qq5 qq17) qq20 qq21
           have qq23 := @RankCircuits.Cash.Proof.certify _ qq3 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq22 (And.right (And.right (And.right (And.right q))))
           have qq24 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl
           have qq25 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨499999, 0, 999999⟩) rfl
           have qq26 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨499999, 0, 999999⟩) (⟨499999, 0, 999999⟩) qq7 rfl
           have qq27 := @RankCircuits.Cash.Proof.hmul _ qq3 _ _ _ _ _ qq24 qq25 qq26
           have qq28 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq18) rfl
           have qq29 := @RankCircuits.Cash.Proof.normMul _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 2) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 T.q) qq28
           have qq30 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq18 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
           have qq31 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ qq29 qq30
           have qq32 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq18)
           have qq33 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq31 qq32
           have qq34 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have qq35 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq18 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
           have qq36 := @RankCircuits.Cash.Proof.azl ℝ qq3 RankCircuits.Cash.Proof.z
           have qq37 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq34 qq35 qq36
           have qq38 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ qq33 qq37
           have qq39 := @RankCircuits.Cash.Proof.azl ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq18))
           have qq40 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq38 qq39
           have qq42 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨1, 0, 1⟩) rfl
           have qq43 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq7 rfl
           have qq44 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq18) rfl
           have qq45 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq18)
           have qq46 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq43 qq44 qq45
           have qq48 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 RankCircuits.Cash.Proof.eps (⟨499999, 0, 999999⟩) (⟨0, 1, 1⟩) (⟨0, 1, 999999⟩) rfl
           have qq49 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq18)
           have qq50 := @RankCircuits.Cash.Proof.right0 _ qq3 _ _ _ _ _ qq48 qq49
           have qq52 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 RankCircuits.Cash.Proof.eps (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) rfl
           have qq53 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have qq54 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq52 qq53 qq36
           have qq56 := fun (qq1 : ¬0 ≤ 1 - 2 * T.q) => have qq41 := (@RankCircuits.Cash.Proof.certify _ qq3 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq40 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
             have qq47 := (@RankCircuits.Cash.Proof.hmul _ qq3 _ _ _ _ _ qq41 qq42 qq46 :); have qq51 := (@RankCircuits.Cash.Proof.hadd _ qq3 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq27 qq47 qq50 :);
             have qq55 := (@RankCircuits.Cash.Proof.hadd _ qq3 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq23 qq51 qq54 :); (@RankCircuits.Cash.Proof.hfalse _ qq3 qq55 :)
           exact Classical.byContradiction qq56)) (T.c_pos i).le
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     let qq3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let qq4 := RankCircuits.Cash.Proof.pre T.h (nat_lit 1) RankCircuits.Cash.Proof.eps
     have qq5 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq6 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 T.h) qq5
     let qq7 := RankCircuits.Cash.Proof.pre T.q (nat_lit 1) RankCircuits.Cash.Proof.eps
     let qq8 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq7
     have qq9 := @RankCircuits.Cash.Proof.aj ℝ qq3 qq8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq4)
     have qq10 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 T.q) qq6 qq9
     have qq11 := @RankCircuits.Cash.Proof.certify _ qq3 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq10 (And.left (And.right q))
     have qq12 := @RankCircuits.Cash.Proof.azl ℝ qq3 RankCircuits.Cash.Proof.z
     have qq13 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq12
     have qq14 := @RankCircuits.Cash.Proof.azr ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq4)
     have qq15 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 T.h) qq13 qq14
     have qq16 := @RankCircuits.Cash.Proof.certify _ qq3 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq15 (And.left q)
     have qq17 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq18 := @RankCircuits.Cash.Proof.left1 _ qq3 _ _ _ _ _ qq17 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq8)
     have qq19 := @RankCircuits.Cash.Proof.hadd _ qq3 _ _ _ _ _ qq11 qq16 qq18
     have qq20 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
     have qq21 := @RankCircuits.Cash.Proof.normPowOne _ qq3 _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 10)
     have qq22 := @RankCircuits.Cash.Proof.epsL ℝ qq3 RankCircuits.Cash.Proof.eps
     have qq23 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq22 rfl
     have qq24 := @RankCircuits.Cash.Proof.powDouble _ qq3 _ _ _ _ qq21 qq23
     have qq25 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) qq22 rfl
     have qq26 := @RankCircuits.Cash.Proof.powSucc _ qq3 _ _ _ _ _ qq24 (@RankCircuits.Cash.Proof.normNat ℝ qq3 10) qq25
     have qq27 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq22 rfl
     have qq28 := @RankCircuits.Cash.Proof.powDouble _ qq3 _ _ _ _ qq26 qq27
     have qq29 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq22 rfl
     have qq30 := @RankCircuits.Cash.Proof.invConst _ qq3 _ _ _ qq28 qq29
     have qq31 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq22 rfl
     have qq32 := @RankCircuits.Cash.Proof.normMul _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq30 qq31
     have qq33 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq34 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 T.q) qq33
     let qq35 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq7
     have qq36 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) qq35
     have qq37 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ (Eq.trans qq20 qq32) qq34 qq36
     have qq38 := @RankCircuits.Cash.Proof.certify _ qq3 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq37 (And.right (And.right (And.right (And.right q))))
     have qq39 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨1000000, 0, 0⟩) rfl
     have qq40 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq22 rfl
     have qq41 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq7) rfl
     have qq42 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq7)
     have qq43 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq40 qq41 qq42
     have qq44 := @RankCircuits.Cash.Proof.hmul _ qq3 _ _ _ _ _ qq38 qq39 qq43
     have qq45 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq7) rfl
     have qq46 := @RankCircuits.Cash.Proof.preB _ qq3 T.q _ _ _ 1 1 qq22
     have qq47 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) qq46 rfl
     let qq48 := RankCircuits.Cash.Proof.pre T.q (nat_lit 2) RankCircuits.Cash.Proof.eps
     have qq49 := @RankCircuits.Cash.Proof.ajs ℝ qq3 qq8 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq48)
     have qq50 := @RankCircuits.Cash.Proof.mulR _ qq3 _ _ _ _ _ _ qq45 qq47 qq49
     have qq51 := @RankCircuits.Cash.Proof.hmul _ qq3 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq19 qq44 qq50
     have qq52 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq7) rfl
     have qq53 := @RankCircuits.Cash.Proof.normMul _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 10) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 T.q) qq52
     have qq54 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ qq7)
     have qq55 := @RankCircuits.Cash.Proof.normAdd _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq53 qq54
     have qq56 := @RankCircuits.Cash.Proof.epsL ℝ qq3 (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps)
     have qq57 := @RankCircuits.Cash.Proof.preL _ qq3 (c T i) _ _ _ 1 qq56
     have qq58 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq57 rfl
     have qq59 := @RankCircuits.Cash.Proof.normMul _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (c T i)) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 x) qq58
     let qq60 := RankCircuits.Cash.Proof.pre (c T i) (nat_lit 1) (RankCircuits.Cash.Proof.pre x (nat_lit 1) RankCircuits.Cash.Proof.eps)
     have qq61 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq62 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ qq59 qq61
     have qq63 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ qq7)) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ qq60)
     have qq64 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ qq55 qq62 qq63
     have qq66 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨1, 0, 19⟩) rfl
     have qq67 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq60) rfl
     have qq68 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) qq22 rfl
     have qq69 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq7) rfl
     have qq70 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 19⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq7)
     have qq71 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq68 qq69 qq70
     have qq72 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 19⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq7)) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 19⟩ qq60)
     have qq73 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq71 qq67 qq72
     have qq75 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq7) rfl
     have qq76 := @RankCircuits.Cash.Proof.normMul _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 2) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 T.q) qq75
     have qq77 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq7 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have qq78 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ qq76 qq77
     have qq79 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq7)
     have qq80 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq78 qq79
     have qq81 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq7) rfl
     have qq82 := @RankCircuits.Cash.Proof.normMul _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 32) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 T.q) qq81
     have qq83 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ qq7)
     have qq84 := @RankCircuits.Cash.Proof.normAdd _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq82 qq83
     have qq85 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq22 rfl
     have qq86 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq7) rfl
     have qq87 := @RankCircuits.Cash.Proof.mulR _ qq3 _ _ _ _ _ _ qq85 qq86 qq79
     have qq88 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq7) rfl
     have qq89 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨32, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 64, 0⟩) qq46 rfl
     let qq90 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 64, d := nat_lit 0 } qq48
     have qq91 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ qq7) qq90
     have qq92 := @RankCircuits.Cash.Proof.mulR _ qq3 _ _ _ _ _ _ qq88 qq89 qq91
     have qq93 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq90
     have qq94 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq7 (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨30, 0, 0⟩) rfl
     have qq95 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq90) (RankCircuits.Cash.Proof.leaf ⟨30, 0, 0⟩ qq7)
     have qq96 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq93 qq94 qq95
     have qq97 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq87 qq92 qq96
     have qq98 := @RankCircuits.Cash.Proof.normMul _ qq3 _ _ _ _ _ qq84 qq80 qq97
     have qq99 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq100 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq48 (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
     have qq101 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq99 qq100 qq12
     have qq102 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq7 (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) rfl
     have qq103 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq101 qq102 qq12
     have qq104 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ qq98 qq103
     have qq105 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq60) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       (RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ qq48)) (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ qq7))
     have qq106 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ qq59 qq104 qq105
     have qq107 := @RankCircuits.Cash.Proof.certify _ qq3 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq106 h
     have qq108 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 30, 0⟩) (⟨1, 0, 19⟩) (⟨0, 3, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq7) rfl
     have qq109 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) qq22 rfl
     have qq110 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨64, 0, 0⟩) (⟨1, 0, 19⟩) (⟨16, 0, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq48) rfl
     have qq111 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 19⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨16, 0, 4⟩ qq48)
     have qq112 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq109 qq110 qq111
     let qq113 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 19 } RankCircuits.Cash.Proof.eps)
       (RankCircuits.Cash.Proof.leaf { p := nat_lit 16, n := nat_lit 0, d := nat_lit 4 } qq48)
     let qq114 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 3, d := nat_lit 1 } qq7
     have qq115 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq112 qq108 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq113 qq114)
     have qq116 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq60) rfl
     let qq117 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 19 } qq60
     have qq118 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq113 qq114) qq117
     have qq119 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq115 qq116 qq118
     have qq120 := @RankCircuits.Cash.Proof.hmul _ qq3 _ _ _ _ _ qq107 qq66 qq119
     have qq121 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq46 rfl
     have qq122 := @RankCircuits.Cash.Proof.hmul _ qq3 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq19 qq19 qq121
     have qq123 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨4999984, 0, 4⟩) rfl
     have qq124 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨4999984, 0, 4⟩) (⟨4999984, 0, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq48) rfl
     have qq125 := @RankCircuits.Cash.Proof.hmul _ qq3 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq122 qq123 qq124
     have qq126 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq48 (⟨16, 0, 4⟩) (⟨4999984, 0, 4⟩) (⟨1000000, 0, 0⟩) rfl
     let qq127 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1000000, n := nat_lit 0, d := nat_lit 0 } qq48
     have qq128 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 19⟩ RankCircuits.Cash.Proof.eps) qq127
     have qq129 := @RankCircuits.Cash.Proof.left1 _ qq3 _ _ _ _ _ qq126 qq128
     let qq130 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 19 } RankCircuits.Cash.Proof.eps) qq127
     have qq131 := @RankCircuits.Cash.Proof.left0 _ qq3 _ _ _ _ _ qq129 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq130 qq114)
     have qq132 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq130 qq114) qq117
     have qq133 := @RankCircuits.Cash.Proof.left0 _ qq3 _ _ _ _ _ qq131 qq132
     have qq134 := @RankCircuits.Cash.Proof.hadd _ qq3 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq120 qq125 qq133
     have qq135 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq60 (⟨0, 1, 19⟩) (⟨1, 0, 19⟩) rfl
     have qq136 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 RankCircuits.Cash.Proof.eps (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) rfl
     have qq137 := @RankCircuits.Cash.Proof.right0 _ qq3 _ _ _ _ _ qq136 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq127)
     have qq138 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq7 (⟨1, 0, 1⟩) (⟨0, 3, 1⟩) (⟨0, 1, 0⟩) rfl
     have qq139 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq137 qq138 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq127 qq35)
     have qq140 := @RankCircuits.Cash.Proof.azr ℝ qq3 (RankCircuits.Cash.Proof.node qq127 qq35)
     have qq141 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq139 qq135 qq140
     have qq143 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq48 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have qq144 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq143 qq33 qq12
     have qq146 := fun (qq1 : ¬1 + 10 * T.q < c T i * x) => have qq65 := (@RankCircuits.Cash.Proof.certify _ qq3 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq64 (RankCircuits.Cash.Proof.negLT _ _ _ qq1) :);
       have qq74 := (@RankCircuits.Cash.Proof.hmul _ qq3 _ _ _ _ _ qq65 qq66 qq73 :); have qq142 := (@RankCircuits.Cash.Proof.hadd _ qq3 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq74 qq134 qq141 :);
       have qq145 := (@RankCircuits.Cash.Proof.hadd _ qq3 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq51 qq142 qq144 :); (@RankCircuits.Cash.Proof.hfalse _ qq3 qq145 :)
     exact Classical.byContradiction qq146)
  · have h := mul_le_mul (g.right i) (show x ≤ 1+2*T.q by (set_option backward.isDefEq.respectTransparency false in
                                                           have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           have qq6 := fun (qq1 : ¬x ≤ 1 + 2 * T.q) => have qq3 : ((x - 1) : ℝ) ≤ (2 * T.q) := ((And.right hx) :); have qq4 : ((1 + 2 * T.q) : ℝ) < x := ((not_le.mp qq1) :);
                                                             (lt_irrefl _ (by linear_combination qq3 + qq4 : (0 : ℝ) < 0) :)
                                                           exact Classical.byContradiction qq6)) x0 (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                         have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                         have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                                                                                         let qq4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                         let qq5 := RankCircuits.Cash.Proof.pre T.q (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                                                                         have qq6 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (⟨32, 0, 0⟩)
                                                                                                           (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq5) rfl
                                                                                                         have qq7 := @RankCircuits.Cash.Proof.normMul _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 32)
                                                                                                           (@RankCircuits.Cash.Proof.normAtom ℝ qq4 T.q) qq6
                                                                                                         have qq8 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq5 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                                                         have qq9 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ qq7 qq8
                                                                                                         have qq10 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                                           (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ qq5)
                                                                                                         have qq11 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 2) qq9 qq10
                                                                                                         have qq12 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                         have qq13 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq5 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                                                                         have qq14 := @RankCircuits.Cash.Proof.azl ℝ qq4 RankCircuits.Cash.Proof.z
                                                                                                         have qq15 := @RankCircuits.Cash.Proof.both _ qq4 _ _ _ _ _ _ _ qq12 qq13 qq14
                                                                                                         have qq16 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ qq11 qq15
                                                                                                         have qq17 := @RankCircuits.Cash.Proof.azl ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                                           ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ qq5))
                                                                                                         have qq18 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq4) qq16 qq17
                                                                                                         have qq20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                                         have qq21 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                                                                                                         have qq22 := @RankCircuits.Cash.Proof.normPowOne _ qq4 _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 10)
                                                                                                         have qq23 := @RankCircuits.Cash.Proof.epsL ℝ qq4 RankCircuits.Cash.Proof.eps
                                                                                                         have qq24 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq23 rfl
                                                                                                         have qq25 := @RankCircuits.Cash.Proof.powDouble _ qq4 _ _ _ _ qq22 qq24
                                                                                                         have qq26 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) qq23 rfl
                                                                                                         have qq27 := @RankCircuits.Cash.Proof.powSucc _ qq4 _ _ _ _ _ qq25 (@RankCircuits.Cash.Proof.normNat ℝ qq4 10) qq26
                                                                                                         have qq28 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq23 rfl
                                                                                                         have qq29 := @RankCircuits.Cash.Proof.powDouble _ qq4 _ _ _ _ qq27 qq28
                                                                                                         have qq30 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq23 rfl
                                                                                                         have qq31 := @RankCircuits.Cash.Proof.invConst _ qq4 _ _ _ qq29 qq30
                                                                                                         have qq32 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq23 rfl
                                                                                                         have qq33 := @RankCircuits.Cash.Proof.normMul _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) qq31 qq32
                                                                                                         have qq34 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                         have qq35 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 T.q) qq34
                                                                                                         have qq36 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps)
                                                                                                           (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq5)
                                                                                                         have qq37 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (Eq.trans qq21 qq33) qq35 qq36
                                                                                                         have qq38 := @RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq37 (And.right (And.right (And.right
                                                                                                           (And.right q))))
                                                                                                         have qq39 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨2000000, 0, 0⟩) rfl
                                                                                                         have qq40 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 999999⟩) (⟨2000000, 0, 0⟩) (⟨2, 0, 0⟩) qq23 rfl
                                                                                                         have qq41 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1, 0⟩) (⟨2000000, 0, 0⟩) (⟨0, 2000000, 0⟩)
                                                                                                           (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq5) rfl
                                                                                                         have qq42 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                                           (RankCircuits.Cash.Proof.leaf ⟨0, 2000000, 0⟩ qq5)
                                                                                                         have qq43 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq40 qq41 qq42
                                                                                                         have qq44 := @RankCircuits.Cash.Proof.hmul _ qq4 _ _ _ _ _ qq38 qq39 qq43
                                                                                                         have qq45 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq4) qq14
                                                                                                         let qq46 := RankCircuits.Cash.Proof.pre T.h (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                                                                         have qq47 := @RankCircuits.Cash.Proof.azr ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq46)
                                                                                                         have qq48 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 T.h) qq45 qq47
                                                                                                         have qq49 := @RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq48 (And.left q)
                                                                                                         have qq50 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨1999968, 0, 0⟩) rfl
                                                                                                         have qq51 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1999968, 0, 0⟩) (⟨1999968, 0, 0⟩)
                                                                                                           (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq46) rfl
                                                                                                         have qq52 := @RankCircuits.Cash.Proof.hmul _ qq4 _ _ _ _ _ qq49 qq50 qq51
                                                                                                         have qq53 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                                           (RankCircuits.Cash.Proof.leaf ⟨1999968, 0, 0⟩ qq46)
                                                                                                         have qq54 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1999968, 0, 0⟩ qq46)) (RankCircuits.Cash.Proof.leaf
                                                                                                           ⟨0, 2000000, 0⟩ qq5)
                                                                                                         have qq55 := @RankCircuits.Cash.Proof.left0 _ qq4 _ _ _ _ _ qq53 qq54
                                                                                                         have qq56 := @RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq44 qq52 qq55
                                                                                                         have qq57 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                         have qq58 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 T.h) qq57
                                                                                                         have qq59 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq5) (RankCircuits.Cash.Proof.leaf
                                                                                                           ⟨0, 1, 0⟩ qq46)
                                                                                                         have qq60 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 T.q) qq58 qq59
                                                                                                         have qq61 := @RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq60 (And.left (And.right q))
                                                                                                         have qq62 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1, 0⟩) (⟨1999968, 0, 0⟩) (⟨0, 1999968, 0⟩)
                                                                                                           (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq46) rfl
                                                                                                         have qq63 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1999968, 0, 0⟩) (⟨1999968, 0, 0⟩)
                                                                                                           (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq5) rfl
                                                                                                         have qq64 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 1999968, 0⟩ qq46) (RankCircuits.Cash.Proof.leaf
                                                                                                           ⟨1999968, 0, 0⟩ qq5)
                                                                                                         have qq65 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq62 qq63 qq64
                                                                                                         have qq66 := @RankCircuits.Cash.Proof.hmul _ qq4 _ _ _ _ _ qq61 qq50 qq65
                                                                                                         have qq67 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq46 (⟨1999968, 0, 0⟩) (⟨0, 1999968, 0⟩) rfl
                                                                                                         have qq68 := @RankCircuits.Cash.Proof.azr ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                                         have qq69 := @RankCircuits.Cash.Proof.left1 _ qq4 _ _ _ _ _ qq67 qq68
                                                                                                         have qq70 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq5 (⟨0, 2000000, 0⟩) (⟨1999968, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                                                         have qq71 := @RankCircuits.Cash.Proof.both _ qq4 _ _ _ _ _ _ _ qq69 qq70 qq10
                                                                                                         have qq72 := @RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq56 qq66 qq71
                                                                                                         have qq73 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                         have qq74 := @RankCircuits.Cash.Proof.both _ qq4 _ _ _ _ _ _ _ qq73 qq8 qq14
                                                                                                         have qq76 := fun (qq1 : ¬0 ≤ 2 - 32 * T.q) =>
                                                                                                           have qq19 := (@RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq18
                                                                                                           (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
                                                                                                           have qq75 := (@RankCircuits.Cash.Proof.hadd _ qq4 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq19 qq72 qq74 :);
                                                                                                           (@RankCircuits.Cash.Proof.hfalse _ qq4 qq75 :)
                                                                                                         exact Classical.byContradiction qq76))
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     let qq4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let qq5 := RankCircuits.Cash.Proof.pre T.h (nat_lit 1) RankCircuits.Cash.Proof.eps
     have qq6 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq7 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 T.h) qq6
     let qq8 := RankCircuits.Cash.Proof.pre T.q (nat_lit 1) RankCircuits.Cash.Proof.eps
     let qq9 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq8
     have qq10 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq5)
     have qq11 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 T.q) qq7 qq10
     have qq12 := @RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq11 (And.left (And.right q))
     have qq13 := @RankCircuits.Cash.Proof.azl ℝ qq4 RankCircuits.Cash.Proof.z
     have qq14 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq4) qq13
     have qq15 := @RankCircuits.Cash.Proof.azr ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq5)
     have qq16 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 T.h) qq14 qq15
     have qq17 := @RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq16 (And.left q)
     have qq18 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq19 := @RankCircuits.Cash.Proof.left1 _ qq4 _ _ _ _ _ qq18 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq9)
     have qq20 := @RankCircuits.Cash.Proof.hadd _ qq4 _ _ _ _ _ qq12 qq17 qq19
     have qq21 := @RankCircuits.Cash.Proof.epsL ℝ qq4 RankCircuits.Cash.Proof.eps
     have qq22 := @RankCircuits.Cash.Proof.preB _ qq4 T.q _ _ _ 1 1 qq21
     have qq23 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq22 rfl
     have qq24 := @RankCircuits.Cash.Proof.hmul _ qq4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq20 qq20 qq23
     have qq25 := @RankCircuits.Cash.Proof.epsL ℝ qq4 (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps)
     have qq26 := @RankCircuits.Cash.Proof.preL _ qq4 (c T i) _ _ _ 1 qq25
     have qq27 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq26 rfl
     have qq28 := @RankCircuits.Cash.Proof.normMul _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 (c T i)) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 x) qq27
     have qq29 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq8) rfl
     have qq30 := @RankCircuits.Cash.Proof.normMul _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 10) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 T.q) qq29
     have qq31 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq8 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
     have qq32 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ qq30 qq31
     have qq33 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq8)
     have qq34 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 2) qq32 qq33
     have qq35 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have qq36 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq8 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
     have qq37 := @RankCircuits.Cash.Proof.both _ qq4 _ _ _ _ _ _ _ qq35 qq36 qq13
     have qq38 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ qq34 qq37
     let qq39 := RankCircuits.Cash.Proof.pre (c T i) (nat_lit 1) (RankCircuits.Cash.Proof.pre x (nat_lit 1) RankCircuits.Cash.Proof.eps)
     let qq40 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq39
     have qq41 := @RankCircuits.Cash.Proof.ajs ℝ qq4 qq40 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps)
     have qq42 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) qq40) (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ qq8)
     have qq43 := @RankCircuits.Cash.Proof.right0 _ qq4 _ _ _ _ _ qq41 qq42
     have qq44 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ qq28 qq38 qq43
     have qq46 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨1, 0, 27⟩) rfl
     have qq47 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 27⟩) (⟨5, 0, 13⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq8) rfl
     have qq48 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 27⟩) (⟨0, 1, 13⟩) qq21 rfl
     have qq49 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 27⟩) (⟨1, 0, 27⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq39) rfl
     let qq50 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 27 } qq39
     have qq51 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 13⟩ RankCircuits.Cash.Proof.eps) qq50
     have qq52 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq48 qq49 qq51
     let qq53 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 13 } RankCircuits.Cash.Proof.eps) qq50
     have qq54 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq53 (RankCircuits.Cash.Proof.leaf ⟨5, 0, 13⟩ qq8)
     have qq55 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq52 qq47 qq54
     have qq57 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq8) rfl
     have qq58 := @RankCircuits.Cash.Proof.normMul _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 32) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 T.q) qq57
     have qq59 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq8 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
     have qq60 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ qq58 qq59
     have qq61 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ qq8)
     have qq62 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 2) qq60 qq61
     have qq63 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq8) rfl
     have qq64 := @RankCircuits.Cash.Proof.normMul _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 2) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 T.q) qq63
     have qq65 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq8)
     have qq66 := @RankCircuits.Cash.Proof.normAdd _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) qq64 qq65
     have qq67 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq21 rfl
     have qq68 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq8) rfl
     have qq69 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ qq8)
     have qq70 := @RankCircuits.Cash.Proof.mulR _ qq4 _ _ _ _ _ _ qq67 qq68 qq69
     have qq71 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 32, 0⟩) (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq8) rfl
     have qq72 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 32, 0⟩) (⟨2, 0, 0⟩) (⟨0, 64, 0⟩) qq22 rfl
     let qq73 := RankCircuits.Cash.Proof.pre T.q (nat_lit 2) RankCircuits.Cash.Proof.eps
     let qq74 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 64, d := nat_lit 0 } qq73
     have qq75 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ qq8) qq74
     have qq76 := @RankCircuits.Cash.Proof.mulR _ qq4 _ _ _ _ _ _ qq71 qq72 qq75
     have qq77 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq74
     have qq78 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq8 (⟨4, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 28, 0⟩) rfl
     have qq79 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq74) (RankCircuits.Cash.Proof.leaf ⟨0, 28, 0⟩ qq8)
     have qq80 := @RankCircuits.Cash.Proof.both _ qq4 _ _ _ _ _ _ _ qq77 qq78 qq79
     have qq81 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq70 qq76 qq80
     have qq82 := @RankCircuits.Cash.Proof.normMul _ qq4 _ _ _ _ _ qq62 qq66 qq81
     have qq83 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq84 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ qq28 qq83
     let qq85 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq39
     let qq86 := RankCircuits.Cash.Proof.node qq85 qq74
     have qq87 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq86
     have qq88 := @RankCircuits.Cash.Proof.left1 _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq74 qq85) qq87
     have qq89 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq86) (RankCircuits.Cash.Proof.leaf ⟨0, 28, 0⟩ qq8)
     have qq90 := @RankCircuits.Cash.Proof.left0 _ qq4 _ _ _ _ _ qq88 qq89
     have qq91 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ qq82 qq84 qq90
     have qq92 := @RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq91 h
     have qq93 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 27⟩) (⟨1, 0, 13⟩) qq21 rfl
     have qq94 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 27⟩) (⟨0, 1, 27⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq39) rfl
     have qq95 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 64, 0⟩) (⟨1, 0, 27⟩) (⟨0, 16, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq73) rfl
     let qq96 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 27 } qq39
     let qq97 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 16, d := nat_lit 6 } qq73
     have qq98 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq94 qq95 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq96 qq97)
     let qq99 := RankCircuits.Cash.Proof.node qq96 qq97
     have qq100 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 13⟩ RankCircuits.Cash.Proof.eps) qq99
     have qq101 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq93 qq98 qq100
     have qq102 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 28, 0⟩) (⟨1, 0, 27⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq8) rfl
     let qq103 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 13 } RankCircuits.Cash.Proof.eps) qq99
     let qq104 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq8
     have qq105 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq101 qq102 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq103 qq104)
     have qq106 := @RankCircuits.Cash.Proof.hmul _ qq4 _ _ _ _ _ qq92 qq46 qq105
     have qq107 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨0, 1, 13⟩) (⟨1, 0, 13⟩) rfl
     have qq108 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq39 (⟨1, 0, 27⟩) (⟨0, 1, 27⟩) rfl
     have qq109 := @RankCircuits.Cash.Proof.right0 _ qq4 _ _ _ _ _ qq108 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq97)
     have qq110 := @RankCircuits.Cash.Proof.both ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 13⟩ RankCircuits.Cash.Proof.eps) qq50 (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 13⟩ RankCircuits.Cash.Proof.eps) qq99 RankCircuits.Cash.Proof.z qq97 qq97 qq107 qq109 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq97)
     have qq111 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq8 (⟨5, 0, 13⟩) (⟨0, 1, 0⟩) (⟨0, 9, 13⟩) rfl
     let qq112 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 9, d := nat_lit 13 } qq8
     have qq113 := @RankCircuits.Cash.Proof.both ℝ qq4 qq53 (RankCircuits.Cash.Proof.leaf ⟨5, 0, 13⟩ qq8) qq103 qq104 qq97 qq112 (RankCircuits.Cash.Proof.node qq97 qq112) qq110 qq111 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq97 qq112)
     have qq115 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
     have qq116 := @RankCircuits.Cash.Proof.normPowOne _ qq4 _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 10)
     have qq117 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq21 rfl
     have qq118 := @RankCircuits.Cash.Proof.powDouble _ qq4 _ _ _ _ qq116 qq117
     have qq119 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) qq21 rfl
     have qq120 := @RankCircuits.Cash.Proof.powSucc _ qq4 _ _ _ _ _ qq118 (@RankCircuits.Cash.Proof.normNat ℝ qq4 10) qq119
     have qq121 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq21 rfl
     have qq122 := @RankCircuits.Cash.Proof.powDouble _ qq4 _ _ _ _ qq120 qq121
     have qq123 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq21 rfl
     have qq124 := @RankCircuits.Cash.Proof.invConst _ qq4 _ _ _ qq122 qq123
     have qq125 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq21 rfl
     have qq126 := @RankCircuits.Cash.Proof.normMul _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) qq124 qq125
     have qq127 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq128 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 T.q) qq127
     have qq129 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) qq104
     have qq130 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (Eq.trans qq115 qq126) qq128 qq129
     have qq131 := @RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq130 (And.right (And.right (And.right (And.right q))))
     have qq132 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨1000000, 0, 0⟩) rfl
     have qq133 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq21 rfl
     have qq134 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq8) rfl
     have qq135 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq8)
     have qq136 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq133 qq134 qq135
     have qq137 := @RankCircuits.Cash.Proof.hmul _ qq4 _ _ _ _ _ qq131 qq132 qq136
     have qq138 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨1000002, 0, 0⟩) rfl
     have qq139 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1000002, 0, 0⟩) (⟨1000002, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq8) rfl
     have qq140 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1, 0⟩) (⟨1000002, 0, 0⟩) (⟨0, 1000002, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq5) rfl
     have qq141 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1000002, 0, 0⟩ qq8) (RankCircuits.Cash.Proof.leaf ⟨0, 1000002, 0⟩ qq5)
     have qq142 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq139 qq140 qq141
     have qq143 := @RankCircuits.Cash.Proof.hmul _ qq4 _ _ _ _ _ qq12 qq138 qq142
     have qq144 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1000002, 0, 0⟩) (⟨1000002, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq5) rfl
     have qq145 := @RankCircuits.Cash.Proof.hmul _ qq4 _ _ _ _ _ qq17 qq138 qq144
     have qq146 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq5 (⟨0, 1000002, 0⟩) (⟨1000002, 0, 0⟩) rfl
     have qq147 := @RankCircuits.Cash.Proof.azr ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1000002, 0, 0⟩ qq8)
     have qq148 := @RankCircuits.Cash.Proof.left1 _ qq4 _ _ _ _ _ qq146 qq147
     have qq149 := @RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq143 qq145 qq148
     have qq150 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq8 (⟨0, 1000000, 0⟩) (⟨1000002, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq151 := @RankCircuits.Cash.Proof.left1 _ qq4 _ _ _ _ _ qq150 qq65
     have qq152 := @RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq137 qq149 qq151
     have qq153 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq8) rfl
     have qq154 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq22 rfl
     have qq155 := @RankCircuits.Cash.Proof.ajs ℝ qq4 qq9 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq73)
     have qq156 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq153 qq154 qq155
     have qq157 := @RankCircuits.Cash.Proof.hmul _ qq4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq152 qq20 qq156
     have qq158 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨9, 0, 13⟩) rfl
     have qq159 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨2, 0, 0⟩) (⟨9, 0, 13⟩) (⟨9, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq73) rfl
     have qq160 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨9, 0, 13⟩) (⟨9, 0, 13⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq8) rfl
     have qq161 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨9, 0, 6⟩ qq73) (RankCircuits.Cash.Proof.leaf ⟨9, 0, 13⟩ qq8)
     have qq162 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq159 qq160 qq161
     have qq163 := @RankCircuits.Cash.Proof.hmul _ qq4 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq157 qq158 qq162
     have qq164 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq73 (⟨0, 16, 6⟩) (⟨9, 0, 6⟩) (⟨0, 1, 0⟩) rfl
     have qq165 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq8 (⟨0, 9, 13⟩) (⟨9, 0, 13⟩) rfl
     have qq166 := @RankCircuits.Cash.Proof.azr ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq73)
     have qq167 := @RankCircuits.Cash.Proof.both _ qq4 _ _ _ _ _ _ _ qq164 qq165 qq166
     have qq169 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq171 := fun (qq1 : ¬c T i * x < 2 - 10 * T.q) => have qq45 := (@RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq44 (RankCircuits.Cash.Proof.negLT _ _ _ qq1) :);
       have qq56 := (@RankCircuits.Cash.Proof.hmul _ qq4 _ _ _ _ _ qq45 qq46 qq55 :); have qq114 := (@RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq56 qq106 qq113 :);
       have qq168 := (@RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq114 qq163 qq167 :);
       have qq170 := (@RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq24 qq168 qq169 :); (@RankCircuits.Cash.Proof.hfalse _ qq4 qq170 :)
     exact Classical.byContradiction qq171)

lemma in_x (i : T.Bin) {x} (hx : |x-1| ≤ 2*T.q) :
    T.c i*x ∈ Ioo 1 2 :=
  Ioo_subset_Ioo (by (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                      have q7 := fun (q1 : ¬1 ≤ 1 + 10 * T.q) => have q3 : (T.h : ℝ) ≤ T.q := ((And.left (And.right (tiny g))) :); have q4 : (0 : ℝ) < T.h := ((And.left (tiny g)) :); have q5 : ((1 + 10 * T.q) : ℝ) < 1 := ((not_le.mp q1) :);
                        (lt_irrefl _ (by linear_combination q3 + q4 + (1 / 10) * q5 : (0 : ℝ) < 0) :)
                      exact Classical.byContradiction q7)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                have q8 := fun (q1 : ¬2 - 10 * T.q ≤ 2) => have q4 : (T.h : ℝ) ≤ T.q := ((And.left (And.right (tiny g))) :); have q5 : (0 : ℝ) < T.h := ((And.left (tiny g)) :);
                                                                  have q6 : (2 : ℝ) < (2 - 10 * T.q) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q4 + q5 + (1 / 10) * q6 : (0 : ℝ) < 0) :)
                                                                exact Classical.byContradiction q8)) (g.middle i hx)

set_option maxHeartbeats 4000000 in
lemma in_y (i : T.Bin) {x} (hx : |x-T.δ| ≤ T.q*T.δ) :
    T.c i*x ∈ Ioo T.δ (2*T.δ) := by
  obtain ⟨l,r⟩ := g.in_x i (x := x/T.δ) (by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := x / T.δ - 1
                                             let q3 := |q2|
                                             have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                             have q6 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                             have q7 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q6
                                             let q8 := RankCircuits.Cash.Proof.pre T.h 1 RankCircuits.Cash.Proof.eps
                                             let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                             have q10 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 T.h) q7 (@RankCircuits.Cash.Proof.azr ℝ q5 q9)
                                             have q11 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q10 (And.left (tiny g))
                                             let q13 := RankCircuits.Cash.Proof.pre T.δ⁻¹ 1 RankCircuits.Cash.Proof.eps
                                             have q14 := RankCircuits.Cash.Proof.preL x _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q13)
                                             have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                             have q16 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 x) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (T.δ⁻¹)) q15
                                             have q17 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 x T.δ) q16
                                             have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q19 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q18
                                             have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q17 q19 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                             let q21 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                             have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q23 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q22
                                             let q24 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q21
                                             have q25 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q24
                                             let q26 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q24
                                             let q27 := RankCircuits.Cash.Proof.pre x 1 q13
                                             let q28 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                                             have q29 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q25 (@RankCircuits.Cash.Proof.aj ℝ q5 q26 q28)
                                             have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q20 q23 q29
                                             have q32 := fun (q12 : |q2| = q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q30 q12
                                             have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q36 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q34 q35 q6
                                             have q37 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q24
                                             let q38 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q27
                                             have q39 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q24) q38
                                             have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q20 q36) q23 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q37 q39)
                                             have q42 := fun (q33 : |q2| = -q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q40 q33
                                             have q43 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q5 q2)
                                             let q45 := |x - T.δ|
                                             let q46 := RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps
                                             have q47 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             let q48 := RankCircuits.Cash.Proof.pre T.δ 1 RankCircuits.Cash.Proof.eps
                                             have q49 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q50 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q47 q49 q6
                                             have q51 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ x _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 x) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                                               (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q50
                                             have q52 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q45) q51 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                               (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                             have q53 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q5 (x - T.δ))
                                             have q54 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q52 (And.left q53)
                                             have q57 := fun (q55 : 0 < T.δ⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5
                                               (T.δ⁻¹)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q6) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q55
                                             have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q60 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 T.δ) q59
                                             let q61 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q48
                                             have q62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q60 (@RankCircuits.Cash.Proof.azl ℝ q5 q61)
                                             have q64 := fun (q58 : T.δ ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q62 q58
                                             have q65 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 T.δ)
                                             let q67 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q48
                                             have q68 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 T.δ) q7 (@RankCircuits.Cash.Proof.azr ℝ q5 q67)
                                             have q69 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q68 (And.left (And.right (And.right (tiny g))))
                                             have q71 := fun (q66 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q61) => have q70 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q66 q69 q49 :);
                                               (RankCircuits.Cash.Proof.hfalse q70 :)
                                             have q72 := Or.resolve_right (Or.imp q57 q64 (And.left (And.right q65))) q71
                                             have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q14 rfl
                                             have q74 := RankCircuits.Cash.Proof.preL T.δ _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q13)
                                             have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
                                             have q76 := RankCircuits.Cash.Proof.preL q45 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q13)
                                             have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
                                             let q78 := RankCircuits.Cash.Proof.pre T.δ 1 q13
                                             let q79 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q78
                                             let q80 := RankCircuits.Cash.Proof.pre q45 1 q13
                                             let q81 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q80
                                             have q82 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q75 q77 (@RankCircuits.Cash.Proof.aj ℝ q5 q79 q81)
                                             let q83 := RankCircuits.Cash.Proof.node q79 q81
                                             have q84 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q73 q82 (@RankCircuits.Cash.Proof.ajs ℝ q5 q38 q83)
                                             have q85 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q54 q72 q84
                                             have q86 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                             have q87 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                                             have q88 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 10)
                                             have q89 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                                             have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q89 rfl
                                             have q91 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q88 q90
                                             have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q89 rfl
                                             have q93 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q91 (@RankCircuits.Cash.Proof.normNat ℝ q5 10) q92
                                             have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q89 rfl
                                             have q95 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q93 q94
                                             have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q89 rfl
                                             have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q89 rfl
                                             have q98 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.invConst _ _ _ q95 q96) q97
                                             let q99 := RankCircuits.Cash.Proof.pre T.q 1 RankCircuits.Cash.Proof.eps
                                             have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q101 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 T.q) q100
                                             let q102 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q99
                                             have q103 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q102
                                             have q104 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q87 q98) q101 q103
                                             have q105 := And.right (And.right (And.right (And.right (tiny g))))
                                             have q106 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q104 q105
                                             have q107 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000, 0, 0⟩) rfl
                                             have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q89 rfl
                                             have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q99) rfl
                                             have q110 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q99)
                                             have q111 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q108 q109 q110
                                             have q112 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q106 q107 q111
                                             have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q114 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q113 q59 q6
                                             let q115 := RankCircuits.Cash.Proof.pre q45 1 RankCircuits.Cash.Proof.eps
                                             let q116 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q115
                                             have q117 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46) (RankCircuits.Cash.Proof.node q61 q116)
                                             have q118 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q116 q61) q117
                                             have q119 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q45) (RankCircuits.Cash.Proof.normNeg _ _ _ q51 q114) q118
                                             have q120 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q119 (And.left (And.right q53))
                                             have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q46) rfl
                                             have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q48) rfl
                                             have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q115) rfl
                                             have q124 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q122 q123 (@RankCircuits.Cash.Proof.aj ℝ q5 q61 q116)
                                             have q125 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q121 q124 q117
                                             have q126 := RankCircuits.Cash.Proof.preL T.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q46)
                                             have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) q126 rfl
                                             have q128 := RankCircuits.Cash.Proof.preL T.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q48)
                                             have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) q128 rfl
                                             have q130 := RankCircuits.Cash.Proof.preL T.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q115)
                                             have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) q130 rfl
                                             let q132 := RankCircuits.Cash.Proof.pre T.q 1 q48
                                             let q133 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q132
                                             let q134 := RankCircuits.Cash.Proof.pre T.q 1 q115
                                             let q135 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q134
                                             have q136 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q129 q131 (@RankCircuits.Cash.Proof.aj ℝ q5 q133 q135)
                                             let q137 := RankCircuits.Cash.Proof.pre T.q 1 q46
                                             have q138 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q137) (RankCircuits.Cash.Proof.node q133 q135)
                                             have q139 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q127 q136 q138
                                             have q140 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q125 q139 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                               (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                             have q141 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q112 q120 q140
                                             have q142 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨500000, 0, 0⟩) rfl
                                             have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨500000, 0, 0⟩) (⟨500000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q46) rfl
                                             have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨500000, 0, 0⟩) (⟨500000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q132) rfl
                                             have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨500000, 0, 0⟩) (⟨0, 500000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q134) (@Eq.refl Bool true)
                                             let q146 := RankCircuits.Cash.Proof.leaf ⟨500000000000, 0, 0⟩ q132
                                             let q147 := RankCircuits.Cash.Proof.leaf ⟨0, 500000000000, 0⟩ q134
                                             have q148 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q144 q145 (@RankCircuits.Cash.Proof.aj ℝ q5 q146 q147)
                                             let q149 := RankCircuits.Cash.Proof.leaf ⟨500000, 0, 0⟩ q46
                                             have q150 := @RankCircuits.Cash.Proof.aj ℝ q5 q149 (RankCircuits.Cash.Proof.node q146 q147)
                                             have q151 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q143 q148 q150
                                             have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨500000, 0, 0⟩) (⟨0, 500000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q137) rfl
                                             have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨500000, 0, 0⟩) (⟨0, 500000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q48) rfl
                                             have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨500000, 0, 0⟩) (⟨500000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q115) rfl
                                             have q155 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q153 q154 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                             let q156 := RankCircuits.Cash.Proof.leaf ⟨0, 500000000000, 0⟩ q137
                                             let q157 := RankCircuits.Cash.Proof.leaf ⟨0, 500000, 0⟩ q48
                                             let q158 := RankCircuits.Cash.Proof.leaf ⟨500000, 0, 0⟩ q115
                                             let q159 := RankCircuits.Cash.Proof.node q157 q158
                                             have q160 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q152 q155 (@RankCircuits.Cash.Proof.aj ℝ q5 q156 q159)
                                             have q161 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q151 q160 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                             have q162 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q141 q142 q161
                                             have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q128 rfl
                                             have q164 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 T.q) (@RankCircuits.Cash.Proof.normAtom ℝ q5 T.δ) q163
                                             have q165 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q115 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q166 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q45) q165
                                             let q167 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q132
                                             let q168 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q115
                                             have q169 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q164 q166 (@RankCircuits.Cash.Proof.aj ℝ q5 q167 q168)
                                             have q170 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q169 hx
                                             have q171 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q172 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 T.h) q171
                                             let q173 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q99
                                             let q174 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                             have q175 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 T.q) q172 (@RankCircuits.Cash.Proof.ajs ℝ q5 q173 q174)
                                             have q176 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q175 (And.left (And.right (tiny g)))
                                             have q177 := RankCircuits.Cash.Proof.preB T.q _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q48)
                                             have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q177 rfl
                                             have q179 := RankCircuits.Cash.Proof.preR T.h _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q48)
                                             have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL T.q _ _ _ 1 q179) rfl
                                             let q181 := RankCircuits.Cash.Proof.pre T.h 1 q48
                                             let q182 := RankCircuits.Cash.Proof.pre T.q 1 q181
                                             let q183 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q182
                                             let q184 := RankCircuits.Cash.Proof.pre T.q 2 q48
                                             let q185 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q184
                                             have q186 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q180 q178 (@RankCircuits.Cash.Proof.aj ℝ q5 q183 q185)
                                             have q187 := RankCircuits.Cash.Proof.preR T.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q115)
                                             have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q187 rfl
                                             have q189 := RankCircuits.Cash.Proof.preR T.h _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q115)
                                             have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q189 rfl
                                             let q191 := RankCircuits.Cash.Proof.pre T.h 1 q115
                                             let q192 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q191
                                             let q193 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q134
                                             have q194 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q190 q188 (@RankCircuits.Cash.Proof.ajs ℝ q5 q192 q193)
                                             have q195 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q183 q193) (RankCircuits.Cash.Proof.node q185 q192)
                                             have q196 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q183 q193) (@RankCircuits.Cash.Proof.aj ℝ q5 q185 q192) q195
                                             have q197 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q186 q194 q196
                                             have q198 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q170 q176 q197
                                             have q199 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000000000, 0, 0⟩) rfl
                                             have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q182) (@Eq.refl Bool true)
                                             have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q134) rfl
                                             let q202 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ q182
                                             let q203 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ q134
                                             have q204 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q200 q201 (@RankCircuits.Cash.Proof.aj ℝ q5 q202 q203)
                                             have q205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q184) rfl
                                             have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q191) (@Eq.refl Bool true)
                                             let q207 := RankCircuits.Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ q184
                                             let q208 := RankCircuits.Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ q191
                                             have q209 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q205 q206 (@RankCircuits.Cash.Proof.aj ℝ q5 q207 q208)
                                             let q210 := RankCircuits.Cash.Proof.node q207 q208
                                             have q211 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q202 q203) q210
                                             have q212 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q204 q209 q211
                                             have q213 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q198 q199 q212
                                             have q216 := fun (q214 : T.δ = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q62 q214
                                             have q218 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q219 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 T.δ) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (T.δ⁻¹)) q75
                                             let q220 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q78
                                             have q221 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q220
                                             have q222 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q219 q218) q221
                                             have q224 := fun (q217 : T.δ * T.δ⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q222 q217
                                             have q225 := Or.imp q216 q224 (And.right (And.right (And.right q65)))
                                             have q228 := fun (q226 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q61) => have q227 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q226 q69 q49 :);
                                               (RankCircuits.Cash.Proof.hfalse q227 :)
                                             let q229 := RankCircuits.Cash.Proof.node q202 q220
                                             have q230 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q202 q220) (@RankCircuits.Cash.Proof.aj ℝ q5 q229 q203)
                                             let q231 := RankCircuits.Cash.Proof.node q229 q203
                                             have q232 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q231
                                             have q233 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q230 q232
                                             have q234 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q231) q210
                                             have q235 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q233 q234
                                             have q236 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q213 (Or.resolve_left q225 q228) q235
                                             have q237 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q134 (⟨0, 500000000000, 0⟩) (⟨0, 1000000000000, 0⟩) (⟨0, 1500000000000, 0⟩) rfl
                                             let q238 := RankCircuits.Cash.Proof.leaf ⟨0, 1500000000000, 0⟩ q134
                                             have q239 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q237 (@RankCircuits.Cash.Proof.aj ℝ q5 q146 q238)
                                             let q240 := RankCircuits.Cash.Proof.node q149 q229
                                             let q241 := RankCircuits.Cash.Proof.node q146 q238
                                             have q242 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q149 q229) q239 (@RankCircuits.Cash.Proof.aj ℝ q5 q240 q241)
                                             let q243 := RankCircuits.Cash.Proof.node q240 q241
                                             have q244 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q243
                                             have q245 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q242 q244
                                             let q246 := RankCircuits.Cash.Proof.node q156 q207
                                             let q247 := RankCircuits.Cash.Proof.node q208 q159
                                             have q248 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q156 q207) (@RankCircuits.Cash.Proof.ajs ℝ q5 q159 q208) (@RankCircuits.Cash.Proof.aj ℝ q5 q246 q247)
                                             have q249 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q243) (RankCircuits.Cash.Proof.node q246 q247)
                                             have q250 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q245 q248 q249
                                             have q251 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q162 q236 q250
                                             have q252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q8) rfl
                                             have q253 := @RankCircuits.Cash.Proof.preR ℝ _ T.h q78 RankCircuits.Cash.Proof.eps q78 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q78)
                                             have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q253 (@Eq.refl Bool true)
                                             let q255 := RankCircuits.Cash.Proof.pre T.h 1 q78
                                             let q256 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q255
                                             have q257 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q252 q254 (@RankCircuits.Cash.Proof.aj ℝ q5 q9 q256)
                                             have q258 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q225 q228) q257
                                             have q259 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q99) rfl
                                             have q260 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) (@RankCircuits.Cash.Proof.normAtom ℝ q5 T.q) q259
                                             have q261 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q99 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                             have q262 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q260 q261) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                             have q264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 2, 0⟩) (⟨2000000, 0, 0⟩) (RankCircuits.Cash.Proof.preB T.q _ _ _ 1 1 q89) rfl
                                             have q265 := @RankCircuits.Cash.Proof.preL ℝ _ T.q RankCircuits.Cash.Proof.eps q21 q21 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q21)
                                             have q266 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) q265 (@Eq.refl Bool true)
                                             let q267 := RankCircuits.Cash.Proof.pre T.q 1 q21
                                             let q268 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q267
                                             let q269 := RankCircuits.Cash.Proof.pre T.q 2 RankCircuits.Cash.Proof.eps
                                             let q270 := RankCircuits.Cash.Proof.leaf ⟨2000000, 0, 0⟩ q269
                                             have q271 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q266 q264 (@RankCircuits.Cash.Proof.ajs ℝ q5 q268 q270)
                                             have q272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q21) rfl
                                             have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q99) rfl
                                             let q274 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21
                                             let q275 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q99
                                             have q276 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q272 q273 (@RankCircuits.Cash.Proof.aj ℝ q5 q274 q275)
                                             let q277 := RankCircuits.Cash.Proof.node q268 q275
                                             have q278 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q274 q270) q277
                                             have q279 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q274 q270) (@RankCircuits.Cash.Proof.ajs ℝ q5 q275 q268) q278
                                             have q280 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q276 q271 q279
                                             let q282 := RankCircuits.Cash.Proof.node q256 q274
                                             have q283 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q256 q274) (@RankCircuits.Cash.Proof.aj ℝ q5 q282 q270)
                                             let q284 := RankCircuits.Cash.Proof.node q282 q270
                                             have q285 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q283 (@RankCircuits.Cash.Proof.aj ℝ q5 q9 q284)
                                             have q286 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q9 q284) q277
                                             have q287 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q285 q286
                                             have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q132) rfl
                                             have q290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) q177 rfl
                                             have q291 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q289 q290 (@RankCircuits.Cash.Proof.aj ℝ _ q167 _)
                                             have q292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q115) rfl
                                             have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) q187 rfl
                                             let q294 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q134
                                             have q295 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q292 q293 (@RankCircuits.Cash.Proof.ajs ℝ q5 q168 q294)
                                             let q296 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q184
                                             have q297 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q167 q294) (RankCircuits.Cash.Proof.node q296 q168)
                                             have q298 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q167 q294) (@RankCircuits.Cash.Proof.aj ℝ q5 q296 q168) q297
                                             have q299 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q291 q295 q298
                                             have q300 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q170 q112 q299
                                             have q301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q132) rfl
                                             have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q134) rfl
                                             let q303 := RankCircuits.Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ q134
                                             have q304 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q301 q302 (@RankCircuits.Cash.Proof.aj ℝ q5 q133 q303)
                                             have q305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q184) rfl
                                             have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q115) rfl
                                             have q307 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q305 q306 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                             let q308 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ q184
                                             let q309 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q115
                                             have q310 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q133 q303) (RankCircuits.Cash.Proof.node q308 q309)
                                             have q311 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q304 q307 q310
                                             have q312 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q300 q107 q311
                                             have q313 := RankCircuits.Cash.Proof.preL T.h _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q46)
                                             have q314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q313 rfl
                                             have q315 := RankCircuits.Cash.Proof.preL T.h _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q48)
                                             have q316 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q315 rfl
                                             have q317 := RankCircuits.Cash.Proof.preL T.h _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q115)
                                             have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q317 rfl
                                             let q319 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q181
                                             let q320 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q191
                                             have q321 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q316 q318 (@RankCircuits.Cash.Proof.aj ℝ q5 q319 q320)
                                             let q322 := RankCircuits.Cash.Proof.pre T.h 1 q46
                                             let q323 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q322
                                             let q324 := RankCircuits.Cash.Proof.node q319 q320
                                             have q325 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q314 q321 (@RankCircuits.Cash.Proof.aj ℝ q5 q323 q324)
                                             have q326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q126 rfl
                                             have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q128 rfl
                                             have q328 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q130 rfl
                                             let q329 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q132
                                             let q330 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q134
                                             have q331 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q327 q328 (@RankCircuits.Cash.Proof.aj ℝ q5 q329 q330)
                                             let q332 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q137
                                             let q333 := RankCircuits.Cash.Proof.node q329 q330
                                             have q334 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q326 q331 (@RankCircuits.Cash.Proof.ajs ℝ q5 q332 q333)
                                             have q335 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q323 q333) (RankCircuits.Cash.Proof.node q332 q324)
                                             have q336 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q323 q333) (@RankCircuits.Cash.Proof.ajs ℝ q5 q324 q332) q335
                                             have q337 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q325 q334 q336
                                             have q338 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q176 q120 q337
                                             have q339 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨500000000000, 0, 0⟩) rfl
                                             have q340 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨500000000000, 0, 0⟩) (⟨500000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q137) rfl
                                             have q341 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨500000000000, 0, 0⟩) (⟨500000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q181) rfl
                                             have q342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨500000000000, 0, 0⟩) (⟨0, 500000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q191) rfl
                                             let q343 := RankCircuits.Cash.Proof.leaf ⟨500000000000, 0, 0⟩ q181
                                             let q344 := RankCircuits.Cash.Proof.leaf ⟨0, 500000000000, 0⟩ q191
                                             have q345 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q341 q342 (@RankCircuits.Cash.Proof.aj ℝ q5 q343 q344)
                                             let q346 := RankCircuits.Cash.Proof.leaf ⟨500000000000, 0, 0⟩ q137
                                             let q347 := RankCircuits.Cash.Proof.node q343 q344
                                             have q348 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q340 q345 (@RankCircuits.Cash.Proof.aj ℝ q5 q346 q347)
                                             have q349 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨500000000000, 0, 0⟩) (⟨0, 500000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q322) rfl
                                             have q350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨500000000000, 0, 0⟩) (⟨0, 500000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q132) rfl
                                             have q351 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨500000000000, 0, 0⟩) (⟨500000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q134) rfl
                                             let q352 := RankCircuits.Cash.Proof.leaf ⟨0, 500000000000, 0⟩ q132
                                             let q353 := RankCircuits.Cash.Proof.leaf ⟨500000000000, 0, 0⟩ q134
                                             have q354 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q350 q351 (@RankCircuits.Cash.Proof.aj ℝ q5 q352 q353)
                                             let q355 := RankCircuits.Cash.Proof.leaf ⟨0, 500000000000, 0⟩ q322
                                             let q356 := RankCircuits.Cash.Proof.node q352 q353
                                             have q357 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q349 q354 (@RankCircuits.Cash.Proof.aj ℝ q5 q355 q356)
                                             have q358 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q355 q356) (RankCircuits.Cash.Proof.node q346 q347)
                                             have q359 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q357 q348 q358
                                             have q360 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q338 q339 q359
                                             have q361 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q132 (⟨1000000, 0, 0⟩) (⟨0, 500000000000, 0⟩) (⟨0, 499999000000, 0⟩) rfl
                                             have q362 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q134 (⟨1000000000000, 0, 0⟩) (⟨500000000000, 0, 0⟩) (⟨1500000000000, 0, 0⟩) rfl
                                             let q363 := RankCircuits.Cash.Proof.leaf ⟨0, 499999000000, 0⟩ q132
                                             let q364 := RankCircuits.Cash.Proof.leaf ⟨1500000000000, 0, 0⟩ q134
                                             have q365 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q361 q362 (@RankCircuits.Cash.Proof.aj ℝ q5 q363 q364)
                                             let q366 := RankCircuits.Cash.Proof.node q363 q364
                                             have q367 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q365 (@RankCircuits.Cash.Proof.aj ℝ q5 q355 q366)
                                             let q368 := RankCircuits.Cash.Proof.node q346 q308
                                             let q369 := RankCircuits.Cash.Proof.node q347 q309
                                             have q370 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q308 q346) (@RankCircuits.Cash.Proof.ajs ℝ q5 q309 q347) (@RankCircuits.Cash.Proof.aj ℝ q5 q368 q369)
                                             have q371 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q355 q366) (RankCircuits.Cash.Proof.node q368 q369)
                                             have q372 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q367 q370 q371
                                             have q373 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q312 q360 q372
                                             let q374 := RankCircuits.Cash.Proof.node q270 q355
                                             have q375 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q270 q355) (@RankCircuits.Cash.Proof.aj ℝ q5 q374 q366)
                                             let q376 := RankCircuits.Cash.Proof.node q374 q366
                                             have q377 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q375 (@RankCircuits.Cash.Proof.aj ℝ q5 q282 q376)
                                             let q378 := RankCircuits.Cash.Proof.node q282 q376
                                             have q379 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q377 (@RankCircuits.Cash.Proof.aj ℝ q5 q9 q378)
                                             let q380 := RankCircuits.Cash.Proof.node q308 q268
                                             have q381 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q268 q308) (@RankCircuits.Cash.Proof.aj ℝ q5 q346 q380)
                                             let q382 := RankCircuits.Cash.Proof.node q275 q309
                                             have q383 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q275 q309) (@RankCircuits.Cash.Proof.aj ℝ q5 q347 q382)
                                             let q384 := RankCircuits.Cash.Proof.node q346 q380
                                             let q385 := RankCircuits.Cash.Proof.node q347 q382
                                             have q386 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q381 q383 (@RankCircuits.Cash.Proof.aj ℝ q5 q384 q385)
                                             have q387 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q9 q378) (RankCircuits.Cash.Proof.node q384 q385)
                                             have q388 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q379 q386 q387
                                             have q390 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q9
                                             have q391 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q132 (⟨500000000000, 0, 0⟩) (⟨0, 499999000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                             have q392 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q134 (⟨0, 1500000000000, 0⟩) (⟨1500000000000, 0, 0⟩) rfl
                                             have q393 := @RankCircuits.Cash.Proof.both ℝ _ q146 q238 q363 q364 q133 RankCircuits.Cash.Proof.z q133 q391 q392 (@RankCircuits.Cash.Proof.azr ℝ q5 q133)
                                             let q394 := RankCircuits.Cash.Proof.node q374 q133
                                             have q395 := @RankCircuits.Cash.Proof.right1 ℝ _ q374 q366 q241 q133 q394 q393 (@RankCircuits.Cash.Proof.aj ℝ q5 q374 q133)
                                             have q396 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q395 (@RankCircuits.Cash.Proof.aj ℝ q5 q282 q394)
                                             let q397 := RankCircuits.Cash.Proof.node q282 q394
                                             have q398 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q396 (@RankCircuits.Cash.Proof.aj ℝ q5 q240 q397)
                                             have q399 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q390 q398 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                             have q400 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q137 (⟨0, 500000000000, 0⟩) (⟨500000000000, 0, 0⟩) rfl
                                             have q401 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q184 (⟨1000000000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) rfl
                                             have q402 := @RankCircuits.Cash.Proof.right0 ℝ _ q308 q268 q207 RankCircuits.Cash.Proof.z q268 q401 (@RankCircuits.Cash.Proof.azl ℝ q5 q268)
                                             have q403 := @RankCircuits.Cash.Proof.both ℝ _ q156 q207 q346 q380 RankCircuits.Cash.Proof.z q268 q268 q400 q402 (@RankCircuits.Cash.Proof.azl ℝ q5 q268)
                                             have q404 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q191 (⟨1000000000000, 0, 0⟩) (⟨0, 500000000000, 0⟩) (⟨500000000000, 0, 0⟩) rfl
                                             let q405 := RankCircuits.Cash.Proof.leaf ⟨500000000000, 0, 0⟩ q191
                                             have q406 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q404 (@RankCircuits.Cash.Proof.aj ℝ q5 q343 q405)
                                             have q407 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q115 (⟨500000, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 500000, 0⟩) rfl
                                             let q408 := RankCircuits.Cash.Proof.leaf ⟨0, 500000, 0⟩ q115
                                             have q409 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q407 (@RankCircuits.Cash.Proof.aj ℝ q5 q157 q408)
                                             let q410 := RankCircuits.Cash.Proof.node q157 q408
                                             have q411 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q409 (@RankCircuits.Cash.Proof.aj ℝ q5 q275 q410)
                                             let q412 := RankCircuits.Cash.Proof.node q343 q405
                                             let q413 := RankCircuits.Cash.Proof.node q275 q410
                                             have q414 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q406 q411 (@RankCircuits.Cash.Proof.aj ℝ q5 q412 q413)
                                             let q415 := RankCircuits.Cash.Proof.node q412 q413
                                             have q416 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q403 q414 (@RankCircuits.Cash.Proof.aj ℝ q5 q268 q415)
                                             have q417 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q399 q416 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                             have q419 := @RankCircuits.Cash.Proof.left0 ℝ _ q79 q81 q220 RankCircuits.Cash.Proof.z q81 q218 (@RankCircuits.Cash.Proof.azl ℝ q5 q81)
                                             let q420 := RankCircuits.Cash.Proof.node q202 q81
                                             have q421 := @RankCircuits.Cash.Proof.right1 ℝ _ q202 q220 q83 q81 q420 q419 (@RankCircuits.Cash.Proof.aj ℝ q5 q202 q81)
                                             have q422 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q421 (@RankCircuits.Cash.Proof.aj ℝ q5 q149 q420)
                                             let q423 := RankCircuits.Cash.Proof.node q149 q420
                                             have q424 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q422 (@RankCircuits.Cash.Proof.aj ℝ q5 q423 q397)
                                             let q425 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q9
                                             let q426 := RankCircuits.Cash.Proof.node q423 q397
                                             have q427 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q424 (@RankCircuits.Cash.Proof.aj ℝ q5 q425 q426)
                                             let q428 := RankCircuits.Cash.Proof.node q38 q268
                                             have q429 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q38 q268) (@RankCircuits.Cash.Proof.aj ℝ q5 q428 q415)
                                             have q430 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q425 q426) (RankCircuits.Cash.Proof.node q428 q415)
                                             have q431 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q427 q429 q430
                                             have q433 := RankCircuits.Cash.Proof.preR T.δ _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q13)
                                             have q434 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR T.q _ _ _ 1 q433) (@Eq.refl Bool true)
                                             have q435 := RankCircuits.Cash.Proof.preR q45 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q13)
                                             have q436 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q435 rfl
                                             let q437 := RankCircuits.Cash.Proof.pre T.q 1 q78
                                             let q438 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q437
                                             let q439 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q80
                                             have q440 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q434 q436 (@RankCircuits.Cash.Proof.ajs ℝ q5 q438 q439)
                                             have q441 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q72 q170 q440
                                             have q442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q46) rfl
                                             have q443 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q48) rfl
                                             have q444 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q443 q123 (@RankCircuits.Cash.Proof.aj ℝ q5 q67 q116)
                                             let q445 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q46
                                             let q446 := RankCircuits.Cash.Proof.node q67 q116
                                             have q447 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q442 q444 (@RankCircuits.Cash.Proof.aj ℝ q5 q445 q446)
                                             have q448 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) q126 rfl
                                             have q449 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) q128 rfl
                                             have q450 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q449 q131 (@RankCircuits.Cash.Proof.aj ℝ _ _ q135)
                                             let q451 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q137
                                             let q452 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q132
                                             let q453 := RankCircuits.Cash.Proof.node q452 q135
                                             have q454 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q448 q450 (@RankCircuits.Cash.Proof.ajs ℝ q5 q451 q453)
                                             have q455 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q445 q453) (RankCircuits.Cash.Proof.node q451 q446)
                                             have q456 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q445 q453) (@RankCircuits.Cash.Proof.ajs ℝ q5 q446 q451) q455
                                             have q457 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q447 q454 q456
                                             have q458 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q112 q54 q457
                                             have q459 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨500000, 0, 0⟩) (⟨0, 500000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q46) rfl
                                             have q460 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨500000, 0, 0⟩) (⟨0, 500000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q132) rfl
                                             have q461 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q460 q145 (@RankCircuits.Cash.Proof.aj ℝ q5 q352 q147)
                                             let q462 := RankCircuits.Cash.Proof.leaf ⟨0, 500000, 0⟩ q46
                                             let q463 := RankCircuits.Cash.Proof.node q352 q147
                                             have q464 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q459 q461 (@RankCircuits.Cash.Proof.aj ℝ q5 q462 q463)
                                             have q465 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨500000, 0, 0⟩) (⟨500000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q137) rfl
                                             have q466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨500000, 0, 0⟩) (⟨500000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q48) rfl
                                             have q467 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨500000, 0, 0⟩ q48) q158
                                             have q468 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q466 q154 q467
                                             let q469 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨500000, 0, 0⟩ q48) q158
                                             have q470 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q465 q468 (@RankCircuits.Cash.Proof.aj ℝ q5 q346 q469)
                                             have q471 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q462 q463) (RankCircuits.Cash.Proof.node q346 q469)
                                             have q472 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q464 q470 q471
                                             have q473 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q458 q142 q472
                                             have q474 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q441 q473 (@RankCircuits.Cash.Proof.both ℝ _ q439 q438 _ _ _ _ _
                                               (@RankCircuits.Cash.Proof.right0 ℝ _ q462 q463 q439 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q439 q462) (@RankCircuits.Cash.Proof.aj ℝ _ _ q463))
                                               (@RankCircuits.Cash.Proof.right0 ℝ _ q346 q469 q438 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q438 q346) (@RankCircuits.Cash.Proof.aj ℝ _ _ q469)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                             have q475 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q99) rfl
                                             have q476 := RankCircuits.Cash.Proof.preR T.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q78)
                                             have q477 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q476 (@Eq.refl Bool true)
                                             let q478 := RankCircuits.Cash.Proof.node q438 q102
                                             have q479 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q220 q102 q102 q438 q478 q475 q477
                                               (@RankCircuits.Cash.Proof.ajs ℝ q5 q102 q438)
                                             have q480 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q9 q256) q478
                                             have q481 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q257 q479 q480
                                             have q482 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q225 q228) q481
                                             have q483 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                             have q484 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q255) (@Eq.refl Bool true)
                                             let q485 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q255
                                             have q486 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q483 q484 (@RankCircuits.Cash.Proof.aj ℝ q5 q174 q485)
                                             have q487 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q437) (@Eq.refl Bool true)
                                             have q488 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q99) rfl
                                             let q489 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q437
                                             have q490 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q487 q488 (@RankCircuits.Cash.Proof.aj ℝ q5 q489 q173)
                                             have q491 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q174 q485) (RankCircuits.Cash.Proof.node q489 q173)
                                             have q492 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q486 q490 q491
                                             have q493 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ q9 _ q173 q11 q176
                                               (@RankCircuits.Cash.Proof.right0 ℝ _ q174 q173 q9 _ q173 q171 (@RankCircuits.Cash.Proof.azl ℝ _ q173))) q69 q163
                                             have q494 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL T.q _ _ _ 1 q179) rfl
                                             let q495 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q182
                                             have q496 := @RankCircuits.Cash.Proof.hmul ℝ _ RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt q167 q9 q495 q493 q11 q494
                                             have q497 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q182) rfl
                                             let q498 := RankCircuits.Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ q182
                                             have q499 := @RankCircuits.Cash.Proof.hmul ℝ _ RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt q495 (RankCircuits.Cash.Proof.leaf
                                               ⟨1000000000000, 0, 0⟩ RankCircuits.Cash.Proof.eps) q498 q496 q199 q497
                                             have q500 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q482 q492) q499 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q498 _ _
                                               (@RankCircuits.Cash.Proof.left1 ℝ _ q174 q485 q498 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q485 q498) (@RankCircuits.Cash.Proof.aj ℝ _ q174 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                             have q501 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q128 rfl
                                             have q502 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q48)
                                             have q503 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q502 rfl
                                             let q504 := RankCircuits.Cash.Proof.pre q3 1 q48
                                             have q505 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q504) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q132)
                                             have q506 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q503 q501 q505
                                             have q508 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 2000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q132) rfl
                                             have q509 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q504) (@Eq.refl Bool true)
                                             have q510 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 2000000, 0⟩ q132) (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q504)
                                             have q511 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q508 q509 q510
                                             have q513 := And.left (And.right (And.right (And.right (tiny g))))
                                             have q514 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q173 q61 _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 T.q) q60
                                               (@RankCircuits.Cash.Proof.aj ℝ _ q173 q61)) q513
                                             have q515 := @RankCircuits.Cash.Proof.preR ℝ _ T.q q21 RankCircuits.Cash.Proof.eps q21 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q21)
                                             have q516 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q515 (@Eq.refl Bool true)
                                             have q517 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q502 rfl
                                             let q518 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q267
                                             let q519 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q504
                                             have q520 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q516 q517 (@RankCircuits.Cash.Proof.ajs ℝ q5 q518 q519)
                                             have q521 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (RankCircuits.Cash.Proof.preB T.q _ _ _ 1 1 q89) rfl
                                             have q522 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q128 rfl
                                             have q523 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q521 q522 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                             have q524 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.node q519 q518) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q269) (RankCircuits.Cash.Proof.leaf
                                               ⟨2, 0, 0⟩ q132))
                                             have q525 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q520 q523 q524
                                             have q527 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 2000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q269) rfl
                                             have q528 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨2000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q132) rfl
                                             have q529 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q527 q528 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                             have q530 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q504) rfl
                                             have q531 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q267) (@Eq.refl Bool true)
                                             let q532 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q504
                                             let q533 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q267
                                             have q534 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q530 q531 (@RankCircuits.Cash.Proof.aj ℝ q5 q532 q533)
                                             let q535 := RankCircuits.Cash.Proof.leaf ⟨0, 2000000, 0⟩ q269
                                             have q536 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q535 (RankCircuits.Cash.Proof.leaf ⟨2000000, 0, 0⟩ q132)) (RankCircuits.Cash.Proof.node q532 q533)
                                             have q537 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q529 q534 q536
                                             let q540 := RankCircuits.Cash.Proof.node q485 q535
                                             have q541 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q485 q535) (@RankCircuits.Cash.Proof.aj ℝ q5 q498 q540)
                                             let q542 := RankCircuits.Cash.Proof.node q498 q540
                                             have q543 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q541 (@RankCircuits.Cash.Proof.aj ℝ q5 q174 q542)
                                             let q544 := RankCircuits.Cash.Proof.node q489 q533
                                             have q545 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q489 q533) (@RankCircuits.Cash.Proof.aj ℝ q5 q544 q173)
                                             have q546 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q174 q542) (RankCircuits.Cash.Proof.node q544 q173)
                                             have q547 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q543 q545 q546
                                             let q549 := RankCircuits.Cash.Proof.node q498 q439
                                             have q550 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q439 q498) (@RankCircuits.Cash.Proof.aj ℝ q5 q462 q549)
                                             let q551 := RankCircuits.Cash.Proof.node q535 q463
                                             have q552 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q463 q535) (@RankCircuits.Cash.Proof.aj ℝ q5 q485 q551)
                                             let q553 := RankCircuits.Cash.Proof.node q462 q549
                                             let q554 := RankCircuits.Cash.Proof.node q485 q551
                                             have q555 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q550 q552 (@RankCircuits.Cash.Proof.aj ℝ q5 q553 q554)
                                             have q556 := @RankCircuits.Cash.Proof.aj ℝ q5 q174 (RankCircuits.Cash.Proof.node q553 q554)
                                             have q557 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q555 q556
                                             have q558 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q437 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q559 := @RankCircuits.Cash.Proof.left0 ℝ _ q438 q346 q489 RankCircuits.Cash.Proof.z q346 q558 (@RankCircuits.Cash.Proof.azl ℝ q5 q346)
                                             let q560 := RankCircuits.Cash.Proof.node q346 q533
                                             have q561 := @RankCircuits.Cash.Proof.right0 ℝ _ q489 q533 (RankCircuits.Cash.Proof.node q438 q346) q346 q560 q559 (@RankCircuits.Cash.Proof.aj ℝ q5 q346 q533)
                                             have q562 := @RankCircuits.Cash.Proof.aj ℝ q5 q560 (RankCircuits.Cash.Proof.node q173 q469)
                                             have q563 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q561 (@RankCircuits.Cash.Proof.ajs ℝ q5 q469 q173) q562
                                             have q564 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q557 q563 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                             have q566 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q313 rfl
                                             have q567 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q315 rfl
                                             have q568 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q567 q318 (@RankCircuits.Cash.Proof.aj ℝ _ _ q320)
                                             let q569 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q322
                                             let q570 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q181) q320
                                             have q571 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q566 q568 (@RankCircuits.Cash.Proof.aj ℝ q5 q569 q570)
                                             have q572 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q126 rfl
                                             have q573 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q572 (@RankCircuits.Cash.Proof.mulR ℝ _ q67 q116 q173 q167 q330 _ q163 q328 (@RankCircuits.Cash.Proof.aj ℝ _ q167 q330))
                                               (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                             let q574 := RankCircuits.Cash.Proof.node q167 q330
                                             let q575 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q137
                                             have q576 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q569 q574) (RankCircuits.Cash.Proof.node q575 q570)
                                             have q577 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q569 q574) (@RankCircuits.Cash.Proof.ajs ℝ q5 q570 q575) q576
                                             have q578 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q571 q573 q577
                                             have q579 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q176 q54 q578
                                             have q580 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨500000000000, 0, 0⟩) (⟨500000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q322) rfl
                                             have q581 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨500000000000, 0, 0⟩) (⟨500000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q132) rfl
                                             have q582 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q581 q351 (@RankCircuits.Cash.Proof.aj ℝ q5 q146 q353)
                                             let q583 := RankCircuits.Cash.Proof.leaf ⟨500000000000, 0, 0⟩ q322
                                             let q584 := RankCircuits.Cash.Proof.node q146 q353
                                             have q585 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q580 q582 (@RankCircuits.Cash.Proof.aj ℝ q5 q583 q584)
                                             have q586 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨500000000000, 0, 0⟩) (⟨0, 500000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q137) rfl
                                             have q587 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨500000000000, 0, 0⟩) (⟨0, 500000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q181) rfl
                                             have q588 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q587 q342 (@RankCircuits.Cash.Proof.aj ℝ _ _ q344)
                                             let q589 := RankCircuits.Cash.Proof.leaf ⟨0, 500000000000, 0⟩ q181
                                             let q590 := RankCircuits.Cash.Proof.node q589 q344
                                             have q591 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q586 q588 (@RankCircuits.Cash.Proof.aj ℝ q5 q156 q590)
                                             have q592 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q583 q584) (RankCircuits.Cash.Proof.node q156 q590)
                                             have q593 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q585 q591 q592
                                             have q594 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q579 q339 q593
                                             have q595 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q594 q514 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q156 q590 _ _ _
                                               (@RankCircuits.Cash.Proof.aj ℝ _ q590 _) (@RankCircuits.Cash.Proof.aj ℝ _ q156 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                             have q596 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q49 (@RankCircuits.Cash.Proof.azr ℝ q5 q173)
                                             let q597 := RankCircuits.Cash.Proof.node q590 q173
                                             have q598 := @RankCircuits.Cash.Proof.left1 ℝ _ q590 (RankCircuits.Cash.Proof.node q173 q61) q67 q173 q597 q596 (@RankCircuits.Cash.Proof.aj ℝ q5 q590 q173)
                                             have q599 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q598 (@RankCircuits.Cash.Proof.aj ℝ q5 q156 q597)
                                             have q600 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q132 (⟨500000000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨499999000000, 0, 0⟩) rfl
                                             let q601 := RankCircuits.Cash.Proof.leaf ⟨499999000000, 0, 0⟩ q132
                                             have q602 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q600 (@RankCircuits.Cash.Proof.aj ℝ q5 q601 q353)
                                             let q603 := RankCircuits.Cash.Proof.node q601 q353
                                             have q604 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q602 (@RankCircuits.Cash.Proof.aj ℝ q5 q583 q603)
                                             have q605 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q583 q603) (RankCircuits.Cash.Proof.node q156 q597)
                                             have q606 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q604 q599 q605
                                             have q607 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q595 (@RankCircuits.Cash.Proof.hmul ℝ _ _ _ _ q67 _ q112 q69
                                               (@RankCircuits.Cash.Proof.mulL ℝ _ _ _ q67 q67 q452 _ q443 q449 (@RankCircuits.Cash.Proof.ajs ℝ _ q67 q452))) q606
                                             have q608 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q132 (⟨0, 500000000000, 0⟩) (⟨499999000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                             have q609 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q134 (⟨0, 500000000000, 0⟩) (⟨500000000000, 0, 0⟩) rfl
                                             have q610 := @RankCircuits.Cash.Proof.both ℝ _ q352 q147 q601 q353 q452 RankCircuits.Cash.Proof.z q452 q608 q609 (@RankCircuits.Cash.Proof.azr ℝ q5 q452)
                                             let q611 := RankCircuits.Cash.Proof.node q535 q583
                                             have q612 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q535 q583) q610 (@RankCircuits.Cash.Proof.aj ℝ q5 q611 q452)
                                             let q613 := RankCircuits.Cash.Proof.node q611 q452
                                             have q614 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q612 (@RankCircuits.Cash.Proof.aj ℝ q5 q485 q613)
                                             let q615 := RankCircuits.Cash.Proof.node q485 q613
                                             have q616 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q614 (@RankCircuits.Cash.Proof.aj ℝ q5 q553 q615)
                                             have q617 := @RankCircuits.Cash.Proof.aj ℝ q5 q174 (RankCircuits.Cash.Proof.node q553 q615)
                                             have q618 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q616 q617
                                             have q619 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q137 (⟨500000000000, 0, 0⟩) (⟨0, 500000000000, 0⟩) rfl
                                             have q620 := @RankCircuits.Cash.Proof.left0 ℝ _ q346 q533 q156 RankCircuits.Cash.Proof.z q533 q619 (@RankCircuits.Cash.Proof.azl ℝ q5 q533)
                                             have q621 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q99 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                             let q622 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q99
                                             let q623 := RankCircuits.Cash.Proof.node q622 q469
                                             have q624 := @RankCircuits.Cash.Proof.left0 ℝ _ q173 q469 q173 q622 q623 q621 (@RankCircuits.Cash.Proof.aj ℝ q5 q622 q469)
                                             have q625 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q624 (@RankCircuits.Cash.Proof.aj ℝ q5 q590 q623)
                                             let q626 := RankCircuits.Cash.Proof.node q590 q623
                                             have q627 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q620 q625 (@RankCircuits.Cash.Proof.aj ℝ q5 q533 q626)
                                             have q628 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q618 q627 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                             have q630 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                             have q631 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q171 q630
                                             have q632 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q46 (⟨500000, 0, 0⟩) (⟨0, 500000, 0⟩) rfl
                                             have q633 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q182 (⟨0, 1000000000000, 0⟩) (⟨1000000000000, 0, 0⟩) rfl
                                             have q634 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q635 := @RankCircuits.Cash.Proof.both ℝ _ q202 q81 q498 q439 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q633 q634 q6
                                             have q636 := @RankCircuits.Cash.Proof.both ℝ _ q149 q420 q462 q549 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q632 q635 q6
                                             have q637 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q255 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q638 := @RankCircuits.Cash.Proof.left0 ℝ _ q256 q274 q485 RankCircuits.Cash.Proof.z q274 q637 (@RankCircuits.Cash.Proof.azl ℝ q5 q274)
                                             have q639 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q269 (⟨2000000, 0, 0⟩) (⟨0, 2000000, 0⟩) rfl
                                             have q640 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q322 (⟨0, 500000000000, 0⟩) (⟨500000000000, 0, 0⟩) rfl
                                             have q641 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q639 q640 q6
                                             have q642 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q132 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                             have q643 := @RankCircuits.Cash.Proof.both ℝ _ q374 q133 q611 q452 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q641 q642 q6
                                             have q644 := @RankCircuits.Cash.Proof.both ℝ _ q282 q394 q485 q613 q274 RankCircuits.Cash.Proof.z q274 q638 q643 (@RankCircuits.Cash.Proof.azr ℝ q5 q274)
                                             have q645 := @RankCircuits.Cash.Proof.both ℝ _ q423 q397 q553 q615 RankCircuits.Cash.Proof.z q274 q274 q636 q644 (@RankCircuits.Cash.Proof.azl ℝ q5 q274)
                                             have q646 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q274
                                             have q647 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q631 q645 q646
                                             have q648 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q267 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                             have q649 := @RankCircuits.Cash.Proof.left1 ℝ _ q38 q268 q533 RankCircuits.Cash.Proof.z q38 q648 (@RankCircuits.Cash.Proof.azr ℝ q5 q38)
                                             have q650 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q181 (⟨500000000000, 0, 0⟩) (⟨0, 500000000000, 0⟩) rfl
                                             have q651 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q191 (⟨500000000000, 0, 0⟩) (⟨0, 500000000000, 0⟩) rfl
                                             have q652 := @RankCircuits.Cash.Proof.both ℝ _ q343 q405 q589 q344 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q650 q651 q6
                                             have q653 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q99 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                             have q654 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q48 (⟨0, 500000, 0⟩) (⟨500000, 0, 0⟩) rfl
                                             have q655 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q115 (⟨0, 500000, 0⟩) (⟨500000, 0, 0⟩) rfl
                                             have q656 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q654 q655 q6
                                             have q657 := @RankCircuits.Cash.Proof.both ℝ _ q275 q410 q622 q469 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q653 q656 q6
                                             have q658 := @RankCircuits.Cash.Proof.both ℝ _ q412 q413 q590 q623 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q652 q657 q6
                                             have q659 := @RankCircuits.Cash.Proof.both ℝ _ q428 q415 q533 q626 q38 RankCircuits.Cash.Proof.z q38 q649 q658 (@RankCircuits.Cash.Proof.azr ℝ q5 q38)
                                             have q660 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q647 q659 (@RankCircuits.Cash.Proof.aj ℝ _ _ q38)
                                             have q665 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q89 rfl
                                             have q666 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q78) rfl
                                             have q667 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q79
                                             have q668 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q220 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                               (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q79 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q79) q665 q666 q667
                                             have q669 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q225 q228) q668
                                             have q670 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q9
                                             have q671 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q9) (RankCircuits.Cash.Proof.node q79 q256)
                                             have q672 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q670 (@RankCircuits.Cash.Proof.aj ℝ q5 q79 q256) q671
                                             have q673 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q669 q258 q672
                                             have q674 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.azl ℝ q5 q9)
                                             let q675 := RankCircuits.Cash.Proof.node q256 q24
                                             have q676 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q24 q256) (@RankCircuits.Cash.Proof.aj ℝ q5 q79 q675)
                                             let q677 := RankCircuits.Cash.Proof.node q79 q675
                                             have q678 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q674 q676 (@RankCircuits.Cash.Proof.aj ℝ q5 q9 q677)
                                             have q679 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q9 q677) q38
                                             have q680 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q678 q679
                                             have q682 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q441 (RankCircuits.Cash.Proof.heqMul _ _ _ q482 q492) (@RankCircuits.Cash.Proof.both ℝ _ q439 q438 _ _ _ q173 _
                                               (@RankCircuits.Cash.Proof.right1 ℝ _ q174 q485 q439 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q439 q485) (@RankCircuits.Cash.Proof.aj ℝ _ q174 _))
                                               (@RankCircuits.Cash.Proof.right0 ℝ _ q489 q173 q438 _ q173 q558 (@RankCircuits.Cash.Proof.azl ℝ _ q173)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q173))
                                             have q683 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q74 rfl
                                             let q684 := RankCircuits.Cash.Proof.node q220 q81
                                             have q685 := @RankCircuits.Cash.Proof.mulL ℝ _ q61 q116 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13) q220 q81 q684 q683 q77 (@RankCircuits.Cash.Proof.aj ℝ q5 q220 q81)
                                             have q686 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q15 q685 (@RankCircuits.Cash.Proof.ajs ℝ q5 q28 q684)
                                             have q687 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q120 q72 q686
                                             have q688 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q176 q687 (@RankCircuits.Cash.Proof.both ℝ _ q174 q173 q684 q28 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q174 q684)
                                               (@RankCircuits.Cash.Proof.ajs ℝ _ q173 q28) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                             let q689 := RankCircuits.Cash.Proof.node q684 q274
                                             have q690 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q274 q684) (@RankCircuits.Cash.Proof.aj ℝ q5 q174 q689)
                                             have q691 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q99 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             let q692 := RankCircuits.Cash.Proof.node q28 q102
                                             have q693 := @RankCircuits.Cash.Proof.right1 ℝ _ q28 q173 q275 q102 q692 q691 (@RankCircuits.Cash.Proof.aj ℝ q5 q28 q102)
                                             have q694 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q174 q689) q692
                                             have q695 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q690 q693 q694
                                             have q697 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                             have q698 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q699 := @RankCircuits.Cash.Proof.right1 ℝ _ q220 q81 q439 RankCircuits.Cash.Proof.z q220 q698 (@RankCircuits.Cash.Proof.azr ℝ q5 q220)
                                             let q700 := RankCircuits.Cash.Proof.node q485 q274
                                             have q701 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q699 (@RankCircuits.Cash.Proof.aj ℝ q5 q485 q274) (@RankCircuits.Cash.Proof.aj ℝ q5 q220 q700)
                                             let q702 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q8
                                             let q703 := RankCircuits.Cash.Proof.node q220 q700
                                             have q704 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q697 q701 (@RankCircuits.Cash.Proof.aj ℝ q5 q702 q703)
                                             have q705 := @RankCircuits.Cash.Proof.right1 ℝ _ q28 q102 q173 RankCircuits.Cash.Proof.z q28 q100 (@RankCircuits.Cash.Proof.azr ℝ q5 q28)
                                             have q706 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q702 q703) q28
                                             have q707 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q704 q705 q706
                                             have q709 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q710 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q711 := @RankCircuits.Cash.Proof.both ℝ _ q256 q24 q485 q274 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q637 q710 q6
                                             have q712 := @RankCircuits.Cash.Proof.both ℝ _ q79 q675 q220 q700 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q218 q711 q6
                                             have q713 := @RankCircuits.Cash.Proof.both ℝ _ q9 q677 q702 q703 q174 RankCircuits.Cash.Proof.z q174 q709 q712 (@RankCircuits.Cash.Proof.azr ℝ q5 q174)
                                             have q714 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q715 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q713 q714 (@RankCircuits.Cash.Proof.azr ℝ q5 q174)
                                             have q718 := fun (q1 : ¬q3 ≤ 2 * T.q) => have q263 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q262 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                               have q281 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q112 q263 q280 :);
                                               have q288 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q258 q281 q287 :);
                                               have q389 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q288 q373 q388 :);
                                               have q418 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q251 q389 q417 :);
                                               have q432 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q85 q418 q431 :);
                                               have q507 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q263 q69 q506 :); have q512 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q507 q107 q511 :);
                                               have q526 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q263 q514 q525 :); have q538 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q526 q107 q537 :);
                                               have q539 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q512 q538 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ q535 q533 _
                                               (@RankCircuits.Cash.Proof.right1 ℝ _ q535 _ _ _ q535 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q132 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q535))
                                               (@RankCircuits.Cash.Proof.right0 ℝ _ q532 q533 _ _ q533 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q504 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q533))
                                               (@RankCircuits.Cash.Proof.aj ℝ _ q535 q533)) :); have q548 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q500 q539 q547 :);
                                               have q565 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q474 q548 q564 :);
                                               have q629 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q565 q607 q628 :);
                                               have q661 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q432 q629 q660 :); have q663 := (fun
                                               (q44 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q26 q28)) =>
                                               have q662 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q44 q661 (@RankCircuits.Cash.Proof.both ℝ _ q26 q28 _ q38 _ _ _
                                               (@RankCircuits.Cash.Proof.both ℝ _ _ q24 _ q274 _ _ _ q34 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q21 _ _ (@Eq.refl Bool true)) q6) q35 q6) :); (RankCircuits.Cash.Proof.hfalse q662 :) :);
                                               have q664 := (Or.resolve_left (Or.imp q32 q42 (And.right (And.right q43))) q663 :); have q681 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ q664 q673 q680 :);
                                               have q696 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q263 q688 q695 :);
                                               have q708 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q682 q696 q707 :);
                                               have q716 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q681 q708 q715 :);
                                               have q717 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q11 q716 q171 :); (RankCircuits.Cash.Proof.hfalse q717 :)
                                             exact Classical.byContradiction q718))
  rw [← mul_div_assoc,lt_div_iff₀ g.δ_pos,one_mul] at l
  rw [← mul_div_assoc,div_lt_iff₀ g.δ_pos] at r
  exact ⟨l,r⟩

/-- For `w = 0`, any momentum sum forces X bin to match Z bin. Indeed
the Y vertical is tiny compared with bin spacing and X and Z have tight
vertical localization in their bins. -/
lemma rigid {i j k : T.Bin} {x y z : ℝ} (hx : |x-1| ≤ T.h/2)
    (hy : |y-T.δ| ≤ T.q*T.δ) (hz : |z-(1+T.δ)| ≤ T.h/2)
    (e : T.c i*x + T.c j*y = T.c k*z) (w : T.w = 0) :
    i = k := by
  by_contra ne
  have gi := g.gap ne
  have gk := g.gap (Ne.symm ne)
  rw [abs_sub_comm] at gk
  refine (add_lt_add gi gk).not_ge ?_
  have ⟨yl,yr⟩ := g.in_y j hy
  have a := mul_le_mul_of_nonneg_left hx (T.c_pos i).le
  have b := mul_le_mul_of_nonneg_left hz (T.c_pos k).le
  have aux (i : T.Bin) (u : ℝ) : T.c i * |u| = |T.c i * u| := by
    rw [abs_mul,abs_of_pos (T.c_pos _)]
  rw [aux,abs_le] at a b
  have ck : T.c k*T.δ ≤ 2*T.δ :=
    mul_le_mul_of_nonneg_right ((g.right k).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                                       have q8 := fun (q1 : ¬2 - 32 * T.q ≤ 2) => have q4 : (T.h : ℝ) ≤ T.q := ((And.left (And.right (tiny g))) :); have q5 : (0 : ℝ) < T.h := ((And.left (tiny g)) :);
                                                         have q6 : (2 : ℝ) < (2 - 32 * T.q) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q4 + q5 + (1 / 32) * q6 : (0 : ℝ) < 0) :)
                                                       exact Classical.byContradiction q8))) g.δ_pos.le
  have qh := mul_nonneg g.q_pos.le g.h_pos.le
  have slack (i : T.Bin) := mul_le_mul_of_nonneg_right
    (show 1 ≤ T.c i by (set_option backward.isDefEq.respectTransparency false in
                        have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                        have qq8 := fun (qq1 : ¬1 ≤ c T i) => have qq2 : ((c T i) : ℝ) < 1 := ((not_le.mp qq1) :); have qq3 : (0 : ℝ) < T.h := ((And.left (tiny g)) :); have qq5 : ((1 + 32 * T.q) : ℝ) ≤ (c T i) := ((left g i) :);
                          have qq6 : (T.h : ℝ) ≤ T.q := ((And.left (And.right (tiny g))) :); (lt_irrefl _ (by linear_combination qq2 + 32 * qq3 + qq5 + 32 * qq6 : (0 : ℝ) < 0) :)
                        exact Classical.byContradiction qq8)) qh
  rcases abs_choice (T.c i - T.c k) with h|h <;> rw [h] <;>
    linarith only [a,b,e,ck,yl,yr,g.δ_pos,mul_pos (T.c_pos k) g.δ_pos,
      qh,g.rig w,slack i,slack k]

end Good
end Tint
end OAI.NumberTheory.EllipticRank.Apex
