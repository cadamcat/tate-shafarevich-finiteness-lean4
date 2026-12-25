-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Housing.Basic
public import OAI.NumberTheory.EllipticRank.Housing.MCash
public import OAI.NumberTheory.RankCircuits.Cash.L

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

namespace Env.Valid

variable {e : Env} (v : e.Valid)
include v

theorem small :
    1000 ≤ (e.d : ℝ) ∧ 0 < e.s ∧ (e.d : ℝ)^2 * e.s ≤ 1 :=
  ⟨v.d_lo, v.s_pos, v.s_hi⟩

theorem scales :
    1000 ≤ (e.d : ℝ) ∧ 0 < e.s ∧ (e.d : ℝ)^2 * e.s ≤ 1 ∧
    1 / e.s ^ 1000 ≤ e.zmin ∧ e.zmin ≤ e.M ∧
    0 < e.eps ∧ e.eps * e.M ^ 10 ≤ 1 :=
  ⟨v.d_lo, v.s_pos, v.s_hi, v.z_lo, v.m_lo, v.eps_pos, v.eps_hi⟩




theorem M_pos : 0 < e.M := by (set_option backward.isDefEq.respectTransparency false in
                               let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               let q3 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.zmin 1 RankCircuits.Cash.Proof.eps)
                               have q4 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q3
                               let q5 := RankCircuits.Cash.Proof.pre e.M 1 RankCircuits.Cash.Proof.eps
                               have q6 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                               have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q8 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q7 (@RankCircuits.Cash.Proof.azl ℝ q2 q3)
                               have q10 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s)
                               have q11 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                               have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 1 1 q11) rfl
                               have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q10 q12
                               have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 1 q11) rfl
                               have q15 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q13 (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s) q14
                               have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 3 3 q11) rfl
                               have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q16
                               have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 6 1 q11) rfl
                               have q19 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s) q18
                               have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 7 7 q11) rfl
                               have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
                               have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 14 1 q11) rfl
                               have q23 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s) q22
                               have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 15 15 q11) rfl
                               have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                               have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 30 1 q11) rfl
                               have q27 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q25 (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s) q26
                               have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 31 31 q11) rfl
                               have q29 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q27 q28
                               have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 62 62 q11) rfl
                               have q31 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q29 q30
                               have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 124 1 q11) rfl
                               have q33 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q31 (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s) q32
                               have q34 := RankCircuits.Cash.Proof.preB e.s _ _ _ 125 125 q11
                               have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                               have q36 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q33 q35
                               have q37 := RankCircuits.Cash.Proof.preB e.s _ _ _ 250 250 q11
                               have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                               have q39 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q36 q38
                               have q40 := RankCircuits.Cash.Proof.preB e.s _ _ _ 500 500 q11
                               have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                               have q42 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q39 q41
                               let q43 := e.s ^ 1000
                               let q44 := q43⁻¹
                               have q45 := RankCircuits.Cash.Proof.invOther _ _ _ _ q42 q42 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q44)
                               have q46 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Real.log q43⁻¹)
                               have q48 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q43)
                               have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre e.s 1000 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q55 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1000 RankCircuits.Cash.Proof.eps))
                               have q56 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q42 q54) q55
                               have q72 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                               have q73 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q72
                               have q74 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps))
                               have q75 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s) q73 q74
                               have q76 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q75 (And.left (And.right (scales v)))
                               have q78 := fun (q71 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q12 1 1 _
                                 (RankCircuits.Cash.L.packD _ _ q76) (RankCircuits.Cash.L.packD _ _ q76) q71 rfl
                               have q80 := fun (q70 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 3 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q14 _ 1 _
                                 (RankCircuits.Cash.L.refute _ _ q78) (RankCircuits.Cash.L.packD _ _ q76) q70 rfl
                               have q82 := fun (q69 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 6 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q16 _ _ _
                                 (RankCircuits.Cash.L.refute _ _ q80) (RankCircuits.Cash.L.refute _ _ q80) q69 rfl
                               have q84 := fun (q68 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 7 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q18 _ 1 _
                                 (RankCircuits.Cash.L.refute _ _ q82) (RankCircuits.Cash.L.packD _ _ q76) q68 rfl
                               have q86 := fun (q67 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 14 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _
                                 (RankCircuits.Cash.L.refute _ _ q84) (RankCircuits.Cash.L.refute _ _ q84) q67 rfl
                               have q88 := fun (q66 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 15 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ 1 _
                                 (RankCircuits.Cash.L.refute _ _ q86) (RankCircuits.Cash.L.packD _ _ q76) q66 rfl
                               have q90 := fun (q65 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 30 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ _ _
                                 (RankCircuits.Cash.L.refute _ _ q88) (RankCircuits.Cash.L.refute _ _ q88) q65 rfl
                               have q92 := fun (q64 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 31 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ 1 _
                                 (RankCircuits.Cash.L.refute _ _ q90) (RankCircuits.Cash.L.packD _ _ q76) q64 rfl
                               have q94 := fun (q63 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 62 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _
                                 (RankCircuits.Cash.L.refute _ _ q92) (RankCircuits.Cash.L.refute _ _ q92) q63 rfl
                               have q96 := fun (q62 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 124 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ _ _ (RankCircuits.Cash.L.refute _ _ q94) (RankCircuits.Cash.L.refute _ _ q94) q62 rfl
                               have q98 := fun (q61 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 125 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ 1 _ (RankCircuits.Cash.L.refute _ _ q96) (RankCircuits.Cash.L.packD _ _ q76) q61 rfl
                               have q100 := fun (q60 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 250 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q35 _ _ _ (RankCircuits.Cash.L.refute _ _ q98) (RankCircuits.Cash.L.refute _ _ q98) q60 rfl
                               have q102 := fun (q59 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 500 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q38 _ _ _ (RankCircuits.Cash.L.refute _ _ q100) (RankCircuits.Cash.L.refute _ _ q100) q59 rfl
                               have q104 := fun (q58 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1000 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q41 _ _ _ (RankCircuits.Cash.L.refute _ _ q102) (RankCircuits.Cash.L.refute _ _ q102) q58 rfl
                               have q105 := RankCircuits.Cash.L.negD _ _ _ q54 (RankCircuits.Cash.L.refute _ _ q104)
                               have q107 := fun (q53 : q43 ≤ 0) => have q57 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q56 q53 :); have q106 := (RankCircuits.Cash.L.intersect _ 5 2
                                 (RankCircuits.Cash.L.packD _ _ q57) q105 :); (RankCircuits.Cash.L.botD _ q106 :)
                               have q108 := fun (q47 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q44 1 RankCircuits.Cash.Proof.eps)) 6) => have q52 := (fun (q49 : 0 < q44) =>
                                 have q50 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q44 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q44)
                                 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q49 :);
                                 have q51 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q50) q47 :); (RankCircuits.Cash.L.botD _ q51 :) :); (Or.elim (And.left (And.right q48)) q52 q107 :)
                               have q109 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre q44 1 RankCircuits.Cash.Proof.eps)
                               have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 (@Eq.refl Bool true)
                               have q111 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.normAtom ℝ q2 q44) q110
                               have q112 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 1 q43) q111
                               have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre q44 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q114 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.zmin) (RankCircuits.Cash.Proof.normNeg _ _ _ q112 q113) (@RankCircuits.Cash.Proof.ajs ℝ _ q3 _)
                               have q115 := And.left (And.right (And.right (And.right (scales v))))
                               have q116 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q114 q115
                               have q117 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre e.zmin 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q118 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre q44 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q119 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q118 q117 q72
                               have q120 := RankCircuits.Cash.L.negD _ _ 5 q119 (RankCircuits.Cash.L.packD _ _ q116)
                               have q121 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre e.zmin 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q122 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q113 q121 q72
                               have q123 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q118 (@RankCircuits.Cash.Proof.azl ℝ q2 q3)
                               have q124 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log q43⁻¹) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q125 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q3) 1 RankCircuits.Cash.Proof.eps))
                               have q126 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q124 q125
                               have q127 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log q43⁻¹) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q128 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q3) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q129 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q127 q128 q72
                               have q130 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log q43⁻¹) 1 RankCircuits.Cash.Proof.eps))
                                 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q3) 1 RankCircuits.Cash.Proof.eps)))
                               have q132 := fun (q9 : RankCircuits.Cash.L.D q3 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q4 (RankCircuits.Cash.L.linkGiven _ _ _ q45 q46) q123 q126 _ _ 5 7 q9
                                 (RankCircuits.Cash.L.refute _ _ q108) (RankCircuits.Cash.L.negD _ _ 6 q122 q120) (RankCircuits.Cash.L.negD _ _ _ q129 q130) (@Eq.refl Bool true)
                               have q133 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q134 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.M) q133
                               have q135 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                               have q136 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q134 q135
                               have q139 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q133 q121 q72
                               have q140 := And.right (And.right (And.right (And.right (scales v))))
                               have q141 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.M)
                                 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.zmin) q117) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (And.left q140)
                               have q142 := RankCircuits.Cash.L.negD _ _ 5 q139 (RankCircuits.Cash.L.packD _ _ q141)
                               have q143 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q144 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q143 q125
                               have q145 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q146 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q145 q128 q72
                               have q147 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨1, 0, 0⟩ q5)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q3) 1 RankCircuits.Cash.Proof.eps)))
                               have q149 := fun (q1 : ¬0 < e.M) => have q137 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q136 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                 have q138 := (RankCircuits.Cash.L.negD _ _ 5 q7 (RankCircuits.Cash.L.packD _ _ q137) :);
                                 (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q4 q6 q8 q144 _ 6 6 7 (RankCircuits.Cash.L.refute _ _ q132) q138 q142 (RankCircuits.Cash.L.negD _ _ _ q146 q147) (@Eq.refl Bool true) :)
                               exact Classical.byContradiction q149)

theorem z_pos : 0 < e.zmin := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                  let q3 := RankCircuits.Cash.Proof.pre e.zmin 1 RankCircuits.Cash.Proof.eps
                                  have q4 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                  have q5 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s)
                                  have q6 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                  have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 1 1 q6) rfl
                                  have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 1 q6) rfl
                                  have q9 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q5 q7) (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s) q8
                                  have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 3 3 q6) rfl
                                  have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 6 1 q6) rfl
                                  have q12 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10) (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s) q11
                                  have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 7 7 q6) rfl
                                  have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q12 q13
                                  have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 14 1 q6) rfl
                                  have q16 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q14 (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s) q15
                                  have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 15 15 q6) rfl
                                  have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
                                  have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 30 1 q6) rfl
                                  have q20 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s) q19
                                  have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 31 31 q6) rfl
                                  have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q21
                                  have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 62 62 q6) rfl
                                  have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
                                  have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 124 1 q6) rfl
                                  have q26 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q24 (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s) q25
                                  have q27 := RankCircuits.Cash.Proof.preB e.s _ _ _ 125 125 q6
                                  have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                                  have q29 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q26 q28
                                  have q30 := RankCircuits.Cash.Proof.preB e.s _ _ _ 250 250 q6
                                  have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                                  have q32 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q29 q31
                                  have q33 := RankCircuits.Cash.Proof.preB e.s _ _ _ 500 500 q6
                                  have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                  have q35 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q32 q34
                                  let q36 := e.s ^ 1000
                                  let q37 := q36⁻¹
                                  have q38 := RankCircuits.Cash.Proof.invOther _ _ _ _ q35 q35 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q37)
                                  have q39 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Real.log q36⁻¹)
                                  have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q42 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.zmin) q41
                                  have q43 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                  have q44 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q42 q43
                                  have q48 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q36)
                                  have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre e.s 1000 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q55 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1000 RankCircuits.Cash.Proof.eps))
                                  have q56 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q35 q54) q55
                                  have q72 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                  have q73 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q72
                                  have q74 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps))
                                  have q75 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s) q73 q74
                                  have q76 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q75 (And.left (And.right (scales v)))
                                  have q78 := fun (q71 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q7 1 1 _ (RankCircuits.Cash.L.packD _ _ q76) (RankCircuits.Cash.L.packD _ _ q76) q71 rfl
                                  have q80 := fun (q70 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q8 _ 1 _ (RankCircuits.Cash.L.refute _ _ q78) (RankCircuits.Cash.L.packD _ _ q76) q70 rfl
                                  have q82 := fun (q69 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q10 _ _ _ (RankCircuits.Cash.L.refute _ _ q80) (RankCircuits.Cash.L.refute _ _ q80) q69 rfl
                                  have q84 := fun (q68 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 7 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q11 _ 1 _ (RankCircuits.Cash.L.refute _ _ q82) (RankCircuits.Cash.L.packD _ _ q76) q68 rfl
                                  have q86 := fun (q67 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 14 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q13 _ _ _ (RankCircuits.Cash.L.refute _ _ q84) (RankCircuits.Cash.L.refute _ _ q84) q67 rfl
                                  have q88 := fun (q66 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 15 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q15 _ 1 _ (RankCircuits.Cash.L.refute _ _ q86) (RankCircuits.Cash.L.packD _ _ q76) q66 rfl
                                  have q90 := fun (q65 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 30 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _ (RankCircuits.Cash.L.refute _ _ q88) (RankCircuits.Cash.L.refute _ _ q88) q65 rfl
                                  have q92 := fun (q64 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 31 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ 1 _ (RankCircuits.Cash.L.refute _ _ q90) (RankCircuits.Cash.L.packD _ _ q76) q64 rfl
                                  have q94 := fun (q63 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 62 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q21 _ _ _ (RankCircuits.Cash.L.refute _ _ q92) (RankCircuits.Cash.L.refute _ _ q92) q63 rfl
                                  have q96 := fun (q62 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 124 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ _ _ (RankCircuits.Cash.L.refute _ _ q94) (RankCircuits.Cash.L.refute _ _ q94) q62 rfl
                                  have q98 := fun (q61 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 125 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q25 _ 1 _ (RankCircuits.Cash.L.refute _ _ q96) (RankCircuits.Cash.L.packD _ _ q76) q61 rfl
                                  have q100 := fun (q60 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 250 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ (RankCircuits.Cash.L.refute _ _ q98) (RankCircuits.Cash.L.refute _ _ q98) q60 rfl
                                  have q102 := fun (q59 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 500 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q31 _ _ _ (RankCircuits.Cash.L.refute _ _ q100) (RankCircuits.Cash.L.refute _ _ q100) q59 rfl
                                  have q104 := fun (q58 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1000 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ _ _ (RankCircuits.Cash.L.refute _ _ q102) (RankCircuits.Cash.L.refute _ _ q102) q58 rfl
                                  have q105 := RankCircuits.Cash.L.negD _ _ _ q54 (RankCircuits.Cash.L.refute _ _ q104)
                                  have q107 := fun (q53 : q36 ≤ 0) => have q57 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q56 q53 :); have q106 := (RankCircuits.Cash.L.intersect _ 5 2
                                    (RankCircuits.Cash.L.packD _ _ q57) q105 :); (RankCircuits.Cash.L.botD _ q106 :)
                                  have q108 := fun (q47 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q37 1 RankCircuits.Cash.Proof.eps)) 6) => have q52 := (fun (q49 : 0 < q37) =>
                                    have q50 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q37 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q37)
                                    (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q49 :);
                                    have q51 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q50) q47 :); (RankCircuits.Cash.L.botD _ q51 :) :); (Or.elim (And.left (And.right q48)) q52 q107 :)
                                  have q109 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre q37 1 RankCircuits.Cash.Proof.eps)
                                  have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 (@Eq.refl Bool true)
                                  have q111 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.normAtom ℝ q2 q37) q110
                                  have q112 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 1 q36) q111
                                  have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre q37 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q114 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.zmin) (RankCircuits.Cash.Proof.normNeg _ _ _ q112 q113) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  have q115 := And.left (And.right (And.right (And.right (scales v))))
                                  have q116 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q114 q115
                                  have q117 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                  have q118 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre q37 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q119 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q118 q117
                                  have q120 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log q36⁻¹) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q121 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                    ⟨1, 0, 0⟩ q3)) 1 RankCircuits.Cash.Proof.eps))
                                  have q122 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q120 q121
                                  have q123 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                    ⟨1, 0, 0⟩ q3)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log q36⁻¹) 1 RankCircuits.Cash.Proof.eps)))
                                  have q125 := fun (q1 : ¬0 < e.zmin) => have q45 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q44 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                    have q46 := (RankCircuits.Cash.L.negD _ _ 5 q40 (RankCircuits.Cash.L.packD _ _ q45) :);
                                    (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q4 (RankCircuits.Cash.L.linkGiven _ _ _ q38 q39) q119 q122 6 _ 5 _ q46 (RankCircuits.Cash.L.refute _ _ q108) (RankCircuits.Cash.L.packD _ _ q116) q123
                                       (@Eq.refl Bool true) :)
                                  exact Classical.byContradiction q125)

theorem d_pos : 0 < e.d := by (set_option backward.isDefEq.respectTransparency false in
                               let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast e.d)
                               have q5 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast e.d) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q6 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast e.d) 1 RankCircuits.Cash.Proof.eps))
                               have q7 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q4 q5) q6
                               have q8 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                               have q9 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1000, 0, 0⟩) rfl
                               have q10 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                               have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) q10 rfl
                               have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                               have q13 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 1000) q12
                               have q14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 q13 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                               have q15 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q14 (d_lo v)
                               have q16 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q8 q9 q11) q15 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q12
                                 (@RankCircuits.Cash.Proof.azl ℝ _ _))
                               have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast e.d) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q19 := fun (q1 : ¬0 < e.d) => have q3 := (@RankCircuits.Cash.Proof.sendCmp ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge e.d 0 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                 have q18 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q7 q3) q16 q17 :); (RankCircuits.Cash.Proof.hfalse q18 :)
                               exact Classical.byContradiction q19)

theorem d_real_pos : 0 < (e.d : ℝ) := by (set_option backward.isDefEq.respectTransparency false in
                                          have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                          have q6 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast e.d))) => have q2 : ((Nat.cast e.d) : ℝ) ≤ 0 := ((not_lt.mp q1) :); have q4 : (1000 : ℝ) ≤ (Nat.cast e.d) := ((d_lo v) :);
                                            (lt_irrefl _ (by linear_combination q2 + q4 : (0 : ℝ) < 0) :)
                                          exact Classical.byContradiction q6)

theorem delta_pos : 0 < e.delta :=
  mul_pos v.eps_pos (pow_pos v.s_pos _)

theorem guard_pos : 0 < e.guard := pow_pos v.s_pos _
theorem margin_pos : 0 < e.margin := pow_pos v.s_pos _
theorem dust_pos : 0 < e.dust := pow_pos v.s_pos _

theorem guard_lt : e.guard < 1 := by (set_option backward.isDefEq.respectTransparency false in
                                      let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                      let q4 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 5 RankCircuits.Cash.Proof.eps)
                                      let q5 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4) 1 RankCircuits.Cash.Proof.eps
                                      let q6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                      have q7 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q4
                                      have q8 := @RankCircuits.Cash.L.linkOne ℝ q3 RankCircuits.Cash.L.Rules.realLaw
                                      have q9 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q10 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.azl ℝ q3 q4)
                                      have q11 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
                                      have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre e.s 5 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q14 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                      have q15 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q12 q13 q14
                                      have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre e.s 5 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q17 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q9 q16 q14
                                      have q18 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s)
                                      have q19 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                      have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 1 1 q19) rfl
                                      have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q20
                                      have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 2 q19) rfl
                                      have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
                                      have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 4 1 q19) rfl
                                      have q25 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q23 (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q24
                                      have q26 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q12
                                      have q27 := @RankCircuits.Cash.Proof.ajs ℝ q3 q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                      have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q25 q26 q27
                                      have q34 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                                      have q35 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                      have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q37 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                      have q38 := RankCircuits.Cash.L.log2Upper _ _ q35 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q36 q37)
                                      have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q19 rfl
                                      have q40 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q40 rfl
                                      have q42 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q39 q41 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q43 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q34 q42 (RankCircuits.Cash.L.packD _ _ q38)
                                      have q44 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                        (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q43
                                      have q45 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨427504694996232486039, 0, 89284999999⟩) rfl
                                      have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨427504694996232486039, 0, 89284999999⟩) (⟨427504694996232486039, 0, 89284999999⟩) q19 rfl
                                      have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨427504694996232486039, 0, 89284999999⟩) (⟨0, 123351779005620, 17856⟩) q40 rfl
                                      have q48 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q46 q47 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q49 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q44 q45 q48
                                      let q51 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 1 RankCircuits.Cash.Proof.eps
                                      let q52 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51
                                      let q53 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q52) 1 RankCircuits.Cash.Proof.eps
                                      let q54 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53
                                      let q55 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q54 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q56 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q52
                                      have q57 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                      have q58 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨8, 0, 0⟩) rfl
                                      have q59 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨125, 0, 0⟩) rfl
                                      have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨125, 0, 0⟩) (⟨1000, 0, 0⟩) q19 rfl
                                      have q61 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl
                                      have q62 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                                      have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q19 rfl
                                      have q64 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                      have q65 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q35 q35 (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl)
                                        (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q19 rfl) (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q35 q61 q62 q63 q64
                                      have q66 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q67 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q65 q57 q58 q59 q60 q66
                                      have q68 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1000, 0⟩) (⟨1000, 0, 0⟩) rfl
                                      have q69 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q52 (RankCircuits.Cash.Proof.leaf
                                        ⟨1000, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q52 q68 (@RankCircuits.Cash.Proof.azl ℝ q3 q52)
                                      have q70 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1000, 0, 0⟩) rfl
                                      have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) q19 rfl
                                      have q72 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q70 q71 (RankCircuits.Cash.L.packD _ _ q11)
                                      have q73 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999⟩) rfl
                                      have q74 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast e.d)
                                      have q75 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                                      have q76 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 1000) q75
                                      have q77 := @RankCircuits.Cash.Proof.ajs ℝ q3 q52 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps)
                                      have q78 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q74 q76 q77
                                      have q79 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q78 (And.left (scales v))
                                      have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q81 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q68 q80 q14
                                      have q82 := RankCircuits.Cash.L.negD _ _ 5 q81 (RankCircuits.Cash.L.packD _ _ q79)
                                      have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) q19 rfl
                                      have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q51) rfl
                                      have q85 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q83 q84 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q86 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q73 q85 q82
                                      have q87 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q51 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
                                      have q88 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q12 q87 q14
                                      have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) q19 rfl
                                      have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q51) rfl
                                      have q91 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q52
                                      have q92 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q89 q90 q91
                                      have q93 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q70 q92 (RankCircuits.Cash.L.negD _ _ _ q88 q86)
                                      have q95 := fun (q50 : RankCircuits.Cash.L.D q55 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q56 q67 q69 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ q54 _ q54
                                        (@RankCircuits.Cash.Proof.left1 ℝ _ q54 _ _ _ q54 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q54)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                        (@RankCircuits.Cash.Proof.azr ℝ _ q54)) _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q3 q52) q72 q93 q50 rfl
                                      have q96 := @RankCircuits.Cash.L.unpackD ℝ q3 q55 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q95)
                                      have q97 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨10, 0, 0⟩) rfl
                                      have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨10, 0, 0⟩) (⟨0, 30, 0⟩) q40 rfl
                                      have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q53) (@Eq.refl Bool true)
                                      have q100 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) q100 rfl
                                      let q102 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q53
                                      have q103 := @RankCircuits.Cash.Proof.aj ℝ q3 q102 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q104 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q99 q101 q103
                                      have q105 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q102 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q106 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q104 q98 q105
                                      have q107 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q96 q97 q106
                                      have q108 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 123351779005620, 17856⟩) (⟨0, 30, 0⟩) (⟨0, 123351779541330, 17856⟩) rfl
                                      have q109 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 89284999999⟩ RankCircuits.Cash.Proof.eps) q102
                                      let q110 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 89284999999⟩ RankCircuits.Cash.Proof.eps) q102
                                      have q111 := @RankCircuits.Cash.Proof.aj ℝ q3 q110 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q112 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q109 q111
                                      have q113 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q110 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 123351779541330, 17856⟩ (RankCircuits.Cash.Proof.pre
                                        (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q114 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q112 q108 q113
                                      have q115 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q49 q107 q114
                                      have q116 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 35713⟩) rfl
                                      have q117 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q117 rfl
                                      have q119 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨35714, 0, 0⟩) (⟨1, 0, 0⟩) (⟨35714, 0, 0⟩) q119 rfl
                                      have q121 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                      have q122 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨35714, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q123 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q121 q122
                                      have q124 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q35 q57 q62 q59 q118 q120 q123 (@Eq.refl Bool true)
                                      have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨35714, 0, 0⟩) (⟨1, 0, 35713⟩) (⟨1, 0, 0⟩) q100 rfl
                                      have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 35713⟩) (⟨0, 124388, 17856⟩) q40 rfl
                                      have q127 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q125 q126 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q128 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q116 q127 (RankCircuits.Cash.L.packD _ _ q124)
                                      have q129 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 124388, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q128
                                      have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q100 rfl
                                      have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 124388, 17856⟩) (⟨10, 0, 0⟩) (⟨0, 1243880, 17856⟩) q40 rfl
                                      have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q130 q131 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q133 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q129 q97 q132
                                      have q134 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl
                                      have q135 := RankCircuits.Cash.Proof.preB (Nat.cast e.d) _ _ _ 1 1 q19
                                      have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q135 rfl
                                      have q137 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q53 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q138 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 2 RankCircuits.Cash.Proof.eps
                                      let q139 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q138
                                      have q140 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q139
                                      have q141 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q53 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q142 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q139) 1 RankCircuits.Cash.Proof.eps
                                      let q143 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q142
                                      have q144 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q141 (@RankCircuits.Cash.Proof.azl ℝ q3 q143)
                                      have q145 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q56 q140 q136 q137 q144
                                      have q146 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q142 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q147 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q141 q146 q14
                                      have q148 := RankCircuits.Cash.L.negD _ _ 4 q147 (RankCircuits.Cash.L.packD _ _ q145)
                                      have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q53) rfl
                                      have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q142) rfl
                                      let q151 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q142
                                      have q152 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q149 q150 (@RankCircuits.Cash.Proof.aj ℝ q3 q54 q151)
                                      have q153 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q134 q152 q148
                                      have q154 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q54 q151) RankCircuits.Cash.Proof.Kind.eq q153
                                      have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q53) rfl
                                      have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 10, 0⟩) (⟨5, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q142) rfl
                                      let q157 := RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ q142
                                      have q158 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q53) q157
                                      have q159 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q155 q156 q158
                                      let q161 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps)
                                      let q162 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q161) 1 RankCircuits.Cash.Proof.eps
                                      let q163 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 4 RankCircuits.Cash.Proof.eps)
                                      let q164 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q163) 1 RankCircuits.Cash.Proof.eps
                                      let q165 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q164
                                      let q166 := RankCircuits.Cash.Proof.node q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q162) q165)
                                      have q167 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q163
                                      have q168 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q161
                                      let q169 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q164
                                      let q170 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q162
                                      have q171 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q162 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q164 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q173 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q171 q172 q14
                                      have q174 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q173 (@RankCircuits.Cash.Proof.azr ℝ q3 q6)
                                      have q175 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q167 q168 q7 q24 (@RankCircuits.Cash.Proof.ajs ℝ q3 q169 q170) q174
                                      let q179 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps)
                                      have q180 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q14
                                      have q181 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q180 (@RankCircuits.Cash.Proof.azr ℝ q3 q161)
                                      have q182 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q181 (And.left (And.right (scales v)))
                                      have q184 := fun (q178 : RankCircuits.Cash.L.D q179 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q20 1 1 _ (RankCircuits.Cash.L.packD _ _ q182) (RankCircuits.Cash.L.packD _ _ q182) q178 rfl
                                      have q186 := fun (q177 : RankCircuits.Cash.L.D q163 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ _ _ (RankCircuits.Cash.L.refute _ _ q184) (RankCircuits.Cash.L.refute _ _ q184) q177 rfl
                                      have q188 := fun (q176 : RankCircuits.Cash.L.D q4 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ 1 _ (RankCircuits.Cash.L.refute _ _ q186) (RankCircuits.Cash.L.packD _ _ q182) q176 rfl
                                      have q189 := @RankCircuits.Cash.L.weaken ℝ _ q4 1 3 rfl (RankCircuits.Cash.L.refute _ _ q188)
                                      have q191 := fun (q160 : RankCircuits.Cash.L.D q166 3) => RankCircuits.Cash.L.orClash _ _ _ _ q175 q189 q160
                                      have q192 := @RankCircuits.Cash.L.unpackD ℝ q3 q166 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q191)
                                      have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q5) (@Eq.refl Bool true)
                                      have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q162) rfl
                                      have q195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q164) rfl
                                      have q196 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q194 q195 (@RankCircuits.Cash.Proof.aj ℝ q3 q170 q169)
                                      let q197 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5
                                      have q198 := @RankCircuits.Cash.Proof.aj ℝ q3 q197 (RankCircuits.Cash.Proof.node q170 q169)
                                      have q199 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q193 q196 q198
                                      have q200 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q179
                                      have q201 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q162 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q202 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q162 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q203 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q179) 1 RankCircuits.Cash.Proof.eps
                                      let q204 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q203
                                      have q205 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q202 (@RankCircuits.Cash.Proof.azr ℝ q3 q204)
                                      have q206 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q168 q200 q20 q201 q205
                                      have q207 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q206)
                                      have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q203) (@Eq.refl Bool true)
                                      have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q162) rfl
                                      let q210 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q203
                                      have q211 := @RankCircuits.Cash.Proof.aj ℝ q3 q210 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q162)
                                      have q212 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q208 q209 q211
                                      have q213 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q162 (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                      let q214 := RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ q162
                                      have q215 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q213 (@RankCircuits.Cash.Proof.aj ℝ q3 q214 q169)
                                      let q216 := RankCircuits.Cash.Proof.node q197 q210
                                      have q217 := @RankCircuits.Cash.Proof.aj ℝ q3 q216 (RankCircuits.Cash.Proof.node q214 q169)
                                      have q218 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q197 q210) q215 q217
                                      have q219 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q192 q199) (RankCircuits.Cash.Proof.heqMul _ _ _ q207 q212) q218
                                      have q220 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q154 q159) q219 (@RankCircuits.Cash.Proof.right0 ℝ _ q216 _ _ _ _
                                        (@RankCircuits.Cash.Proof.left1 ℝ _ _ q157 q216 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q157 q216) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                      have q221 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q133 q220 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                        (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.right0 ℝ _ q214 q169 _ _ _
                                        (@RankCircuits.Cash.Proof.ajs ℝ _ _ q214) (@RankCircuits.Cash.Proof.aj ℝ _ _ q169)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                      have q222 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q53 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                      have q223 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 89284999999⟩ RankCircuits.Cash.Proof.eps)
                                      have q224 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q222 q223
                                      have q225 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                      let q226 := RankCircuits.Cash.Proof.node q157 q216
                                      have q227 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q225 (@RankCircuits.Cash.Proof.azl ℝ q3 q226)
                                      have q228 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 89284999999⟩ RankCircuits.Cash.Proof.eps) q226
                                      have q229 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q224 q227 q228
                                      have q230 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 123351779541330, 17856⟩) (⟨0, 1243880, 17856⟩) (⟨0, 123351780785210, 17856⟩) rfl
                                      have q231 := @RankCircuits.Cash.Proof.aj ℝ q3 q214 (RankCircuits.Cash.Proof.leaf ⟨0, 123351780785210, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q232 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q230 q231
                                      let q233 := RankCircuits.Cash.Proof.node q214 (RankCircuits.Cash.Proof.leaf ⟨0, 123351780785210, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q234 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q232 (@RankCircuits.Cash.Proof.aj ℝ q3 q233 q169)
                                      have q235 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 89284999999⟩ RankCircuits.Cash.Proof.eps) q226)
                                        (RankCircuits.Cash.Proof.node q233 q169)
                                      have q236 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q229 q234 q235
                                      have q237 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q115 q221 q236
                                      let q239 := RankCircuits.Cash.Proof.pre e.s 1 q138
                                      let q240 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q239
                                      let q241 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q240) 1 RankCircuits.Cash.Proof.eps
                                      let q242 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q241
                                      let q243 := RankCircuits.Cash.Proof.node q143 (RankCircuits.Cash.Proof.node q170 q242)
                                      have q244 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q240
                                      have q245 := RankCircuits.Cash.Proof.preR e.s _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q138)
                                      have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q245 rfl
                                      have q247 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q142 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      let q248 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q241
                                      have q249 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q171 (@RankCircuits.Cash.Proof.azl ℝ q3 q248)
                                      have q250 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q247 q249 (@RankCircuits.Cash.Proof.azl ℝ q3 q248)
                                      have q251 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q140 q168 q244 q246 (@RankCircuits.Cash.Proof.aj ℝ q3 q143 q170) q250
                                      have q255 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                      have q256 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q257 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q256 (@RankCircuits.Cash.Proof.azr ℝ q3 q54)
                                      have q258 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q257 q255 (@RankCircuits.Cash.Proof.azr ℝ q3 q54)
                                      have q260 := fun (q254 : RankCircuits.Cash.L.D q52 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q56 q67 q69 q258 _ _ _ _ q254 q72 q93 (@RankCircuits.Cash.L.topD ℝ q3 q55)
                                        (@Eq.refl Bool true)
                                      have q262 := fun (q253 : RankCircuits.Cash.L.D q139 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q136 _ _ _ (RankCircuits.Cash.L.refute _ _ q260) (RankCircuits.Cash.L.refute _ _ q260) q253 rfl
                                      have q264 := fun (q252 : RankCircuits.Cash.L.D q240 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q246 _ 1 _ (RankCircuits.Cash.L.refute _ _ q262) (RankCircuits.Cash.L.packD _ _ q182) q252 rfl
                                      have q265 := @RankCircuits.Cash.L.weaken ℝ _ q240 1 3 rfl (RankCircuits.Cash.L.refute _ _ q264)
                                      have q266 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q162 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q267 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q241 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q268 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q266 q267 q14
                                      have q269 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q146 q268 q14
                                      have q271 := fun (q238 : RankCircuits.Cash.L.D q243 3) => RankCircuits.Cash.L.orClash _ _ _ _ q251 q265 (RankCircuits.Cash.L.negD _ _ _ q269 q238)
                                      have q272 := @RankCircuits.Cash.L.unpackD ℝ q3 q243 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q271)
                                      have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) (⟨0, 5, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q142) rfl
                                      have q274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) (⟨0, 5, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q162) rfl
                                      have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q241) rfl
                                      have q276 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q274 q275 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      let q277 := RankCircuits.Cash.Proof.leaf ⟨0, 5, 0⟩ q142
                                      let q278 := RankCircuits.Cash.Proof.leaf ⟨0, 5, 0⟩ q162
                                      have q279 := @RankCircuits.Cash.Proof.aj ℝ q3 q277 (RankCircuits.Cash.Proof.node q278 (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ q241))
                                      have q280 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q273 q276 q279
                                      have q281 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                                      have q282 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                      have q283 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q284 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q282 q283
                                      have q285 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q35 q284)
                                      have q286 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q287 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q282 q286 q14
                                      have q288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q19 rfl
                                      have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q40 rfl
                                      have q290 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q288 q289 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q291 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q281 q290 (RankCircuits.Cash.L.negD _ _ 1 q287 q285)
                                      have q292 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                      have q293 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q12 q292 q14
                                      have q294 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                        (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                        (RankCircuits.Cash.L.negD _ _ _ q293 q291)
                                      have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨427504694996232486039, 0, 89284999999⟩) (⟨0, 427504694996232486039, 89284999999⟩) q19 rfl
                                      have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨427504694996232486039, 0, 89284999999⟩) (⟨123351780785210, 0, 17856⟩) q40 rfl
                                      have q297 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q295 q296 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q298 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q294 q45 q297
                                      have q299 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q272 q280) q298 (@RankCircuits.Cash.Proof.both ℝ _ q277 _ _ _ _ _ _
                                        (@RankCircuits.Cash.Proof.ajs ℝ _ q277 _) (@RankCircuits.Cash.Proof.left0 ℝ _ q278 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q278 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                        (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                      have q300 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q203 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q301 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q203 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q302 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q203
                                      have q303 := @RankCircuits.Cash.Proof.left0 ℝ _ q210 q169 q302 RankCircuits.Cash.Proof.z q169 q301 (@RankCircuits.Cash.Proof.azl ℝ q3 q169)
                                      have q304 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q200 q167 q22 q300 q303
                                      have q305 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q306 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q301 q305 q14
                                      have q307 := RankCircuits.Cash.L.negD _ _ 4 q306 (RankCircuits.Cash.L.packD _ _ q304)
                                      have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q203) rfl
                                      have q309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q164) rfl
                                      let q310 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q164
                                      have q311 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q308 q309 (@RankCircuits.Cash.Proof.aj ℝ q3 q204 q310)
                                      have q312 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q134 q311 q307
                                      have q313 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q204 q310) RankCircuits.Cash.Proof.Kind.eq q312
                                      have q314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q203) rfl
                                      have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q164) rfl
                                      have q316 := @RankCircuits.Cash.Proof.mulL ℝ _ q204 q310 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q302 q165 (RankCircuits.Cash.Proof.node q302 q165) q314 q315
                                        (@RankCircuits.Cash.Proof.aj ℝ q3 q302 q165)
                                      have q317 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q241 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q319 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.azl ℝ q3 q240)
                                      have q320 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                      have q321 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q74) q136
                                      have q322 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q321 (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q246
                                      have q323 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q239 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q324 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast e.d ^ 2 * e.s :) q240 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q239) q322 q323
                                      have q325 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q324 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q326 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q325 (And.left (And.right (And.right (scales v))))
                                      have q327 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q239 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q328 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q239) (RankCircuits.Cash.Proof.leaf
                                        ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q240 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q12 q327 q14
                                      have q329 := RankCircuits.Cash.L.negD _ _ 5 q328 (RankCircuits.Cash.L.packD _ _ q326)
                                      have q331 := fun (q318 : RankCircuits.Cash.L.D q248 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q244 q8 q319 (@RankCircuits.Cash.Proof.azr ℝ q3 q248) _ _ 6 _
                                        (RankCircuits.Cash.L.refute _ _ q264) q320 q329 q318 rfl
                                      have q332 := RankCircuits.Cash.L.negD _ _ _ q317 (RankCircuits.Cash.L.refute _ _ q331)
                                      have q333 := @RankCircuits.Cash.L.unpackD ℝ q3 q242 RankCircuits.Cash.Proof.Kind.ge q332
                                      have q334 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨5, 0, 0⟩) rfl
                                      have q335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q241) rfl
                                      have q336 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q333 q334 q335
                                      have q337 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q313 q316) q336 (@RankCircuits.Cash.Proof.left1 ℝ _ q302 q165 _ _ _
                                        (@RankCircuits.Cash.Proof.ajs ℝ _ q165 _) (@RankCircuits.Cash.Proof.aj ℝ _ q302 _))
                                      let q338 := RankCircuits.Cash.Proof.node q277 q302
                                      have q339 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 89284999999⟩ RankCircuits.Cash.Proof.eps) q338
                                      have q340 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q277 q302) q339
                                      have q341 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q241 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
                                      have q342 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 5, 0⟩ q241) q165 (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ q241) RankCircuits.Cash.Proof.z q165 q341
                                        (@RankCircuits.Cash.Proof.azl ℝ q3 q165)
                                      let q343 := RankCircuits.Cash.Proof.node q278 (RankCircuits.Cash.Proof.leaf ⟨123351780785210, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q344 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q342 (@RankCircuits.Cash.Proof.aj ℝ q3 q343 q165)
                                      have q345 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 89284999999⟩ RankCircuits.Cash.Proof.eps) q338)
                                        (RankCircuits.Cash.Proof.node q343 q165)
                                      have q346 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q340 q344 q345
                                      have q347 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q299 q337 q346
                                      have q348 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨427504694996232486039, 0, 89284999999⟩) (⟨0, 427504694996232486039, 89284999999⟩) rfl
                                      have q349 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q142 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
                                      have q350 := @RankCircuits.Cash.Proof.left1 ℝ _ q197 q210 q302 RankCircuits.Cash.Proof.z q197 q301 (@RankCircuits.Cash.Proof.azr ℝ q3 q197)
                                      have q351 := @RankCircuits.Cash.Proof.both ℝ _ q157 q216 q277 q302 RankCircuits.Cash.Proof.z q197 q197 q349 q350 (@RankCircuits.Cash.Proof.azl ℝ q3 q197)
                                      have q352 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 89284999999⟩ RankCircuits.Cash.Proof.eps) q226 (RankCircuits.Cash.Proof.leaf
                                        ⟨0, 427504694996232486039, 89284999999⟩ RankCircuits.Cash.Proof.eps) q338 RankCircuits.Cash.Proof.z q197 q197 q348 q351 (@RankCircuits.Cash.Proof.azl ℝ q3 q197)
                                      have q353 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q162 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
                                      have q354 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 123351780785210, 17856⟩) (⟨123351780785210, 0, 17856⟩) rfl
                                      have q355 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q353 q354 q14
                                      have q356 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q355 q305 q14
                                      have q357 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 89284999999⟩ RankCircuits.Cash.Proof.eps) q226)
                                        (RankCircuits.Cash.Proof.node q233 q169) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 89284999999⟩ RankCircuits.Cash.Proof.eps) q338)
                                        (RankCircuits.Cash.Proof.node q343 q165) q197 RankCircuits.Cash.Proof.z q197 q352 q356 (@RankCircuits.Cash.Proof.azr ℝ q3 q197)
                                      have q358 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q237 q347 q357
                                      have q359 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q361 := fun (q1 : ¬guard e < 1) => have q29 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q28 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                        have q30 := (RankCircuits.Cash.L.negD _ _ 5 q17 (RankCircuits.Cash.L.packD _ _ q29) :); have q32 := (fun (q2 : RankCircuits.Cash.L.D q6 2) =>
                                        RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q7 q8 q10 (@RankCircuits.Cash.Proof.azr ℝ q3 q6) _ 1 5 _ (@RankCircuits.Cash.L.topD ℝ q3 q4) (RankCircuits.Cash.L.packD _ _ q11)
                                        (RankCircuits.Cash.L.negD _ _ 6 q15 q30) q2 rfl :); have q33 := (@RankCircuits.Cash.L.unpackD ℝ q3 q6 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q32) :);
                                        have q360 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q33 q358 q359 :); (RankCircuits.Cash.Proof.hfalse q360 :)
                                      exact Classical.byContradiction q361)

end Env.Valid

variable {d : ℕ}

def Rect.Solid (R : Rect d) : Prop := ∀ i, 0 < R.w i
def Cell.Solid (x : Cell d) : Prop := x.box.Solid

def Cell.core (x : Cell d) (s : ℝ) : Cell d :=
  {x with box := x.box.core s}

@[simp] theorem Rect.core_zero (R : Rect d) : R.core 0 = R := by
  ext <;> simp [core]

@[simp] theorem Cell.core_zero (x : Cell d) : x.core 0 = x := by simp [core]

@[simp] theorem Cell.withH_tag (x : Cell d) (h : ℝ) (i : Tag) :
    (x.withH h).tag i = if i = 0 then h else x.tag i := rfl
@[simp] theorem Cell.withH_box (x : Cell d) (h : ℝ) : (x.withH h).box = x.box := rfl
@[simp] theorem Cell.withH_z (x : Cell d) (h : ℝ) : (x.withH h).z = x.z := rfl
@[simp] theorem Cell.withH_payload (x : Cell d) (h : ℝ) : (x.withH h).payload = x.payload := rfl

variable {s : ℝ}

theorem Rect.Solid.core {R : Rect d} (h : R.Solid) (hs : s < 1) :
    (R.core s).Solid :=
  fun i => mul_pos (sub_pos.mpr hs) (h i)

theorem Cell.Solid.core {x : Cell d} (h : x.Solid) (hs : s < 1) :
    (x.core s).Solid := Rect.Solid.core h hs

theorem Rect.Solid.vol_pos {R : Rect d} (h : R.Solid) : 0 < R.vol :=
  Finset.prod_pos fun i _ => h i

theorem Rect.core_vol (R : Rect d) (s : ℝ) :
    (R.core s).vol = (1-s)^d * R.vol := by
  simp [vol, core, Finset.prod_mul_distrib]

variable {e : Env} {x : Cell e.d} {b : Brick e.d}

theorem GoodCell.z_pos (hx : GoodCell e x) (v : e.Valid) : 0 < x.z :=
  v.z_pos.trans_le hx.z_lo

theorem GoodCell.solid (hx : GoodCell e x) (v : e.Valid) : x.Solid :=
  fun i => (one_div_pos.mpr v.M_pos).trans_le (hx.lo i)

theorem GoodCell.vol_pos (hx : GoodCell e x) (v : e.Valid) : 0 < x.box.vol :=
  Rect.Solid.vol_pos (hx.solid v)

theorem GoodCell.payload_pos (hx : GoodCell e x) (v : e.Valid) : 0 < x.payload :=
  div_pos (hx.vol_pos v) (pow_pos (hx.z_pos v) _)

theorem GoodBrick.solid (hb : GoodBrick e b) (v : e.Valid) : b.box.Solid :=
  fun i => (one_div_pos.mpr v.M_pos).trans_le (hb.lo i)

theorem GoodCell.withH (hx : GoodCell e x) (v : e.Valid) {h : ℝ} (hh : |h| ≤ 1) :
    GoodCell e (x.withH h) :=
  { hx with
    tag_bdd := fun i => by
      rw [Cell.withH_tag]
      split
      · (set_option backward.isDefEq.respectTransparency false in
         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
         have q6 := fun (q1 : ¬|h| ≤ Nat.cast e.d) => have q2 : ((Nat.cast e.d) : ℝ) < (|h|) := ((not_le.mp q1) :); have q4 : (1000 : ℝ) ≤ (Nat.cast e.d) := ((Env.Valid.d_lo v) :);
           (lt_irrefl _ (by linear_combination hh + q2 + q4 : (0 : ℝ) < 0) :)
         exact Classical.byContradiction q6)
      · exact hx.tag_bdd i }

end OAI.NumberTheory.EllipticRank.Housing
