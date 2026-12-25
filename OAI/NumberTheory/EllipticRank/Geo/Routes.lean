-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Geo.Yards

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

namespace Layer

variable (j : Layer p)

set_option maxHeartbeats 4000000 in
/-- Can cable hub to stage at one node. -/
theorem descend (x : Node p) : (j.attic (· = x)).Sends (j.hall x) 1 := by
  have eq : 1 + (j.attic (· = x)).jump (j.hall x) = x.s.P := by
    rw [Bobbin.ratio]
    exact mul_div_cancel_left₀ _ (by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                      let q3 := RankCircuits.Cash.Proof.pre (Q j) 1 RankCircuits.Cash.Proof.eps
                                      have q4 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                      let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (lift j) 1 RankCircuits.Cash.Proof.eps)
                                      have q8 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q7
                                      have q9 := @RankCircuits.Cash.L.linkOne ℝ q2 RankCircuits.Cash.L.Rules.realLaw
                                      have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q11 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.azl ℝ q2 q7)
                                      have q12 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                      have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (lift j) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q15 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                      have q16 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q13 q14 q15
                                      have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (lift j) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q18 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q10 q17 q15
                                      have q19 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q7 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                        (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) q13) (@RankCircuits.Cash.Proof.ajs ℝ _ q7 _)) (And.left (@lift_rule p j))
                                      have q20 := RankCircuits.Cash.L.negD _ _ 5 q18 (RankCircuits.Cash.L.packD _ _ q19)
                                      have q22 := fun (q6 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q8 q9 q11 (@RankCircuits.Cash.Proof.azr ℝ _ _) _ 1 5 _ q6 (RankCircuits.Cash.L.packD _ _ q12)
                                        (RankCircuits.Cash.L.negD _ _ 6 q16 q20) (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                                      have q24 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                      let q25 := (Stage.e p).s
                                      have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 1 1 q24) rfl
                                      have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q26
                                      have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 2 1 q24) rfl
                                      have q29 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q27 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q25) q28
                                      have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 3 3 q24) rfl
                                      have q31 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q29 q30
                                      have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 6 6 q24) rfl
                                      have q33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q31 q32
                                      have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 12 12 q24) rfl
                                      have q35 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q33 q34
                                      have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 24 24 q24) rfl
                                      have q37 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q35 q36
                                      have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 48 48 q24) rfl
                                      have q39 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q37 q38
                                      have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 96 1 q24) rfl
                                      have q41 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q39 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q25) q40
                                      have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 97 97 q24) rfl
                                      have q43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q41 q42
                                      have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 194 1 q24) rfl
                                      have q45 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q43 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q25) q44
                                      have q46 := RankCircuits.Cash.Proof.preB q25 _ _ _ 195 195 q24
                                      have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
                                      have q48 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q45 q47
                                      have q49 := RankCircuits.Cash.Proof.preB q25 _ _ _ 390 390 q24
                                      have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                                      have q51 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q48 q50
                                      have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 780 1 q24) rfl
                                      have q53 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q51 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q25) q52
                                      have q54 := RankCircuits.Cash.Proof.preB q25 _ _ _ 781 781 q24
                                      have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                                      have q56 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q53 q55
                                      have q57 := RankCircuits.Cash.Proof.preB q25 _ _ _ 1562 1562 q24
                                      have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
                                      have q59 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q56 q58
                                      have q60 := RankCircuits.Cash.Proof.preB q25 _ _ _ 3124 1 q24
                                      have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                                      have q62 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q59 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q25) q61
                                      have q63 := RankCircuits.Cash.Proof.preB q25 _ _ _ 3125 3125 q24
                                      have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
                                      have q65 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q62 q64
                                      have q66 := RankCircuits.Cash.Proof.preB q25 _ _ _ 6250 6250 q24
                                      have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
                                      have q68 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q65 q67
                                      have q69 := RankCircuits.Cash.Proof.preB q25 _ _ _ 12500 12500 q24
                                      have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
                                      have q71 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q68 q70
                                      have q72 := RankCircuits.Cash.Proof.preB q25 _ _ _ 25000 25000 q24
                                      have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
                                      have q74 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q71 q73
                                      have q75 := RankCircuits.Cash.Proof.preB q25 _ _ _ 50000 50000 q24
                                      have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
                                      have q77 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q74 q76
                                      let q78 := q25 ^ 100000
                                      let q79 := q78⁻¹
                                      have q80 := RankCircuits.Cash.Proof.invOther _ _ _ _ q77 q77 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q79)
                                      have q81 := RankCircuits.Cash.L.linkGiven _ _ _ q80 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                      have q83 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q78)
                                      have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre q25 100000 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q90 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q25 100000 RankCircuits.Cash.Proof.eps))
                                      have q91 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q77 q89) q90
                                      have q114 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q25 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q25)
                                        (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q15) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (Stage.s_rule p))
                                      have q116 := fun (q113 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q26 1 1 _ (RankCircuits.Cash.L.packD _ _ q114) (RankCircuits.Cash.L.packD _ _ q114) q113 rfl
                                      have q118 := fun (q112 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ 1 _ (RankCircuits.Cash.L.refute _ _ q116) (RankCircuits.Cash.L.packD _ _ q114) q112 rfl
                                      have q120 := fun (q111 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ _ _ (RankCircuits.Cash.L.refute _ _ q118) (RankCircuits.Cash.L.refute _ _ q118) q111 rfl
                                      have q122 := fun (q110 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 12 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _ (RankCircuits.Cash.L.refute _ _ q120) (RankCircuits.Cash.L.refute _ _ q120) q110 rfl
                                      have q124 := fun (q109 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 24 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ _ _ (RankCircuits.Cash.L.refute _ _ q122) (RankCircuits.Cash.L.refute _ _ q122) q109 rfl
                                      have q126 := fun (q108 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 48 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q36 _ _ _ (RankCircuits.Cash.L.refute _ _ q124) (RankCircuits.Cash.L.refute _ _ q124) q108 rfl
                                      have q128 := fun (q107 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 96 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q38 _ _ _ (RankCircuits.Cash.L.refute _ _ q126) (RankCircuits.Cash.L.refute _ _ q126) q107 rfl
                                      have q130 := fun (q106 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 97 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q40 _ 1 _ (RankCircuits.Cash.L.refute _ _ q128) (RankCircuits.Cash.L.packD _ _ q114) q106 rfl
                                      have q132 := fun (q105 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 194 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q42 _ _ _ (RankCircuits.Cash.L.refute _ _ q130) (RankCircuits.Cash.L.refute _ _ q130) q105 rfl
                                      have q134 := fun (q104 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 195 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q44 _ 1 _ (RankCircuits.Cash.L.refute _ _ q132) (RankCircuits.Cash.L.packD _ _ q114) q104 rfl
                                      have q136 := fun (q103 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 390 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q47 _ _ _ (RankCircuits.Cash.L.refute _ _ q134) (RankCircuits.Cash.L.refute _ _ q134) q103 rfl
                                      have q138 := fun (q102 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 780 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q50 _ _ _ (RankCircuits.Cash.L.refute _ _ q136) (RankCircuits.Cash.L.refute _ _ q136) q102 rfl
                                      have q140 := fun (q101 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 781 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q52 _ 1 _ (RankCircuits.Cash.L.refute _ _ q138) (RankCircuits.Cash.L.packD _ _ q114) q101 rfl
                                      have q142 := fun (q100 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 1562 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q55 _ _ _ (RankCircuits.Cash.L.refute _ _ q140) (RankCircuits.Cash.L.refute _ _ q140) q100 rfl
                                      have q144 := fun (q99 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 3124 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q58 _ _ _ (RankCircuits.Cash.L.refute _ _ q142) (RankCircuits.Cash.L.refute _ _ q142) q99 rfl
                                      have q146 := fun (q98 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 3125 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q61 _ 1 _ (RankCircuits.Cash.L.refute _ _ q144) (RankCircuits.Cash.L.packD _ _ q114) q98 rfl
                                      have q148 := fun (q97 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 6250 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q64 _ _ _ (RankCircuits.Cash.L.refute _ _ q146) (RankCircuits.Cash.L.refute _ _ q146) q97 rfl
                                      have q150 := fun (q96 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 12500 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q67 _ _ _ (RankCircuits.Cash.L.refute _ _ q148) (RankCircuits.Cash.L.refute _ _ q148) q96 rfl
                                      have q152 := fun (q95 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 25000 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q70 _ _ _ (RankCircuits.Cash.L.refute _ _ q150) (RankCircuits.Cash.L.refute _ _ q150) q95 rfl
                                      have q154 := fun (q94 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 50000 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q73 _ _ _ (RankCircuits.Cash.L.refute _ _ q152) (RankCircuits.Cash.L.refute _ _ q152) q94 rfl
                                      have q156 := fun (q93 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 100000 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q76 _ _ _ (RankCircuits.Cash.L.refute _ _ q154) (RankCircuits.Cash.L.refute _ _ q154) q93 rfl
                                      have q157 := RankCircuits.Cash.L.negD _ _ _ q89 (RankCircuits.Cash.L.refute _ _ q156)
                                      have q159 := fun (q88 : q78 ≤ 0) => have q92 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q91 q88 :); have q158 := (RankCircuits.Cash.L.intersect _ 5 2
                                        (RankCircuits.Cash.L.packD _ _ q92) q157 :); (RankCircuits.Cash.L.botD _ q158 :)
                                      have q160 := fun (q82 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q79 1 RankCircuits.Cash.Proof.eps)) 6) => have q87 := (fun (q84 : 0 < q79) =>
                                        have q85 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q79 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q79)
                                        (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q15) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q84 :); have q86 := (RankCircuits.Cash.L.intersect _ 1 _
                                        (RankCircuits.Cash.L.packD _ _ q85) q82 :); (RankCircuits.Cash.L.botD _ q86 :) :); (Or.elim (And.left (And.right q83)) q87 q159 :)
                                      have q161 := @RankCircuits.Cash.Proof.normAtom ℝ q2 ((Stage.e p).zmin)
                                      have q162 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre q79 1 RankCircuits.Cash.Proof.eps)
                                      have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q162 (@Eq.refl Bool true)
                                      have q164 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.normAtom ℝ q2 q79) q163
                                      have q165 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 1 q78) q164
                                      have q166 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre q79 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q167 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q161 (RankCircuits.Cash.Proof.normNeg _ _ _ q165 q166) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q168 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q167 (Stage.zmin_rule p)
                                      have q169 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps))
                                      have q170 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre q79 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q171 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps))
                                      have q172 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q170 q171
                                      have q173 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log q78⁻¹) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q174 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                        (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps))
                                      have q175 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q173 q174
                                      have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log q78⁻¹) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                        (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q178 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q176 q177 q15
                                      have q179 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log q78⁻¹) 1 RankCircuits.Cash.Proof.eps))
                                        (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                        (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps)))
                                      have q181 := fun (q23 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q169 q81 q172 q175 _ _ 5 7 q23 (RankCircuits.Cash.L.refute _ _ q160) (RankCircuits.Cash.L.packD _ _ q168) (RankCircuits.Cash.L.negD _ _ _ q178 q179)
                                        (@Eq.refl Bool true)
                                      have q183 := fun (q5 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (lift j) 1 (RankCircuits.Cash.Proof.pre
                                        (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps))) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preL ℝ _ _ _ _ _ 1
                                        (@RankCircuits.Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (RankCircuits.Cash.L.refute _ _ q22) (RankCircuits.Cash.L.refute _ _ q181) q5 rfl
                                      have q184 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q185 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q186 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (Q j)) q185
                                      have q187 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                      have q188 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q186 q187
                                      have q191 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps)
                                      have q192 := RankCircuits.Cash.Proof.preL (lift j) _ _ _ 1 q191
                                      have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q192 rfl
                                      have q194 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (lift j)) q161 q193
                                      have q195 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q194 q186 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q196 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q195 (@Q_eq p j)
                                      have q197 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (lift j) 1 (RankCircuits.Cash.Proof.pre
                                        (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps)))
                                      have q198 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (lift j) 1 (RankCircuits.Cash.Proof.pre
                                        (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps)))
                                      have q199 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q184 q198
                                      have q200 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                                        (⟨1, 0, 0⟩) rfl
                                      have q201 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                        (RankCircuits.Cash.Proof.pre (lift j) 1 (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps)))) 1 RankCircuits.Cash.Proof.eps))
                                      have q202 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q200 q201
                                      have q203 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                                        (⟨0, 1, 0⟩) rfl
                                      have q204 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (lift j) 1
                                        (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps)))) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q205 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q203 q204 q15
                                      have q206 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨1, 0, 0⟩ q3)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                        (RankCircuits.Cash.Proof.pre (lift j) 1 (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps)))) 1 RankCircuits.Cash.Proof.eps)))
                                      have q208 := fun (q1 : ¬Q j ≠ 0) => have q189 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q188 (Classical.byContradiction q1) :);
                                        have q190 := (RankCircuits.Cash.L.negD _ _ 4 q184 (RankCircuits.Cash.L.packD _ _ q189) :);
                                        (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q197 q4 q199 q202 _ 4 4 7 (RankCircuits.Cash.L.refute _ _ q183) q190 (RankCircuits.Cash.L.packD _ _ q196) (RankCircuits.Cash.L.negD _ _ _ q205 q206)
                                           (@Eq.refl Bool true) :)
                                      exact Classical.byContradiction q208) : j.Q ≠ 0)
  refine ⟨by (set_option backward.isDefEq.respectTransparency false in
              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
              have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
              have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
              have q8 := fun (q1 : ¬1 / 4 ≤ Bobbin.jump (attic j fun x_1 => x_1 = x) (hall j x)) => have q5 : ((3 / 2) : ℝ) ≤ (Shape.P (Node.s x).toShape) := ((And.left (@Shape.P_rule p ((Node.s x).toShape))) :);
                have q6 : ((Bobbin.jump (attic j fun x_1 => x_1 = x) (hall j x)) : ℝ) < (1 / 4) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q5 + (-(1)) * eq + q6 : (0 : ℝ) < 0) :)
              exact Classical.byContradiction q8), by (set_option backward.isDefEq.respectTransparency false in
                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                                                       have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                       have q8 := fun (q1 : ¬Bobbin.jump (attic j fun x_1 => x_1 = x) (hall j x) ≤ 10) => have q5 : ((Shape.P (Node.s x).toShape) : ℝ) ≤ (5 / 2) := ((And.right (@Shape.P_rule p
                                                         ((Node.s x).toShape))) :); have q6 : (10 : ℝ) < (Bobbin.jump (attic j fun x_1 => x_1 = x) (hall j x)) := ((not_le.mp q1) :);
                                                         (lt_irrefl _ (by linear_combination q5 + eq + q6 : (0 : ℝ) < 0) :)
                                                       exact Classical.byContradiction q8),?_,?_⟩
  · change |x.s.paint 1 - j.paint 1| = 1; simp
  rw [eq]
  change Close _ ((Nat.card (j.roof (· = x)) : ℝ) * _) (Nat.card (j.ground x))
  rw [roof_card,shareCount_eq,ground_card,mul_assoc]
  have c := (x.s.shares_close.mul_right (by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := Shape.P (Node.s x).toShape
                                             let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                             have q4 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                             have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 4 q4) rfl
                                             have q6 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q5)
                                             have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 8 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q4) rfl
                                             have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2))
                                               (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 1 1 q4) rfl)) q8
                                             have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 8 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q11 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q5) q10
                                             have q12 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q11 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                             have q16 := fun (q1 : (¬0 ≤ q2 ^ 8 :)) => have q13 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q12 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                               have q14 := (RankCircuits.Cash.L.negD _ _ 1 q7 (RankCircuits.Cash.L.packD _ _ q13) :); (RankCircuits.Cash.L.botD _ (RankCircuits.Cash.L.intersect _ 5 2 q6 q14) :)
                                             exact Classical.byContradiction q16) : 0 ≤ x.s.P^8))
  rw [div_mul_cancel₀ _ (by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := Shape.P (Node.s x).toShape
                             let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                             have q4 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                             have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 4 q4) rfl
                             have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q4) rfl
                             have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q4) rfl
                             have q11 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨3, 0, 1⟩) rfl
                             have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨3, 0, 1⟩) q4 rfl
                             have q13 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
                             have q14 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q11 q12 (RankCircuits.Cash.L.packD _ _ q13)
                             have q15 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 2⟩) rfl
                             have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                             have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q4 rfl
                             have q19 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 2) q18
                             have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 1⟩) (⟨3, 0, 1⟩) q4 rfl
                             have q21 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 3) q19 q20
                             have q22 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 3 2) q21
                             have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                             have q24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q22 q23) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                             have q25 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q24 (And.left (@Shape.P_rule p ((Node.s x).toShape)))
                             have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 3, 1⟩) (⟨3, 0, 1⟩) rfl
                             have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q28 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                             have q29 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q26 q27 q28
                             have q30 := RankCircuits.Cash.L.negD _ _ 5 q29 (RankCircuits.Cash.L.packD _ _ q25)
                             have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 1⟩) (⟨2, 0, 2⟩) (⟨1, 0, 0⟩) q4 rfl
                             have q32 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
                             have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) q32 rfl
                             have q34 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q31 q33 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q35 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q15 q34 q30
                             have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps) (⟨0, 2, 2⟩) (⟨2, 0, 2⟩) rfl
                             have q38 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q36 q37 q28
                             have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) q4 rfl
                             have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 2⟩) (⟨3, 0, 1⟩) (⟨1, 0, 0⟩) q32 rfl
                             have q41 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q39 q40 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q42 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q11 q41 (RankCircuits.Cash.L.negD _ _ _ q38 q35)
                             have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q45 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                               (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q46 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q44 q45 q28
                             have q47 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q43 q46 q28
                             have q48 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                               (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                               (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps))))
                             have q49 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps))
                             have q50 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                             have q51 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                             have q52 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                             have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 1⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) q4 rfl
                             have q54 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q50 q51 q11 q52 q53 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q44 (@RankCircuits.Cash.Proof.azr ℝ _ _))
                             have q55 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps))
                             have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q57 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q58 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                               (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps))
                             have q59 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q56 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q57 q58) q58
                             have q61 := fun (q10 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)) 6) =>
                               RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q49 q54 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q26 q55) q59 _ _ _ 7 q10 q14 q42 (RankCircuits.Cash.L.negD _ _ _ q47 q48) (@Eq.refl Bool true)
                             have q63 := fun (q8 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q9 _ _ _
                               (RankCircuits.Cash.L.refute _ _ q61) (RankCircuits.Cash.L.refute _ _ q61) q8 rfl
                             have q65 := fun (q6 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 4 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q7 _ _ _
                               (RankCircuits.Cash.L.refute _ _ q63) (RankCircuits.Cash.L.refute _ _ q63) q6 rfl
                             have q66 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 8 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q67 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 2 _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _
                               (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2)) q9) q7) q5
                             have q68 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 8 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q69 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q67 q68) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                             have q73 := fun (q1 : (¬q2 ^ 8 ≠ 0 :)) => have q70 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q69 (@Classical.byContradiction _ q1) :);
                               have q71 := (RankCircuits.Cash.L.negD _ _ 4 q66 (RankCircuits.Cash.L.packD _ _ q70) :);
                               (RankCircuits.Cash.L.Product.conflict _ _ _ q5 _ _ 4 (RankCircuits.Cash.L.refute _ _ q65) (RankCircuits.Cash.L.refute _ _ q65) q71 rfl :)
                             exact Classical.byContradiction q73))] at c
  exact (c.widen (by (set_option backward.isDefEq.respectTransparency false in
                      let q2 := (Stage.e p).s
                      let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                      let q5 : ℝ := Nat.cast (Stage.A p)
                      let q6 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
                      let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                      let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
                      let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                      have q10 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q7
                      have q11 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
                      have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q13 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.azl ℝ q4 q7)
                      have q14 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
                      have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q18 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q17
                      have q19 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                      have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q18 q19
                      let q23 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 500 RankCircuits.Cash.Proof.eps)
                      have q24 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q23
                      have q26 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                      have q27 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 250 250 q26
                      have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                      have q30 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 125 125 q26
                      have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                      have q33 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 124 1 q26
                      have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                      have q36 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 62 62 q26
                      have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                      have q39 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 31 31 q26
                      have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
                      have q42 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 30 1 q26
                      have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                      have q45 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 15 15 q26
                      have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                      have q48 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 14 1 q26
                      have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                      have q51 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 7 7 q26
                      have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
                      have q54 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 1 q26
                      have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                      have q57 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q26
                      have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
                      have q60 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q26
                      have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                      have q63 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q26
                      have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
                      let q66 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps)
                      have q67 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q66
                      let q69 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                      let q70 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q69
                      have q71 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q70
                      have q72 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                      have q73 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨16, 0, 0⟩) rfl
                      have q74 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                      have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q26 rfl
                      have q76 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩)
                        (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                      have q77 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
                      have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q26 rfl
                      have q79 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩)
                        (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                      have q80 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q72 q72 q74 q74 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q26 rfl)
                        (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q72 q72 q74 q74 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q26 rfl)
                        (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q77 q77 q78 q79
                      have q81 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q80 q72 q73 q74 q75 q76
                      have q82 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨32, 0, 0⟩) rfl
                      have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q26 rfl
                      have q84 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩)
                        (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                      have q85 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q81 q81 q82 q82 q83 q84
                      have q86 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1024, 0, 0⟩) rfl
                      have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q26 rfl
                      have q88 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩)
                        (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                      have q89 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q85 q85 q86 q86 q87 q88
                      have q90 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1048576, 0, 0⟩) rfl
                      have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q26 rfl
                      have q92 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩)
                        (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                      have q93 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q89 q89 q90 q90 q91 q92
                      have q94 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                      have q95 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q94 (@RankCircuits.Cash.Proof.azl ℝ q4 q70)
                      have q96 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1099511627776, 0, 0⟩) rfl
                      have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q26 rfl
                      have q98 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q96 q97 (RankCircuits.Cash.L.packD _ _ q14)
                      have q99 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1099511627775⟩) rfl
                      have q100 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast p.n)
                      have q101 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2)
                      have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q26 rfl
                      have q103 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q101 q102
                      have q104 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q103 q78
                      have q105 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q104 (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q75
                      have q106 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q105 q83
                      have q107 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q106 q87
                      have q108 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q107 q91
                      have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                      have q110 := @RankCircuits.Cash.Proof.ajs ℝ q4 q70 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                      have q111 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q100 (RankCircuits.Cash.Proof.normNeg _ _ _ q108 q109) q110
                      have q112 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q111 (Stage.lower p)
                      have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q114 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                      have q115 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q94 q113 q114
                      have q116 := RankCircuits.Cash.L.negD _ _ 5 q115 (RankCircuits.Cash.L.packD _ _ q112)
                      have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q26 rfl
                      have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q69) rfl
                      have q119 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q117 q118 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q120 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q99 q119 q116
                      have q121 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q69 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                      have q123 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q121 q122 q114
                      have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q26 rfl
                      have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q69) rfl
                      have q126 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q70
                      have q127 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q124 q125 q126
                      have q128 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q96 q127 (RankCircuits.Cash.L.negD _ _ _ q123 q120)
                      have q129 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨40, 0, 0⟩) rfl
                      have q130 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                      have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) q130 rfl
                      let q132 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q70) 1 RankCircuits.Cash.Proof.eps
                      have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 39⟩) (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q132) (@Eq.refl Bool true)
                      let q134 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q132
                      have q135 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q134
                      have q136 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q131 q133 q135
                      have q137 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                        (⟨0, 1, 0⟩) rfl
                      have q138 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q132 (⟨0, 1, 39⟩) (⟨1, 0, 39⟩) rfl
                      have q139 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 39⟩ q132) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                        (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                        ⟨1, 0, 39⟩ q132) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q137 q138 q114
                      have q140 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 39⟩ q132))
                      have q141 := RankCircuits.Cash.L.posScaleD _ _ _ 7 q129 q136 (RankCircuits.Cash.L.negD _ _ _ q139 q140)
                      have q143 := fun (q68 : RankCircuits.Cash.L.D q70 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q71 q93 q95 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                        (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) _ _ _ _ q68 q98 q128 q141 rfl
                      have q144 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Stage.N p)
                      have q145 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q146 := @RankCircuits.Cash.Proof.aj ℝ q4 q70 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps))
                      have q147 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q100 (RankCircuits.Cash.Proof.normNeg _ _ _ q144 q145) q146
                      have q148 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q147 (Stage.cast_N p)
                      have q149 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q150 := @RankCircuits.Cash.Proof.left1 ℝ _ q70 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps)) q66 RankCircuits.Cash.Proof.z q70 q149
                        (@RankCircuits.Cash.Proof.azr ℝ q4 q70)
                      let q151 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q66) 1 RankCircuits.Cash.Proof.eps
                      have q152 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q151 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q153 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q152 (@RankCircuits.Cash.Proof.azr ℝ q4 q134)
                      have q154 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node q134 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q151))
                      have q156 := fun (q65 : RankCircuits.Cash.L.D q66 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q71 q67 q150 q153 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q143) q65 (RankCircuits.Cash.L.packD _ _ q148) q154
                        (@Eq.refl Bool true)
                      have q158 := fun (q62 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q64 _ _ _
                        (RankCircuits.Cash.L.refute _ _ q156) (RankCircuits.Cash.L.refute _ _ q156) q62 rfl
                      have q160 := fun (q59 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 3 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q61 _ _ _
                        (RankCircuits.Cash.L.refute _ _ q158) (RankCircuits.Cash.L.refute _ _ q156) q59 rfl
                      have q162 := fun (q56 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 6 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q58 _ _ _
                        (RankCircuits.Cash.L.refute _ _ q160) (RankCircuits.Cash.L.refute _ _ q160) q56 rfl
                      have q164 := fun (q53 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 7 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q55 _ _ _
                        (RankCircuits.Cash.L.refute _ _ q162) (RankCircuits.Cash.L.refute _ _ q156) q53 rfl
                      have q166 := fun (q50 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 14 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q52 _ _ _
                        (RankCircuits.Cash.L.refute _ _ q164) (RankCircuits.Cash.L.refute _ _ q164) q50 rfl
                      have q168 := fun (q47 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 15 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q49 _ _ _
                        (RankCircuits.Cash.L.refute _ _ q166) (RankCircuits.Cash.L.refute _ _ q156) q47 rfl
                      have q170 := fun (q44 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 30 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q46 _ _ _
                        (RankCircuits.Cash.L.refute _ _ q168) (RankCircuits.Cash.L.refute _ _ q168) q44 rfl
                      have q172 := fun (q41 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 31 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q43 _ _ _
                        (RankCircuits.Cash.L.refute _ _ q170) (RankCircuits.Cash.L.refute _ _ q156) q41 rfl
                      have q174 := fun (q38 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 62 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q40 _ _ _
                        (RankCircuits.Cash.L.refute _ _ q172) (RankCircuits.Cash.L.refute _ _ q172) q38 rfl
                      have q176 := fun (q35 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 124 RankCircuits.Cash.Proof.eps)) 6) =>
                        RankCircuits.Cash.L.Product.conflict _ _ _ q37 _ _ _ (RankCircuits.Cash.L.refute _ _ q174) (RankCircuits.Cash.L.refute _ _ q174) q35 rfl
                      have q178 := fun (q32 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 125 RankCircuits.Cash.Proof.eps)) 6) =>
                        RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ _ _ (RankCircuits.Cash.L.refute _ _ q176) (RankCircuits.Cash.L.refute _ _ q156) q32 rfl
                      have q180 := fun (q29 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 250 RankCircuits.Cash.Proof.eps)) 6) =>
                        RankCircuits.Cash.L.Product.conflict _ _ _ q31 _ _ _ (RankCircuits.Cash.L.refute _ _ q178) (RankCircuits.Cash.L.refute _ _ q178) q29 rfl
                      have q182 := fun (q25 : RankCircuits.Cash.L.D q23 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ (RankCircuits.Cash.L.refute _ _ q180) (RankCircuits.Cash.L.refute _ _ q180) q25 rfl
                      have q183 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q144) q64
                      have q184 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q183 q144 q61
                      have q185 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q184 q58
                      have q186 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q185 q144 q55
                      have q187 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q186 q52
                      have q188 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q187 q144 q49
                      have q189 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q188 q46
                      have q190 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q189 q144 q43
                      have q191 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q190 q40
                      have q192 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q191 q37
                      have q193 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q192 q144 q34
                      have q194 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q193 q31
                      have q195 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q194 q28
                      have q196 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q195 q18 (@RankCircuits.Cash.Proof.aj ℝ _ q23 _)
                      have q197 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q196 (Stage.cast_A p)
                      have q198 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q199 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q198 (@RankCircuits.Cash.Proof.azr ℝ q4 q23)
                      have q200 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q201 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q23) 1 RankCircuits.Cash.Proof.eps)
                      have q202 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q200 (@RankCircuits.Cash.Proof.azr ℝ q4 q201)
                      let q203 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                      have q204 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node q201 q203)
                      have q206 := fun (q22 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q24 q10 q199 q202 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q182) q22 (RankCircuits.Cash.L.packD _ _ q197) q204
                        (@Eq.refl Bool true)
                      have q207 := @RankCircuits.Cash.L.weaken ℝ _ q7 1 3 rfl (RankCircuits.Cash.L.refute _ _ q206)
                      have q209 := fun (q16 : q5 = 0) => have q21 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q20 q16 :); have q208 := (RankCircuits.Cash.L.intersect _ 4 3 (RankCircuits.Cash.L.packD _ _ q21)
                        (RankCircuits.Cash.L.negD _ _ _ q17 q207) :); (RankCircuits.Cash.L.botD _ q208 :)
                      have q215 := fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6)) 1) => have q213 := (fun
                        (q210 : 1 ≤ q5) => have q211 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q5 _ q7 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5)
                        (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) q121) (@RankCircuits.Cash.Proof.ajs ℝ _ q7 _)) q210 :); have q212 := (RankCircuits.Cash.L.intersect _ 5 2
                        (RankCircuits.Cash.L.packD _ _ q211) (@RankCircuits.Cash.L.negD ℝ _ _ _ 1 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q7 _ _ _ q121 q198 q114) q15) :); (RankCircuits.Cash.L.botD _ q212 :) :);
                        (Or.elim (RankCircuits.Cash.L.Rules.natGap (Stage.A p)) q209 q213 :)
                      have q216 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q121 q198 q114
                      have q217 := RankCircuits.Cash.L.negD _ _ _ q216 (RankCircuits.Cash.L.refute _ _ q215)
                      have q219 := fun (q3 : RankCircuits.Cash.L.D q9 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q10 q11 q13 (@RankCircuits.Cash.Proof.azr ℝ q4 q9) _ 1 5 _ (@RankCircuits.Cash.L.topD ℝ q4 q7)
                        (RankCircuits.Cash.L.packD _ _ q14) q217 q3 rfl
                      have q220 := @RankCircuits.Cash.L.unpackD ℝ q4 q9 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q219)
                      have q221 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
                      let q222 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 3125 RankCircuits.Cash.Proof.eps)
                      have q223 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q222
                      let q224 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 6250 RankCircuits.Cash.Proof.eps)
                      have q225 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q224
                      have q226 := RankCircuits.Cash.Proof.preB p.L _ _ _ 3125 3125 q26
                      have q227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q226 rfl
                      let q228 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q222) 1 RankCircuits.Cash.Proof.eps
                      have q229 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q228 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q230 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q228 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q231 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q224) 1 RankCircuits.Cash.Proof.eps
                      have q232 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q231)
                      have q233 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q230 q232
                      have q234 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q223 q225 q227 q229 q233
                      have q235 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q231 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q236 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q228) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q231) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q228) (RankCircuits.Cash.Proof.leaf
                        ⟨0, 1, 0⟩ q231) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q230 q235 q114
                      have q237 := RankCircuits.Cash.L.negD _ _ 4 q236 (RankCircuits.Cash.L.packD _ _ q234)
                      have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q228) (@Eq.refl Bool true)
                      have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q231) (@Eq.refl Bool true)
                      let q240 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q228
                      let q241 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q231
                      have q242 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q238 q239 (@RankCircuits.Cash.Proof.aj ℝ q4 q240 q241)
                      have q243 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q242 q237
                      have q244 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q240 q241) RankCircuits.Cash.Proof.Kind.eq q243
                      have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 31249999⟩) (⟨0, 1, 31249999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q228) rfl
                      have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 31249999⟩) (⟨1, 0, 62499999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q231) rfl
                      let q247 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 31249999⟩ q228
                      let q248 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 62499999⟩ q231
                      have q249 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q245 q246 (@RankCircuits.Cash.Proof.aj ℝ q4 q247 q248)
                      let q251 := RankCircuits.Cash.Proof.pre q5 10000 RankCircuits.Cash.Proof.eps
                      let q252 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q251
                      let q253 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q252) 1 RankCircuits.Cash.Proof.eps
                      let q254 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q253
                      let q255 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps)
                      let q256 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q255) 1 RankCircuits.Cash.Proof.eps
                      let q257 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q256
                      have q258 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q252
                      have q259 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q255
                      have q260 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q261 := @RankCircuits.Cash.Proof.left1 ℝ _ q252 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps)) q255 RankCircuits.Cash.Proof.z q252 q260
                        (@RankCircuits.Cash.Proof.azr ℝ q4 q252)
                      have q263 := RankCircuits.Cash.Proof.preB q5 _ _ _ 5000 5000 q26
                      have q264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q263 rfl
                      let q266 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 5000 RankCircuits.Cash.Proof.eps)
                      have q267 := RankCircuits.Cash.Proof.preB q5 _ _ _ 2500 2500 q26
                      have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q267 rfl
                      let q270 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 2500 RankCircuits.Cash.Proof.eps)
                      have q271 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1250 1250 q26
                      have q272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q271 rfl
                      let q274 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1250 RankCircuits.Cash.Proof.eps)
                      have q275 := RankCircuits.Cash.Proof.preB q5 _ _ _ 625 625 q26
                      have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q275 rfl
                      let q278 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 625 RankCircuits.Cash.Proof.eps)
                      have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 624 1 q26) rfl
                      let q281 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 624 RankCircuits.Cash.Proof.eps)
                      have q282 := RankCircuits.Cash.Proof.preB q5 _ _ _ 312 312 q26
                      have q283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q282 rfl
                      let q285 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 312 RankCircuits.Cash.Proof.eps)
                      have q286 := RankCircuits.Cash.Proof.preB q5 _ _ _ 156 156 q26
                      have q287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q286 rfl
                      let q289 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 156 RankCircuits.Cash.Proof.eps)
                      have q290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 78 78 q26) rfl
                      let q292 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 78 RankCircuits.Cash.Proof.eps)
                      have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 39 39 q26) rfl
                      let q295 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 39 RankCircuits.Cash.Proof.eps)
                      have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 38 1 q26) rfl
                      let q298 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 38 RankCircuits.Cash.Proof.eps)
                      have q299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 19 19 q26) rfl
                      let q301 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 19 RankCircuits.Cash.Proof.eps)
                      have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 18 1 q26) rfl
                      let q304 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 18 RankCircuits.Cash.Proof.eps)
                      have q305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 9 9 q26) rfl
                      let q307 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 9 RankCircuits.Cash.Proof.eps)
                      have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 8 1 q26) rfl
                      let q310 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 8 RankCircuits.Cash.Proof.eps)
                      have q311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 4 4 q26) rfl
                      let q313 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 4 RankCircuits.Cash.Proof.eps)
                      have q314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q26) rfl
                      let q316 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 2 RankCircuits.Cash.Proof.eps)
                      have q317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q26) rfl
                      have q319 := fun (q315 : RankCircuits.Cash.L.D q316 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q317 _ _ _ (RankCircuits.Cash.L.refute _ _ q206) (RankCircuits.Cash.L.refute _ _ q206) q315 rfl
                      have q321 := fun (q312 : RankCircuits.Cash.L.D q313 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q314 _ _ _ (RankCircuits.Cash.L.refute _ _ q319) (RankCircuits.Cash.L.refute _ _ q319) q312 rfl
                      have q323 := fun (q309 : RankCircuits.Cash.L.D q310 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q311 _ _ _ (RankCircuits.Cash.L.refute _ _ q321) (RankCircuits.Cash.L.refute _ _ q321) q309 rfl
                      have q325 := fun (q306 : RankCircuits.Cash.L.D q307 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q308 _ _ _ (RankCircuits.Cash.L.refute _ _ q323) (RankCircuits.Cash.L.refute _ _ q206) q306 rfl
                      have q327 := fun (q303 : RankCircuits.Cash.L.D q304 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q305 _ _ _ (RankCircuits.Cash.L.refute _ _ q325) (RankCircuits.Cash.L.refute _ _ q325) q303 rfl
                      have q329 := fun (q300 : RankCircuits.Cash.L.D q301 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q302 _ _ _ (RankCircuits.Cash.L.refute _ _ q327) (RankCircuits.Cash.L.refute _ _ q206) q300 rfl
                      have q331 := fun (q297 : RankCircuits.Cash.L.D q298 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q299 _ _ _ (RankCircuits.Cash.L.refute _ _ q329) (RankCircuits.Cash.L.refute _ _ q329) q297 rfl
                      have q333 := fun (q294 : RankCircuits.Cash.L.D q295 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q296 _ _ _ (RankCircuits.Cash.L.refute _ _ q331) (RankCircuits.Cash.L.refute _ _ q206) q294 rfl
                      have q335 := fun (q291 : RankCircuits.Cash.L.D q292 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q293 _ _ _ (RankCircuits.Cash.L.refute _ _ q333) (RankCircuits.Cash.L.refute _ _ q333) q291 rfl
                      have q337 := fun (q288 : RankCircuits.Cash.L.D q289 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q290 _ _ _ (RankCircuits.Cash.L.refute _ _ q335) (RankCircuits.Cash.L.refute _ _ q335) q288 rfl
                      have q339 := fun (q284 : RankCircuits.Cash.L.D q285 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q287 _ _ _ (RankCircuits.Cash.L.refute _ _ q337) (RankCircuits.Cash.L.refute _ _ q337) q284 rfl
                      have q341 := fun (q280 : RankCircuits.Cash.L.D q281 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q283 _ _ _ (RankCircuits.Cash.L.refute _ _ q339) (RankCircuits.Cash.L.refute _ _ q339) q280 rfl
                      have q343 := fun (q277 : RankCircuits.Cash.L.D q278 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q279 _ _ _ (RankCircuits.Cash.L.refute _ _ q341) (RankCircuits.Cash.L.refute _ _ q206) q277 rfl
                      have q345 := fun (q273 : RankCircuits.Cash.L.D q274 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q276 _ _ _ (RankCircuits.Cash.L.refute _ _ q343) (RankCircuits.Cash.L.refute _ _ q343) q273 rfl
                      have q347 := fun (q269 : RankCircuits.Cash.L.D q270 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q272 _ _ _ (RankCircuits.Cash.L.refute _ _ q345) (RankCircuits.Cash.L.refute _ _ q345) q269 rfl
                      have q349 := fun (q265 : RankCircuits.Cash.L.D q266 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q268 _ _ _ (RankCircuits.Cash.L.refute _ _ q347) (RankCircuits.Cash.L.refute _ _ q347) q265 rfl
                      have q351 := fun (q262 : RankCircuits.Cash.L.D q252 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q264 _ _ _ (RankCircuits.Cash.L.refute _ _ q349) (RankCircuits.Cash.L.refute _ _ q349) q262 rfl
                      have q352 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5)
                      have q353 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q352 q317
                      have q354 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q353 q314
                      have q355 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q354 q311
                      have q356 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q355 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q308
                      have q357 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q356 q305
                      have q358 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q357 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q302
                      have q359 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q358 q299
                      have q360 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q359 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q296
                      have q361 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q360 q293
                      have q362 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q361 q290
                      have q363 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q362 q287
                      have q364 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q363 q283
                      have q365 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q364 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q279
                      have q366 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q365 q276
                      have q367 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q366 q272
                      have q368 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q367 q268
                      have q369 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q368 q264
                      have q370 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q251 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q371 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) (RankCircuits.Cash.Proof.normNeg _ _ _ q369 q370) (@RankCircuits.Cash.Proof.ajs ℝ _ q255 _)
                      have q372 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q371 (Stage.gap_A p)
                      have q373 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q251 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q374 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q375 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q373 q374 q114
                      have q376 := RankCircuits.Cash.L.negD _ _ 5 q375 (RankCircuits.Cash.L.packD _ _ q372)
                      have q377 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q256 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q378 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q256
                      have q379 := @RankCircuits.Cash.Proof.left1 ℝ _ q254 q257 q378 RankCircuits.Cash.Proof.z q254 q377 (@RankCircuits.Cash.Proof.azr ℝ q4 q254)
                      have q381 := fun (q250 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q254 q257) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q258 q259 q261 q379 _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q351)
                        (@RankCircuits.Cash.L.topD ℝ q4 q255) q376 q250 (@Eq.refl Bool true)
                      have q382 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q253 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q383 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q382 q377 q114
                      have q384 := RankCircuits.Cash.L.negD _ _ _ q383 (RankCircuits.Cash.L.refute _ _ q381)
                      have q385 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q253) q378) RankCircuits.Cash.Proof.Kind.ge q384
                      have q386 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 9999⟩) rfl
                      have q387 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q253) rfl
                      have q388 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 9999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q256) rfl
                      have q389 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q387 q388 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q390 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q385 q386 q389
                      have q391 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q244 q249) q390 (@RankCircuits.Cash.Proof.left0 ℝ _ q247 q248 _ _ _
                        (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ q247 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q247 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q248))
                      have q392 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q307
                      have q393 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q304
                      let q394 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q307) 1 RankCircuits.Cash.Proof.eps
                      have q395 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q394 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q396 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q394 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q397 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q304) 1 RankCircuits.Cash.Proof.eps
                      let q398 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q397
                      have q399 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q396 (@RankCircuits.Cash.Proof.azl ℝ q4 q398)
                      have q400 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q392 q393 q305 q395 q399
                      have q401 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q397 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q402 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q396 q401 q114
                      have q403 := RankCircuits.Cash.L.negD _ _ 4 q402 (RankCircuits.Cash.L.packD _ _ q400)
                      have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q394) (@Eq.refl Bool true)
                      have q405 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q397) rfl
                      let q406 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q394
                      let q407 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q397
                      have q408 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q404 q405 (@RankCircuits.Cash.Proof.aj ℝ q4 q406 q407)
                      have q409 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q408 q403
                      have q410 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q406 q407) RankCircuits.Cash.Proof.Kind.eq q409
                      have q411 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 624⟩) (⟨0, 64, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q394) rfl
                      have q412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 624⟩) (⟨32, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q397) rfl
                      let q413 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 624⟩ q397
                      have q414 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 64, 624⟩ q394) q413
                      have q415 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q411 q412 q414
                      have q416 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q391 (RankCircuits.Cash.Proof.heqMul _ _ _ q410 q415) (@RankCircuits.Cash.Proof.both ℝ _ _ q248 _ q413 _ _ _
                        (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.ajs ℝ _ q248 q413) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      let q418 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 195 RankCircuits.Cash.Proof.eps)
                      let q419 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q418) 1 RankCircuits.Cash.Proof.eps
                      let q420 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q419
                      let q421 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 194 RankCircuits.Cash.Proof.eps)
                      let q422 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q421) 1 RankCircuits.Cash.Proof.eps
                      let q423 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q420 q257) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q422)
                      have q424 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q421
                      have q425 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q418
                      have q426 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 194 1 q26) rfl
                      let q427 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q422
                      have q428 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q377 (@RankCircuits.Cash.Proof.azr ℝ q4 q420)
                      have q429 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q422 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q430 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q420 q257) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q422) q378 q427 q420 RankCircuits.Cash.Proof.z q420 q428 q429
                        (@RankCircuits.Cash.Proof.azr ℝ q4 q420)
                      have q431 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q424 q259 q425 q426 (@RankCircuits.Cash.Proof.ajs ℝ q4 q427 q378) q430
                      have q433 := RankCircuits.Cash.Proof.preB p.L _ _ _ 195 195 q26
                      have q434 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q433 rfl
                      let q436 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 390 RankCircuits.Cash.Proof.eps)
                      have q437 := RankCircuits.Cash.Proof.preB p.L _ _ _ 390 390 q26
                      have q438 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q437 rfl
                      have q439 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q434)
                      let q441 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 780 RankCircuits.Cash.Proof.eps)
                      have q442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 780 1 q26) rfl
                      let q444 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 781 RankCircuits.Cash.Proof.eps)
                      have q445 := RankCircuits.Cash.Proof.preB p.L _ _ _ 781 781 q26
                      have q446 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q445 rfl
                      let q448 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 1562 RankCircuits.Cash.Proof.eps)
                      have q449 := RankCircuits.Cash.Proof.preB p.L _ _ _ 1562 1562 q26
                      have q450 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q449 rfl
                      have q451 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q446)
                      let q453 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 3124 RankCircuits.Cash.Proof.eps)
                      have q454 := RankCircuits.Cash.Proof.preB p.L _ _ _ 3124 1 q26
                      have q455 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q454 rfl
                      have q458 := RankCircuits.Cash.Proof.preB p.L _ _ _ 6250 6250 q26
                      have q459 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q458 rfl
                      have q460 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q227)
                      let q462 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 12500 RankCircuits.Cash.Proof.eps)
                      have q463 := RankCircuits.Cash.Proof.preB p.L _ _ _ 12500 12500 q26
                      have q464 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q463 rfl
                      have q465 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q459)
                      let q467 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 25000 RankCircuits.Cash.Proof.eps)
                      have q468 := RankCircuits.Cash.Proof.preB p.L _ _ _ 25000 25000 q26
                      have q469 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q468 rfl
                      have q470 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q464)
                      let q472 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 50000 RankCircuits.Cash.Proof.eps)
                      have q473 := RankCircuits.Cash.Proof.preB p.L _ _ _ 50000 50000 q26
                      have q474 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q473 rfl
                      have q475 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q469)
                      let q477 := p.L ^ 100000
                      have q478 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q4 q477)
                      let q480 := q477⁻¹
                      let q481 := RankCircuits.Cash.Proof.pre q480 1 RankCircuits.Cash.Proof.eps
                      have q482 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q481 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q483 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q480) q482
                      have q484 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q481)
                      have q485 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q483 q484
                      let q488 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q481
                      have q489 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L)
                      have q490 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 1 1 q26) rfl
                      have q491 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q489 q490
                      have q492 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 2 1 q26) rfl
                      have q493 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q491 (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q492
                      have q494 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 3 3 q26) rfl
                      have q495 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q493 q494
                      have q496 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 6 6 q26) rfl
                      have q497 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q495 q496
                      have q498 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 12 12 q26) rfl
                      have q499 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q497 q498
                      have q500 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 24 24 q26) rfl
                      have q501 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q499 q500
                      have q502 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 48 48 q26) rfl
                      have q503 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q501 q502
                      have q504 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 96 1 q26) rfl
                      have q505 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q503 (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q504
                      have q506 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 97 97 q26) rfl
                      have q507 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q505 q506
                      have q508 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q507 (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q426
                      have q509 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q508 q434
                      have q510 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q509 q438
                      have q511 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q510 (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q442
                      have q512 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q511 q446
                      have q513 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q512 q450
                      have q514 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q513 (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q455
                      have q515 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q514 q227
                      have q516 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q515 q459
                      have q517 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q516 q464
                      have q518 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q517 q469
                      have q519 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q518 q474
                      have q520 := RankCircuits.Cash.Proof.invOther _ _ _ _ q519 q519 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q480)
                      have q521 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q477⁻¹)
                      have q522 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                        (@RankCircuits.Cash.Proof.normZero ℝ q4) q114) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (Stage.s_rule p))
                      have q523 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q481) (@Eq.refl Bool true)
                      have q524 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q480 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q488 q488 (@RankCircuits.Cash.Proof.normOne ℝ q4)
                        (@RankCircuits.Cash.Proof.normAtom ℝ q4 q480) q523
                      have q525 := @Eq.trans ℝ (1 / q477) (1 * q480) q488 (@RankCircuits.Cash.Rules.div_rule ℝ q4 1 q477) q524
                      let q526 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                      have q527 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q526 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q528 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q527
                      have q529 := @RankCircuits.Cash.Proof.aj ℝ q4 q488 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q526)
                      have q530 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q525 q528 q529
                      have q531 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q530 (And.right (Stage.s_rule p))
                      have q532 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q526 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q533 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q482 q532 q114
                      have q534 := RankCircuits.Cash.L.negD _ _ 5 q533 (RankCircuits.Cash.L.packD _ _ q531)
                      let q535 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q526
                      have q536 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q535
                      have q537 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q481 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q538 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q481) q535 q488 RankCircuits.Cash.Proof.z q535 q537 (@RankCircuits.Cash.Proof.azl ℝ q4 q535)
                      let q539 := RankCircuits.Cash.Proof.pre (Real.log q477⁻¹) 1 RankCircuits.Cash.Proof.eps
                      have q540 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q539 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q541 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q535) 1 RankCircuits.Cash.Proof.eps
                      let q542 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q541
                      have q543 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q540 (@RankCircuits.Cash.Proof.azr ℝ q4 q542)
                      let q544 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q539
                      let q545 := RankCircuits.Cash.Proof.node q542 q544
                      have q547 := fun (q487 : RankCircuits.Cash.L.D q488 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q536 (RankCircuits.Cash.L.linkGiven _ _ _ q520 q521) q538 q543 1 _ 6 _
                        (RankCircuits.Cash.L.packD _ _ q522) q487 q534 (@RankCircuits.Cash.L.topD ℝ q4 q545) (@Eq.refl Bool true)
                      have q548 := RankCircuits.Cash.L.negD _ _ _ q482 (RankCircuits.Cash.L.refute _ _ q547)
                      have q550 := fun (q479 : q480 ≤ 0) => have q486 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q485 q479 :); have q549 := (RankCircuits.Cash.L.intersect _ 5 2
                        (RankCircuits.Cash.L.packD _ _ q486) q548 :); (RankCircuits.Cash.L.botD _ q549 :)
                      have q552 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q114
                      have q553 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 100000 RankCircuits.Cash.Proof.eps))
                      have q554 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q519 q552 q553
                      have q558 := fun (q476 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 100000 RankCircuits.Cash.Proof.eps)) 6) => have q557 := (fun (q551 : 0 < q477) =>
                        have q555 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q554 q551 :); have q556 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q555) q476 :);
                        (RankCircuits.Cash.L.botD _ q556 :) :); (Or.elim (And.left q478) q550 q557 :)
                      have q560 := fun (q471 : RankCircuits.Cash.L.D q472 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q474 _ 5 _ q471 q475 (RankCircuits.Cash.L.refute _ _ q558) rfl
                      have q562 := fun (q466 : RankCircuits.Cash.L.D q467 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q469 _ 5 _ q466 q470 (RankCircuits.Cash.L.refute _ _ q560) rfl
                      have q564 := fun (q461 : RankCircuits.Cash.L.D q462 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q464 _ 5 _ q461 q465 (RankCircuits.Cash.L.refute _ _ q562) rfl
                      have q566 := fun (q457 : RankCircuits.Cash.L.D q224 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q459 _ 5 _ q457 q460 (RankCircuits.Cash.L.refute _ _ q564) rfl
                      have q568 := fun (q456 : RankCircuits.Cash.L.D q222 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q227 _ _ _ q456 (@RankCircuits.Cash.L.topD ℝ q4 q222) (RankCircuits.Cash.L.refute _ _ q566) rfl
                      have q570 := fun (q452 : RankCircuits.Cash.L.D q453 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q455 _ _ _ q452 (@RankCircuits.Cash.L.topD ℝ q4 q255) (RankCircuits.Cash.L.refute _ _ q568) rfl
                      have q571 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q450)
                      have q572 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q570) q571
                      have q574 := fun (q447 : RankCircuits.Cash.L.D q448 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q450 _ 5 _ q447 q451 q572 rfl
                      have q576 := fun (q443 : RankCircuits.Cash.L.D q444 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q446 _ _ _ q443 (@RankCircuits.Cash.L.topD ℝ q4 q444) (RankCircuits.Cash.L.refute _ _ q574) rfl
                      have q578 := fun (q440 : RankCircuits.Cash.L.D q441 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q442 _ _ _ q440 (@RankCircuits.Cash.L.topD ℝ q4 q255) (RankCircuits.Cash.L.refute _ _ q576) rfl
                      have q579 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q438)
                      have q580 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q578) q579
                      have q582 := fun (q435 : RankCircuits.Cash.L.D q436 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q438 _ 5 _ q435 q439 q580 rfl
                      have q584 := fun (q432 : RankCircuits.Cash.L.D q418 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q434 _ _ _ q432 (@RankCircuits.Cash.L.topD ℝ q4 q418) (RankCircuits.Cash.L.refute _ _ q582) rfl
                      have q586 := fun (q417 : RankCircuits.Cash.L.D q423 3) => RankCircuits.Cash.L.orClash _ _ _ _ q431 (RankCircuits.Cash.L.refute _ _ q584) q417
                      have q587 := @RankCircuits.Cash.L.unpackD ℝ q4 q423 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q586)
                      have q588 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1953124⟩) (⟨0, 1, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q422) (@Eq.refl Bool true)
                      have q589 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1953124⟩) (⟨1, 0, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q419) (@Eq.refl Bool true)
                      have q590 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1953124⟩) (⟨0, 1, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q256) rfl
                      let q591 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1953124⟩ q419
                      let q592 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1953124⟩ q256
                      have q593 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q589 q590 (@RankCircuits.Cash.Proof.aj ℝ q4 q591 q592)
                      let q594 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1953124⟩ q422
                      have q595 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q591 q592) q594
                      have q596 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q593 q588 q595
                      let q598 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps)
                      let q599 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q598) 1 RankCircuits.Cash.Proof.eps
                      let q600 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q599
                      let q601 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q541
                      let q602 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps)
                      let q603 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q602) 1 RankCircuits.Cash.Proof.eps
                      let q604 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q600 q601) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q603)
                      have q605 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q602
                      have q606 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q598
                      have q607 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q26) rfl
                      let q608 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q603
                      have q609 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q541 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q610 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q609 (@RankCircuits.Cash.Proof.azr ℝ q4 q600)
                      have q611 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q603 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q612 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q610 q611 (@RankCircuits.Cash.Proof.azr ℝ q4 q600)
                      have q613 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q605 q536 q606 q607 (@RankCircuits.Cash.Proof.ajs ℝ q4 q608 q542) q612
                      have q616 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q26) rfl
                      have q618 := fun (q615 : RankCircuits.Cash.L.D q602 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q616 1 1 _ (RankCircuits.Cash.L.packD _ _ q522) (RankCircuits.Cash.L.packD _ _ q522) q615 rfl
                      have q620 := fun (q614 : RankCircuits.Cash.L.D q598 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q607 _ 1 _ (RankCircuits.Cash.L.refute _ _ q618) (RankCircuits.Cash.L.packD _ _ q522) q614 rfl
                      have q621 := @RankCircuits.Cash.L.weaken ℝ _ q598 1 3 rfl (RankCircuits.Cash.L.refute _ _ q620)
                      have q623 := fun (q597 : RankCircuits.Cash.L.D q604 3) => RankCircuits.Cash.L.orClash _ _ _ _ q613 q621 q597
                      have q624 := @RankCircuits.Cash.L.unpackD ℝ q4 q604 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q623)
                      have q625 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 3671874999⟩) (⟨1, 0, 3671874999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q603) rfl
                      have q626 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3671874999⟩) (⟨0, 1, 3671874999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q599) (@Eq.refl Bool true)
                      have q627 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 3671874999⟩) (⟨1, 0, 3671874999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) rfl
                      let q628 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 3671874999⟩ q599
                      let q629 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3671874999⟩ q541
                      have q630 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q626 q627 (@RankCircuits.Cash.Proof.aj ℝ q4 q628 q629)
                      let q631 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3671874999⟩ q603
                      have q632 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q628 q629) q631
                      have q633 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q630 q625 q632
                      have q634 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q587 q596) (RankCircuits.Cash.Proof.heqMul _ _ _ q624 q633) (@RankCircuits.Cash.Proof.both ℝ _ _ q594 _ q631 _ _ _
                        (@RankCircuits.Cash.Proof.both ℝ _ q591 q592 q628 q629 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q591 q628) (@RankCircuits.Cash.Proof.ajs ℝ _ q592 q629) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                        (@RankCircuits.Cash.Proof.ajs ℝ _ q594 q631) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      let q636 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q310) 1 RankCircuits.Cash.Proof.eps
                      let q637 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q406 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q636)) q203
                      have q638 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q310
                      let q639 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q636
                      have q640 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q636 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q641 := @RankCircuits.Cash.Proof.left1 ℝ _ q406 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q636) q639 RankCircuits.Cash.Proof.z q406 q640 (@RankCircuits.Cash.Proof.azr ℝ q4 q406)
                      have q642 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q641 q200 (@RankCircuits.Cash.Proof.azr ℝ q4 q406)
                      have q643 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q638 q10 q392 q308 (@RankCircuits.Cash.Proof.aj ℝ q4 q639 q9) q642
                      have q644 := @RankCircuits.Cash.L.weaken ℝ _ q307 1 3 rfl (RankCircuits.Cash.L.refute _ _ q325)
                      have q646 := fun (q635 : RankCircuits.Cash.L.D q637 3) => RankCircuits.Cash.L.orClash _ _ _ _ q643 q644 q635
                      have q647 := @RankCircuits.Cash.L.unpackD ℝ q4 q637 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q646)
                      have q648 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨64, 0, 624⟩) (⟨0, 64, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                      have q649 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 624⟩) (⟨64, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q394) rfl
                      have q650 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨64, 0, 624⟩) (⟨0, 64, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q636) (@Eq.refl Bool true)
                      let q651 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 624⟩ q394
                      let q652 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 624⟩ q636
                      have q653 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q649 q650 (@RankCircuits.Cash.Proof.aj ℝ q4 q651 q652)
                      have q654 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q651 q652) (RankCircuits.Cash.Proof.leaf ⟨0, 64, 624⟩ q8)
                      have q655 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q653 q648 q654
                      let q657 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q298) 1 RankCircuits.Cash.Proof.eps
                      let q658 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q657
                      let q659 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q295) 1 RankCircuits.Cash.Proof.eps
                      let q660 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q658 q9) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q659)
                      have q661 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q298
                      have q662 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q295
                      have q663 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q657 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q664 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q657) q203 q658 q9 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q663 q200 q114
                      have q665 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q659)
                      have q666 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q664 q665
                      have q667 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q661 q10 q662 q296 (@RankCircuits.Cash.Proof.aj ℝ q4 q658 q9) q666
                      have q668 := @RankCircuits.Cash.L.weaken ℝ _ q295 1 3 rfl (RankCircuits.Cash.L.refute _ _ q333)
                      have q669 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q659 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q670 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q657 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q671 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q672 := @RankCircuits.Cash.Proof.both ℝ _ q658 q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q657) q203 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q670 q671 q114
                      have q673 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q672 q669 q114
                      have q675 := fun (q656 : RankCircuits.Cash.L.D q660 3) => RankCircuits.Cash.L.orClash _ _ _ _ q667 q668 (RankCircuits.Cash.L.negD _ _ _ q673 q656)
                      have q676 := @RankCircuits.Cash.L.unpackD ℝ q4 q660 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q675)
                      have q677 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 624⟩) (⟨16, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q659) (@Eq.refl Bool true)
                      have q678 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 624⟩) (⟨0, 16, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q657) (@Eq.refl Bool true)
                      have q679 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 624⟩) (⟨0, 16, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                      let q680 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 624⟩ q657
                      let q681 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 624⟩ q8
                      have q682 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q678 q679 (@RankCircuits.Cash.Proof.aj ℝ q4 q680 q681)
                      let q683 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 624⟩ q659
                      have q684 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q680 q681) q683
                      have q685 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q682 q677 q684
                      have q686 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q8 (⟨0, 64, 624⟩) (⟨0, 16, 624⟩) (⟨0, 16, 124⟩) rfl
                      let q687 := RankCircuits.Cash.Proof.node q652 q680
                      have q688 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q652 q680) (@RankCircuits.Cash.Proof.aj ℝ q4 q651 q687)
                      let q689 := RankCircuits.Cash.Proof.node q651 q687
                      let q690 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 124⟩ q8
                      have q691 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q688 q686 (@RankCircuits.Cash.Proof.aj ℝ q4 q689 q690)
                      have q692 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q689 q690) q683
                      have q693 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q691 q692
                      have q694 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q647 q655) (RankCircuits.Cash.Proof.heqMul _ _ _ q676 q685) q693
                      have q695 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q436
                      have q696 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q441
                      let q697 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q436) 1 RankCircuits.Cash.Proof.eps
                      have q698 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q697 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q699 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q697 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q700 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q441) 1 RankCircuits.Cash.Proof.eps
                      let q701 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q700
                      have q702 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q699 (@RankCircuits.Cash.Proof.azr ℝ q4 q701)
                      have q703 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q695 q696 q438 q698 q702
                      have q704 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q703)
                      have q705 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7812499⟩) (⟨1, 0, 7812499⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q700) (@Eq.refl Bool true)
                      have q706 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 7812499⟩) (⟨0, 1, 3906249⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q697) (@Eq.refl Bool true)
                      let q707 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7812499⟩ q700
                      let q708 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 3906249⟩ q697
                      have q709 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q705 q706 (@RankCircuits.Cash.Proof.aj ℝ q4 q707 q708)
                      have q710 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q694 (RankCircuits.Cash.Proof.heqMul _ _ _ q704 q709) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q683 _ _ _
                        (@RankCircuits.Cash.Proof.right0 ℝ _ q707 q708 q683 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q683 q707) (@RankCircuits.Cash.Proof.aj ℝ _ _ q708)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have q711 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q313
                      let q712 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q313) 1 RankCircuits.Cash.Proof.eps
                      have q713 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q712 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q714 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q712 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q715 := @RankCircuits.Cash.Proof.left1 ℝ _ q639 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q712) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q712) RankCircuits.Cash.Proof.z q639 q714
                        (@RankCircuits.Cash.Proof.azr ℝ q4 q639)
                      have q716 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q711 q638 q311 q713 q715
                      have q717 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q716)
                      have q718 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 624⟩) (⟨64, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q636) rfl
                      have q719 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 624⟩) (⟨0, 128, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q712) (@Eq.refl Bool true)
                      let q720 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 624⟩ q712
                      have q721 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨64, 0, 624⟩ q636) q720
                      have q722 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q718 q719 q721
                      have q723 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q636 (⟨0, 64, 624⟩) (⟨64, 0, 624⟩) rfl
                      have q724 := @RankCircuits.Cash.Proof.left0 ℝ _ q652 q680 (RankCircuits.Cash.Proof.leaf ⟨64, 0, 624⟩ q636) RankCircuits.Cash.Proof.z q680 q723 (@RankCircuits.Cash.Proof.azl ℝ q4 q680)
                      have q725 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q724 (@RankCircuits.Cash.Proof.aj ℝ q4 q680 q720)
                      let q726 := RankCircuits.Cash.Proof.node q680 q720
                      have q727 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q725 (@RankCircuits.Cash.Proof.aj ℝ q4 q651 q726)
                      let q728 := RankCircuits.Cash.Proof.node q651 q726
                      have q729 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q727 (@RankCircuits.Cash.Proof.aj ℝ q4 q728 q690)
                      have q730 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q728 q690) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q683 q707) q708)
                      have q731 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q729 q730
                      have q732 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q710 (RankCircuits.Cash.Proof.heqMul _ _ _ q717 q722) q731
                      let q733 := RankCircuits.Cash.Proof.node q591 q628
                      let q734 := RankCircuits.Cash.Proof.node q733 q726
                      have q735 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q733 q726) (@RankCircuits.Cash.Proof.aj ℝ q4 q651 q734)
                      let q736 := RankCircuits.Cash.Proof.node q690 q592
                      have q737 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q592 q690) (@RankCircuits.Cash.Proof.aj ℝ q4 q629 q736)
                      let q738 := RankCircuits.Cash.Proof.node q651 q734
                      let q739 := RankCircuits.Cash.Proof.node q629 q736
                      have q740 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q735 q737 (@RankCircuits.Cash.Proof.aj ℝ q4 q738 q739)
                      let q741 := RankCircuits.Cash.Proof.node q631 q683
                      let q742 := RankCircuits.Cash.Proof.node q707 q594
                      have q743 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q631 q683) (@RankCircuits.Cash.Proof.ajs ℝ q4 q594 q707) (@RankCircuits.Cash.Proof.aj ℝ q4 q741 q742)
                      let q744 := RankCircuits.Cash.Proof.node q741 q742
                      have q745 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q743 (@RankCircuits.Cash.Proof.aj ℝ q4 q744 q708)
                      let q746 := RankCircuits.Cash.Proof.node q744 q708
                      have q747 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q738 q739) q746
                      have q748 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q740 q745 q747
                      have q749 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q634 q732 q748
                      have q750 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q448
                      have q751 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q453
                      let q752 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q448) 1 RankCircuits.Cash.Proof.eps
                      have q753 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q752 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q754 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q752 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q755 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q453) 1 RankCircuits.Cash.Proof.eps
                      let q756 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q755
                      have q757 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q754 (@RankCircuits.Cash.Proof.azl ℝ q4 q756)
                      have q758 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q750 q751 q450 q753 q757
                      have q759 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q755 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q760 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q754 q759 q114
                      have q761 := RankCircuits.Cash.L.negD _ _ 4 q760 (RankCircuits.Cash.L.packD _ _ q758)
                      have q762 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q752) (@Eq.refl Bool true)
                      have q763 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q755) rfl
                      let q764 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q752
                      let q765 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q755
                      have q766 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q762 q763 (@RankCircuits.Cash.Proof.aj ℝ q4 q764 q765)
                      have q767 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q766 q761
                      have q768 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q764 q765) RankCircuits.Cash.Proof.Kind.eq q767
                      have q769 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 15624999⟩) (⟨0, 1, 15624999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q752) rfl
                      have q770 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 15624999⟩) (⟨1, 0, 31249999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q755) rfl
                      let q771 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 15624999⟩ q752
                      let q772 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 31249999⟩ q755
                      have q773 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q769 q770 (@RankCircuits.Cash.Proof.aj ℝ q4 q771 q772)
                      have q774 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q301
                      let q775 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q301) 1 RankCircuits.Cash.Proof.eps
                      have q776 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q775 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q777 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q775 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q778 := @RankCircuits.Cash.Proof.left1 ℝ _ q658 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q775) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q775) RankCircuits.Cash.Proof.z q658 q777
                        (@RankCircuits.Cash.Proof.azr ℝ q4 q658)
                      have q779 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q774 q661 q299 q776 q778
                      have q780 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q779)
                      have q781 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 624⟩) (⟨16, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q657) rfl
                      have q782 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 624⟩) (⟨0, 32, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q775) (@Eq.refl Bool true)
                      let q783 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 624⟩ q657
                      let q784 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 624⟩ q775
                      have q785 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q781 q782 (@RankCircuits.Cash.Proof.aj ℝ q4 q783 q784)
                      have q786 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 30 30 q26) rfl
                      have q787 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 30 RankCircuits.Cash.Proof.eps))
                      have q788 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 60 RankCircuits.Cash.Proof.eps))
                      let q789 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 30 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                      have q790 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q789 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q791 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q789 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q792 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 60 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                      let q793 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q792
                      have q794 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q791 (@RankCircuits.Cash.Proof.azr ℝ q4 q793)
                      have q795 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q787 q788 q786 q790 q794
                      have q796 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q795)
                      have q797 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 58749999999⟩) (⟨0, 1, 58749999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q792) (@Eq.refl Bool true)
                      have q798 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 58749999999⟩) (⟨1, 0, 29374999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q789) (@Eq.refl Bool true)
                      let q799 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 58749999999⟩ q792
                      have q800 := @RankCircuits.Cash.Proof.aj ℝ q4 q799 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 29374999999⟩ q789)
                      have q801 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q797 q798 q800
                      have q802 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q780 q785) (RankCircuits.Cash.Proof.heqMul _ _ _ q796 q801) (@RankCircuits.Cash.Proof.left1 ℝ _ q783 q784 _ _ _
                        (@RankCircuits.Cash.Proof.right0 ℝ _ q799 _ q784 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q784 q799) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q783 _))
                      have q803 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 15 15 q26) rfl
                      let q804 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 15 RankCircuits.Cash.Proof.eps)
                      have q805 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q804
                      let q806 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q804) 1 RankCircuits.Cash.Proof.eps
                      have q807 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q806 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q808 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q806 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q809 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q789)
                      have q810 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q808 q809
                      have q811 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q805 q787 q803 q807 q810
                      have q812 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q811)
                      have q813 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 29374999999⟩) (⟨0, 1, 29374999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q789) rfl
                      have q814 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 29374999999⟩) (⟨1, 0, 14687499999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q806) (@Eq.refl Bool true)
                      let q815 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 14687499999⟩ q806
                      have q816 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 29374999999⟩ q789) q815
                      have q817 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q813 q814 q816
                      have q818 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q789 (⟨1, 0, 29374999999⟩) (⟨0, 1, 29374999999⟩) rfl
                      let q819 := RankCircuits.Cash.Proof.node q784 q799
                      have q820 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q818 (@RankCircuits.Cash.Proof.azr ℝ q4 q819)
                      have q821 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q820 (@RankCircuits.Cash.Proof.aj ℝ q4 q783 q819)
                      have q822 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q783 q819) q815
                      have q823 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q821 q822
                      have q824 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q802 (RankCircuits.Cash.Proof.heqMul _ _ _ q812 q817) q823
                      have q825 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q462
                      have q826 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q467
                      let q827 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q462) 1 RankCircuits.Cash.Proof.eps
                      have q828 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q827 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q829 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q827 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q830 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q467) 1 RankCircuits.Cash.Proof.eps
                      let q831 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q830
                      have q832 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q829 (@RankCircuits.Cash.Proof.azl ℝ q4 q831)
                      have q833 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q825 q826 q464 q828 q832
                      have q834 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q830 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q835 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q829 q834 q114
                      have q836 := RankCircuits.Cash.L.negD _ _ 4 q835 (RankCircuits.Cash.L.packD _ _ q833)
                      have q837 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q827) (@Eq.refl Bool true)
                      have q838 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q830) rfl
                      let q839 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q827
                      let q840 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q830
                      have q841 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q837 q838 (@RankCircuits.Cash.Proof.aj ℝ q4 q839 q840)
                      have q842 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q841 q836
                      have q843 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q839 q840) RankCircuits.Cash.Proof.Kind.eq q842
                      have q844 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 124999999⟩) (⟨0, 1, 124999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q827) rfl
                      have q845 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 124999999⟩) (⟨1, 0, 249999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q830) rfl
                      let q846 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 124999999⟩ q827
                      let q847 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 249999999⟩ q830
                      have q848 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q844 q845 (@RankCircuits.Cash.Proof.aj ℝ q4 q846 q847)
                      have q849 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q824 (RankCircuits.Cash.Proof.heqMul _ _ _ q843 q848) (@RankCircuits.Cash.Proof.both ℝ _ _ q815 q846 q847 _ _ _
                        (@RankCircuits.Cash.Proof.left1 ℝ _ q783 q819 q846 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q819 q846) (@RankCircuits.Cash.Proof.aj ℝ _ q783 _)) (@RankCircuits.Cash.Proof.ajs ℝ _ q815 q847)
                        (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have q850 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q768 q773) q849 (@RankCircuits.Cash.Proof.both ℝ _ q771 q772 _ _ _ _ _
                        (@RankCircuits.Cash.Proof.right1 ℝ _ q783 _ q771 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q771 _) (@RankCircuits.Cash.Proof.aj ℝ _ q783 _)) (@RankCircuits.Cash.Proof.right0 ℝ _ q847 q815 q772 _ _
                        (@RankCircuits.Cash.Proof.aj ℝ _ q772 q847) (@RankCircuits.Cash.Proof.aj ℝ _ _ q815)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have q851 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q657 (⟨0, 16, 624⟩) (⟨16, 0, 624⟩) rfl
                      have q852 := @RankCircuits.Cash.Proof.left0 ℝ _ q680 q720 q783 RankCircuits.Cash.Proof.z q720 q851 (@RankCircuits.Cash.Proof.azl ℝ q4 q720)
                      let q853 := RankCircuits.Cash.Proof.node q733 q720
                      have q854 := @RankCircuits.Cash.Proof.left1 ℝ _ q733 q726 q783 q720 q853 q852 (@RankCircuits.Cash.Proof.aj ℝ q4 q733 q720)
                      let q855 := RankCircuits.Cash.Proof.node q771 (RankCircuits.Cash.Proof.node q819 q846)
                      have q856 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q854 (@RankCircuits.Cash.Proof.aj ℝ q4 q853 q855)
                      let q857 := RankCircuits.Cash.Proof.node q853 q855
                      have q858 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q856 (@RankCircuits.Cash.Proof.aj ℝ q4 q651 q857)
                      let q859 := RankCircuits.Cash.Proof.node q736 q772
                      have q860 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q736 q772) (@RankCircuits.Cash.Proof.aj ℝ q4 q629 q859)
                      let q861 := RankCircuits.Cash.Proof.node q629 q859
                      have q862 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q860 (@RankCircuits.Cash.Proof.aj ℝ q4 q861 q847)
                      let q863 := RankCircuits.Cash.Proof.node q861 q847
                      have q864 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q862 (@RankCircuits.Cash.Proof.aj ℝ q4 q863 q815)
                      have q865 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q858 q864 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q866 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q651 q857) (RankCircuits.Cash.Proof.node q863 q815)) q746
                      have q867 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q865 q866
                      have q868 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q749 q850 q867
                      have q869 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q256 (⟨1, 0, 9999⟩) (⟨0, 1, 1953124⟩) (⟨3109, 0, 31249999⟩) rfl
                      let q870 := RankCircuits.Cash.Proof.leaf ⟨3109, 0, 31249999⟩ q256
                      have q871 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q869 (@RankCircuits.Cash.Proof.aj ℝ q4 q690 q870)
                      let q872 := RankCircuits.Cash.Proof.node q690 q870
                      have q873 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q871 (@RankCircuits.Cash.Proof.aj ℝ q4 q872 q772)
                      let q874 := RankCircuits.Cash.Proof.node q872 q772
                      have q875 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q873 (@RankCircuits.Cash.Proof.aj ℝ q4 q629 q874)
                      let q876 := RankCircuits.Cash.Proof.node q629 q874
                      have q877 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q875 (@RankCircuits.Cash.Proof.aj ℝ q4 q876 q847)
                      let q878 := RankCircuits.Cash.Proof.node q876 q847
                      have q879 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q877 (@RankCircuits.Cash.Proof.aj ℝ q4 q878 q815)
                      have q880 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q394 (⟨0, 64, 624⟩) (⟨64, 0, 624⟩) rfl
                      let q881 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 9999⟩ q253
                      let q882 := RankCircuits.Cash.Proof.node q247 q881
                      have q883 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q880 (@RankCircuits.Cash.Proof.azr ℝ q4 q882)
                      have q884 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q883 (@RankCircuits.Cash.Proof.aj ℝ q4 q882 q857)
                      have q885 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q882 q857) (RankCircuits.Cash.Proof.node q878 q815)
                      have q886 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q884 q879 q885
                      let q887 := RankCircuits.Cash.Proof.node q413 q594
                      have q888 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q413 q594) (@RankCircuits.Cash.Proof.aj ℝ q4 q707 q887)
                      let q889 := RankCircuits.Cash.Proof.node q707 q887
                      have q890 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q888 (@RankCircuits.Cash.Proof.aj ℝ q4 q741 q889)
                      have q891 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q741 q889) (RankCircuits.Cash.Proof.node q708 q248)
                      have q892 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q890 (@RankCircuits.Cash.Proof.ajs ℝ q4 q248 q708) q891
                      have q893 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q886 q892 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q894 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q416 q868 q893
                      let q895 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 12 RankCircuits.Cash.Proof.eps)
                      have q896 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q895
                      let q897 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 24 RankCircuits.Cash.Proof.eps)
                      have q898 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q897
                      let q899 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q895) 1 RankCircuits.Cash.Proof.eps
                      have q900 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q899 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q901 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q899 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q902 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q897) 1 RankCircuits.Cash.Proof.eps
                      let q903 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q902
                      have q904 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q901 (@RankCircuits.Cash.Proof.azr ℝ q4 q903)
                      have q905 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q896 q898 q498 q900 q904
                      have q906 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q905)
                      have q907 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 1953124⟩) (⟨8, 0, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q902) (@Eq.refl Bool true)
                      have q908 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 1953124⟩) (⟨0, 16, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q899) (@Eq.refl Bool true)
                      let q909 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 1953124⟩ q902
                      let q910 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 1953124⟩ q899
                      have q911 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q907 q908 (@RankCircuits.Cash.Proof.aj ℝ q4 q909 q910)
                      have q912 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q541 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q913 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q541 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q914 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q541) q608 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q541) RankCircuits.Cash.Proof.z q608 q913
                        (@RankCircuits.Cash.Proof.azl ℝ q4 q608)
                      have q915 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q536 q605 q616 q912 q914
                      have q916 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q603 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q917 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q913 q916 q114
                      have q918 := RankCircuits.Cash.L.negD _ _ 4 q917 (RankCircuits.Cash.L.packD _ _ q915)
                      have q919 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) rfl
                      have q920 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q603) rfl
                      have q921 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q919 q920 (@RankCircuits.Cash.Proof.aj ℝ _ q542 _)
                      have q922 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q921 q918
                      have q923 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q542 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q603)) RankCircuits.Cash.Proof.Kind.eq q922
                      have q924 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨31, 0, 58749999999⟩) (⟨31, 0, 58749999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) rfl
                      have q925 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨31, 0, 58749999999⟩) (⟨0, 31, 117499999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q603) rfl
                      have q926 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q924 q925 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q927 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q906 q911) (RankCircuits.Cash.Proof.heqMul _ _ _ q923 q926) (@RankCircuits.Cash.Proof.both ℝ _ q909 q910 _ _ _ _ _
                        (@RankCircuits.Cash.Proof.aj ℝ _ q909 _) (@RankCircuits.Cash.Proof.ajs ℝ _ q910 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      let q928 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 3 RankCircuits.Cash.Proof.eps)
                      have q929 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q928
                      let q930 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 6 RankCircuits.Cash.Proof.eps)
                      have q931 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q930
                      let q932 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q928) 1 RankCircuits.Cash.Proof.eps
                      have q933 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q932 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q934 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q932 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q935 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q930) 1 RankCircuits.Cash.Proof.eps
                      let q936 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q935
                      have q937 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q934 (@RankCircuits.Cash.Proof.azl ℝ q4 q936)
                      have q938 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q929 q931 q494 q933 q937
                      have q939 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q935 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q940 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q934 q939 q114
                      have q941 := RankCircuits.Cash.L.negD _ _ 4 q940 (RankCircuits.Cash.L.packD _ _ q938)
                      have q942 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q932) (@Eq.refl Bool true)
                      have q943 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q935) rfl
                      let q944 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q932
                      let q945 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q935
                      have q946 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q942 q943 (@RankCircuits.Cash.Proof.aj ℝ q4 q944 q945)
                      have q947 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q946 q941
                      have q948 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q944 q945) RankCircuits.Cash.Proof.Kind.eq q947
                      have q949 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 1953124⟩) (⟨0, 64, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q932) rfl
                      have q950 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 1953124⟩) (⟨32, 0, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q935) rfl
                      let q951 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 1953124⟩ q932
                      let q952 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 1953124⟩ q935
                      have q953 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q949 q950 (@RankCircuits.Cash.Proof.aj ℝ q4 q951 q952)
                      have q954 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q316
                      have q955 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q956 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q957 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q316) 1 RankCircuits.Cash.Proof.eps
                      have q958 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q957)
                      have q959 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q956 q958
                      have q960 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q10 q954 q317 q955 q959
                      have q961 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q957 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q962 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q8) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q957) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q8) (RankCircuits.Cash.Proof.leaf
                        ⟨0, 1, 0⟩ q957) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q956 q961 q114
                      have q963 := RankCircuits.Cash.L.negD _ _ 4 q962 (RankCircuits.Cash.L.packD _ _ q960)
                      have q964 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                      have q965 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q957) (@Eq.refl Bool true)
                      let q966 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q957
                      have q967 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q964 q965 (@RankCircuits.Cash.Proof.aj ℝ q4 q9 q966)
                      have q968 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q967 q963
                      have q969 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q9 q966) RankCircuits.Cash.Proof.Kind.eq q968
                      have q970 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 624⟩) (⟨0, 512, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                      have q971 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512, 624⟩) (⟨256, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q957) rfl
                      let q972 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 624⟩ q8
                      let q973 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 624⟩ q957
                      have q974 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q970 q971 (@RankCircuits.Cash.Proof.aj ℝ q4 q972 q973)
                      have q975 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q444
                      let q976 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q444) 1 RankCircuits.Cash.Proof.eps
                      have q977 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q976 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q978 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q976 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q979 := @RankCircuits.Cash.Proof.left1 ℝ _ q764 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q976) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q976) RankCircuits.Cash.Proof.z q764 q978
                        (@RankCircuits.Cash.Proof.azr ℝ q4 q764)
                      have q980 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q975 q750 q446 q977 q979
                      have q981 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q980)
                      have q982 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 15624999⟩) (⟨1, 0, 15624999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q752) rfl
                      have q983 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 15624999⟩) (⟨0, 1, 7812499⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q976) (@Eq.refl Bool true)
                      let q984 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 15624999⟩ q752
                      let q985 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7812499⟩ q976
                      have q986 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q982 q983 (@RankCircuits.Cash.Proof.aj ℝ q4 q984 q985)
                      have q987 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q969 q974) (RankCircuits.Cash.Proof.heqMul _ _ _ q981 q986) (@RankCircuits.Cash.Proof.right0 ℝ _ q984 q985 _ _ _
                        (@RankCircuits.Cash.Proof.ajs ℝ _ _ q984) (@RankCircuits.Cash.Proof.aj ℝ _ _ q985))
                      let q988 := RankCircuits.Cash.Proof.node q952 q972
                      have q989 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q952 q972) (@RankCircuits.Cash.Proof.aj ℝ q4 q988 q973)
                      let q990 := RankCircuits.Cash.Proof.node q951 q984
                      let q991 := RankCircuits.Cash.Proof.node q988 q973
                      have q992 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q951 q984) q989 (@RankCircuits.Cash.Proof.aj ℝ q4 q990 q991)
                      have q993 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q990 q991) q985
                      have q994 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q992 q993
                      have q995 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q948 q953) q987 q994
                      have q996 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q477))
                      have q997 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q477)
                      let q998 := RankCircuits.Cash.Proof.pre (Real.log q477) 1 RankCircuits.Cash.Proof.eps
                      have q999 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q998 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1000 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q539 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1001 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q998) q544
                      have q1002 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q997 q999) (RankCircuits.Cash.Proof.normNeg _ _ _ q521 q1000) q1001
                      have q1003 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q1002 q996
                      have q1004 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q998 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q1005 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q998
                      let q1006 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q539
                      have q1007 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q998) q544 q1005 q1006 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1004 q540 q114
                      have q1008 := RankCircuits.Cash.L.negD _ _ 4 q1007 (RankCircuits.Cash.L.packD _ _ q1003)
                      have q1009 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1005 q1006) RankCircuits.Cash.Proof.Kind.eq q1008
                      have q1010 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 999999999⟩) (⟨0, 1, 999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q998) (@Eq.refl Bool true)
                      have q1011 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 999999999⟩) (⟨0, 1, 999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q539) rfl
                      let q1012 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999999⟩ q998
                      let q1013 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999999⟩ q539
                      have q1014 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1010 q1011 (@RankCircuits.Cash.Proof.aj ℝ q4 q1012 q1013)
                      have q1015 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 60 60 q26) rfl
                      have q1016 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q792 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1017 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 120 RankCircuits.Cash.Proof.eps))
                      have q1018 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q792 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q1019 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 120 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                      let q1020 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1019
                      have q1021 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1018 (@RankCircuits.Cash.Proof.azl ℝ q4 q1020)
                      have q1022 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q788 q1017 q1015 q1016 q1021
                      have q1023 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1019 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1024 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1018 q1023 q114
                      have q1025 := RankCircuits.Cash.L.negD _ _ 4 q1024 (RankCircuits.Cash.L.packD _ _ q1022)
                      have q1026 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q792) rfl
                      have q1027 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1019) rfl
                      let q1028 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1019
                      have q1029 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1026 q1027 (@RankCircuits.Cash.Proof.aj ℝ q4 q793 q1028)
                      have q1030 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1029 q1025
                      have q1031 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q793 q1028) RankCircuits.Cash.Proof.Kind.eq q1030
                      have q1032 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 58749999999⟩) (⟨1, 0, 58749999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q792) rfl
                      have q1033 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 58749999999⟩) (⟨0, 1, 117499999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1019) rfl
                      let q1034 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 58749999999⟩ q792
                      let q1035 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 117499999999⟩ q1019
                      have q1036 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1032 q1033 (@RankCircuits.Cash.Proof.aj ℝ q4 q1034 q1035)
                      have q1037 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1009 q1014) (RankCircuits.Cash.Proof.heqMul _ _ _ q1031 q1036) (@RankCircuits.Cash.Proof.left0 ℝ _ q1012 q1013 _ _ _
                        (@RankCircuits.Cash.Proof.right1 ℝ _ q1034 q1035 q1012 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1012 q1035) (@RankCircuits.Cash.Proof.aj ℝ _ q1034 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1013))
                      let q1039 := RankCircuits.Cash.Proof.node q240 (RankCircuits.Cash.Proof.node q257 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q755))
                      have q1040 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q755 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q1041 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q377 q1040 q114
                      have q1042 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1041 (@RankCircuits.Cash.Proof.azr ℝ q4 q240)
                      have q1043 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q751 q259 q223 q455 (@RankCircuits.Cash.Proof.ajs ℝ q4 q756 q378) q1042
                      have q1045 := fun (q1038 : RankCircuits.Cash.L.D q1039 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1043 (RankCircuits.Cash.L.refute _ _ q568) q1038
                      have q1046 := @RankCircuits.Cash.L.unpackD ℝ q4 q1039 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1045)
                      have q1047 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31249999⟩) (⟨1, 0, 31249999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q228) rfl
                      have q1048 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31249999⟩) (⟨0, 1, 31249999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q256) rfl
                      have q1049 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31249999⟩) (⟨0, 1, 31249999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q755) rfl
                      have q1050 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1048 q1049 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      let q1051 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 31249999⟩ q228
                      let q1052 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 31249999⟩ q256
                      let q1053 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 31249999⟩ q755
                      have q1054 := @RankCircuits.Cash.Proof.aj ℝ q4 q1051 (RankCircuits.Cash.Proof.node q1052 q1053)
                      have q1055 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1047 q1050 q1054
                      let q1056 := RankCircuits.Cash.Proof.node q1012 q1035
                      let q1057 := RankCircuits.Cash.Proof.node q1056 q1053
                      have q1058 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1056 q1053) (@RankCircuits.Cash.Proof.aj ℝ q4 q1052 q1057)
                      let q1059 := RankCircuits.Cash.Proof.node q1051 q1034
                      let q1060 := RankCircuits.Cash.Proof.node q1052 q1057
                      have q1061 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1034 q1051) q1058 (@RankCircuits.Cash.Proof.aj ℝ q4 q1059 q1060)
                      have q1062 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1059 q1060) q1013
                      have q1063 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1061 q1062
                      have q1064 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1037 (RankCircuits.Cash.Proof.heqMul _ _ _ q1046 q1055) q1063
                      let q1065 := RankCircuits.Cash.Proof.node q972 q1052
                      have q1066 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q972 q1052) (@RankCircuits.Cash.Proof.aj ℝ q4 q952 q1065)
                      let q1067 := RankCircuits.Cash.Proof.node q952 q1065
                      have q1068 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1066 (@RankCircuits.Cash.Proof.aj ℝ q4 q1067 q1057)
                      let q1069 := RankCircuits.Cash.Proof.node q1067 q1057
                      have q1070 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1068 (@RankCircuits.Cash.Proof.aj ℝ q4 q1069 q973)
                      let q1071 := RankCircuits.Cash.Proof.node q984 q1034
                      have q1072 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q984 q1034) (@RankCircuits.Cash.Proof.aj ℝ q4 q951 q1071)
                      let q1073 := RankCircuits.Cash.Proof.node q951 q1071
                      have q1074 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1072 (@RankCircuits.Cash.Proof.aj ℝ q4 q1051 q1073)
                      let q1075 := RankCircuits.Cash.Proof.node q1051 q1073
                      let q1076 := RankCircuits.Cash.Proof.node q1069 q973
                      have q1077 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1074 q1070 (@RankCircuits.Cash.Proof.aj ℝ q4 q1075 q1076)
                      have q1078 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1075 q1076) (RankCircuits.Cash.Proof.node q1013 q985)
                      have q1079 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1077 (@RankCircuits.Cash.Proof.ajs ℝ q4 q985 q1013) q1078
                      have q1080 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q995 q1064 q1079
                      let q1081 := RankCircuits.Cash.Proof.node q909 (RankCircuits.Cash.Proof.leaf ⟨31, 0, 58749999999⟩ q541)
                      let q1082 := RankCircuits.Cash.Proof.node q1081 q1069
                      have q1083 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1081 q1069) (@RankCircuits.Cash.Proof.aj ℝ q4 q1082 q973)
                      let q1084 := RankCircuits.Cash.Proof.node q1082 q973
                      have q1085 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1083 (@RankCircuits.Cash.Proof.aj ℝ q4 q1075 q1084)
                      let q1086 := RankCircuits.Cash.Proof.node q1013 q910
                      have q1087 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q910 q1013) (@RankCircuits.Cash.Proof.aj ℝ q4 q1086 q985)
                      let q1088 := RankCircuits.Cash.Proof.leaf ⟨0, 31, 117499999999⟩ q603
                      let q1089 := RankCircuits.Cash.Proof.node q1086 q985
                      have q1090 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1087 (@RankCircuits.Cash.Proof.aj ℝ q4 q1088 q1089)
                      let q1091 := RankCircuits.Cash.Proof.node q1088 q1089
                      have q1092 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1075 q1084) q1091
                      have q1093 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1085 q1090 q1092
                      have q1094 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q927 q1080 q1093
                      have q1095 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q472
                      have q1096 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q830 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1097 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q830 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q1098 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q472) 1 RankCircuits.Cash.Proof.eps
                      have q1099 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1098)
                      have q1100 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1097 q1099
                      have q1101 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q826 q1095 q469 q1096 q1100
                      have q1102 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1098 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1103 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q830) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1098) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q830) (RankCircuits.Cash.Proof.leaf
                        ⟨0, 1, 0⟩ q1098) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1097 q1102 q114
                      have q1104 := RankCircuits.Cash.L.negD _ _ 4 q1103 (RankCircuits.Cash.L.packD _ _ q1101)
                      have q1105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q830) rfl
                      have q1106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1098) (@Eq.refl Bool true)
                      let q1107 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1098
                      have q1108 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1105 q1106 (@RankCircuits.Cash.Proof.aj ℝ q4 q831 q1107)
                      have q1109 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1108 q1104
                      have q1110 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q831 q1107) RankCircuits.Cash.Proof.Kind.eq q1109
                      have q1111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 249999999⟩) (⟨0, 1, 249999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q830) rfl
                      have q1112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 249999999⟩) (⟨1, 0, 499999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1098) rfl
                      let q1113 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 249999999⟩ q830
                      let q1114 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999⟩ q1098
                      have q1115 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1111 q1112 (@RankCircuits.Cash.Proof.aj ℝ q4 q1113 q1114)
                      let q1116 := RankCircuits.Cash.Proof.node q1082 q1113
                      let q1117 := RankCircuits.Cash.Proof.node q1114 q973
                      have q1118 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1082 q1113) (@RankCircuits.Cash.Proof.ajs ℝ q4 q973 q1114) (@RankCircuits.Cash.Proof.aj ℝ q4 q1116 q1117)
                      let q1119 := RankCircuits.Cash.Proof.node q1116 q1117
                      have q1120 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1118 (@RankCircuits.Cash.Proof.aj ℝ q4 q1075 q1119)
                      have q1121 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1075 q1119) q1091
                      have q1122 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1120 q1121
                      have q1123 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1094 (RankCircuits.Cash.Proof.heqMul _ _ _ q1110 q1115) q1122
                      let q1124 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 48 RankCircuits.Cash.Proof.eps)
                      have q1125 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1124
                      let q1126 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 96 RankCircuits.Cash.Proof.eps)
                      have q1127 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1126
                      let q1128 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1124) 1 RankCircuits.Cash.Proof.eps
                      have q1129 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1128 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1130 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1128 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q1131 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1126) 1 RankCircuits.Cash.Proof.eps
                      let q1132 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1131
                      have q1133 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1130 (@RankCircuits.Cash.Proof.azr ℝ q4 q1132)
                      have q1134 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1125 q1127 q502 q1129 q1133
                      have q1135 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1134)
                      have q1136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 1953124⟩) (⟨2, 0, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1131) (@Eq.refl Bool true)
                      have q1137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 1953124⟩) (⟨0, 4, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1128) (@Eq.refl Bool true)
                      let q1138 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 1953124⟩ q1131
                      let q1139 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 1953124⟩ q1128
                      have q1140 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1136 q1137 (@RankCircuits.Cash.Proof.aj ℝ q4 q1138 q1139)
                      have q1141 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 2 RankCircuits.Cash.Proof.eps))
                      have q1142 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q256 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1143 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q256 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q1144 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 2 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                      let q1145 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1144
                      have q1146 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1143 (@RankCircuits.Cash.Proof.azl ℝ q4 q1145)
                      have q1147 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q259 q1141 q490 q1142 q1146
                      have q1148 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1144 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1149 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1143 q1148 q114
                      have q1150 := RankCircuits.Cash.L.negD _ _ 4 q1149 (RankCircuits.Cash.L.packD _ _ q1147)
                      have q1151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q256) rfl
                      have q1152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1144) rfl
                      have q1153 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1151 q1152 (@RankCircuits.Cash.Proof.aj ℝ _ q378 _)
                      have q1154 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1153 q1150
                      have q1155 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q378 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1144)) RankCircuits.Cash.Proof.Kind.eq q1154
                      have q1156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 1953124⟩) (⟨0, 128, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q256) rfl
                      have q1157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 128, 1953124⟩) (⟨64, 0, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1144) rfl
                      have q1158 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1156 q1157 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q1159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q26) rfl
                      have q1160 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q599 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q1161 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 6 RankCircuits.Cash.Proof.eps)
                      have q1162 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1161
                      have q1163 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q599 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q1164 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1161) 1 RankCircuits.Cash.Proof.eps
                      let q1165 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1164
                      have q1166 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1163 (@RankCircuits.Cash.Proof.azl ℝ q4 q1165)
                      have q1167 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q606 q1162 q1159 q1160 q1166
                      have q1168 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1169 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1163 q1168 q114
                      have q1170 := RankCircuits.Cash.L.negD _ _ 4 q1169 (RankCircuits.Cash.L.packD _ _ q1167)
                      have q1171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q599) rfl
                      have q1172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1164) rfl
                      let q1173 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1164
                      have q1174 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1171 q1172 (@RankCircuits.Cash.Proof.aj ℝ q4 q600 q1173)
                      have q1175 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1174 q1170
                      have q1176 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q600 q1173) RankCircuits.Cash.Proof.Kind.eq q1175
                      have q1177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3671874999⟩) (⟨1, 0, 3671874999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q599) rfl
                      have q1178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 3671874999⟩) (⟨0, 1, 7343749999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1164) rfl
                      let q1179 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3671874999⟩ q599
                      let q1180 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7343749999⟩ q1164
                      have q1181 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1177 q1178 (@RankCircuits.Cash.Proof.aj ℝ q4 q1179 q1180)
                      have q1182 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1155 q1158) (RankCircuits.Cash.Proof.heqMul _ _ _ q1176 q1181) (@RankCircuits.Cash.Proof.right1 ℝ _ q1179 q1180 _ _ _
                        (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q1180 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1180) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q1179 _))
                      have q1183 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1098 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1184 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1098 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1185 := @RankCircuits.Cash.Proof.left1 ℝ _ q1005 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1098) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1098) RankCircuits.Cash.Proof.z q1005 q1184
                        (@RankCircuits.Cash.Proof.azr ℝ q4 q1005)
                      have q1186 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1095 (RankCircuits.Cash.L.linkGiven _ _ _ q519 q997) q474 q1183 q1185
                      have q1187 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1186)
                      have q1188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999⟩) (⟨1, 0, 999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q998) rfl
                      have q1189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 999999999⟩) (⟨0, 1, 499999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1098) rfl
                      let q1190 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999⟩ q998
                      let q1191 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 499999999⟩ q1098
                      have q1192 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1188 q1189 (@RankCircuits.Cash.Proof.aj ℝ q4 q1190 q1191)
                      have q1193 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1182 (RankCircuits.Cash.Proof.heqMul _ _ _ q1187 q1192) (@RankCircuits.Cash.Proof.left1 ℝ _ q1179 _ _ _ _
                        (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1190 q1191 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1190) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1191) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                        (@RankCircuits.Cash.Proof.aj ℝ _ q1179 _))
                      let q1194 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨64, 0, 1953124⟩ q1144) q1180
                      let q1195 := RankCircuits.Cash.Proof.node q1194 q1191
                      let q1196 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 128, 1953124⟩ q256) q1190
                      let q1197 := RankCircuits.Cash.Proof.node q1138 q1195
                      have q1198 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1138 q1195) (@RankCircuits.Cash.Proof.aj ℝ q4 q1196 q1197)
                      let q1199 := RankCircuits.Cash.Proof.node q1196 q1197
                      have q1200 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1198 (@RankCircuits.Cash.Proof.aj ℝ q4 q1179 q1199)
                      have q1201 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1179 q1199) q1139
                      have q1202 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1200 q1201
                      have q1203 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1135 q1140) q1193 q1202
                      have q1204 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q957 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1205 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q957 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1206 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q712)
                      have q1207 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1205 q1206
                      have q1208 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q954 q711 q314 q1204 q1207
                      have q1209 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1208)
                      have q1210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 624⟩) (⟨128, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q712) rfl
                      have q1211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128, 0, 624⟩) (⟨0, 256, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q957) rfl
                      let q1212 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 624⟩ q712
                      let q1213 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 624⟩ q957
                      have q1214 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1210 q1211 (@RankCircuits.Cash.Proof.aj ℝ q4 q1212 q1213)
                      let q1216 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 14 RankCircuits.Cash.Proof.eps)
                      let q1217 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1216) 1 RankCircuits.Cash.Proof.eps
                      let q1218 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1217
                      let q1219 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q542 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q806)) q1218
                      have q1220 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1216
                      have q1221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 14 1 q26) rfl
                      have q1222 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1217 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q1223 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q806
                      have q1224 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q609 (@RankCircuits.Cash.Proof.azl ℝ q4 q1223)
                      have q1225 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1224 q1222 (@RankCircuits.Cash.Proof.azr ℝ q4 q1223)
                      have q1226 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1220 q536 q805 q1221 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1218 q542) q1225
                      have q1229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 7 7 q26) rfl
                      let q1231 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 7 RankCircuits.Cash.Proof.eps)
                      have q1232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 1 q26) rfl
                      have q1235 := fun (q1233 : RankCircuits.Cash.L.D q1161 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1159 _ _ _ (RankCircuits.Cash.L.refute _ _ q620) (RankCircuits.Cash.L.refute _ _ q620) q1233 rfl
                      have q1237 := fun (q1230 : RankCircuits.Cash.L.D q1231 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1232 _ 1 _ (RankCircuits.Cash.L.refute _ _ q1235) (RankCircuits.Cash.L.packD _ _ q522) q1230 rfl
                      have q1239 := fun (q1228 : RankCircuits.Cash.L.D q1216 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1229 _ _ _ (RankCircuits.Cash.L.refute _ _ q1237) (RankCircuits.Cash.L.refute _ _ q1237) q1228 rfl
                      have q1241 := fun (q1227 : RankCircuits.Cash.L.D q804 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1221 _ 1 _ (RankCircuits.Cash.L.refute _ _ q1239) (RankCircuits.Cash.L.packD _ _ q522) q1227 rfl
                      have q1242 := @RankCircuits.Cash.L.weaken ℝ _ q804 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1241)
                      have q1243 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1217 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1244 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q541 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1245 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q806 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q1246 := @RankCircuits.Cash.Proof.both ℝ _ q542 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q806) q601 q1223 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1244 q1245 q114
                      have q1247 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1246 q1243 q114
                      have q1249 := fun (q1215 : RankCircuits.Cash.L.D q1219 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1226 q1242 (RankCircuits.Cash.L.negD _ _ _ q1247 q1215)
                      have q1250 := @RankCircuits.Cash.L.unpackD ℝ q4 q1219 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1249)
                      have q1251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 14687499999⟩) (⟨1, 0, 14687499999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1217) rfl
                      have q1252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 14687499999⟩) (⟨1, 0, 14687499999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) rfl
                      have q1253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 14687499999⟩) (⟨0, 1, 14687499999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q806) rfl
                      let q1254 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 14687499999⟩ q541
                      let q1255 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 14687499999⟩ q806
                      have q1256 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1252 q1253 (@RankCircuits.Cash.Proof.aj ℝ q4 q1254 q1255)
                      let q1257 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 14687499999⟩ q1217
                      have q1258 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1254 q1255) q1257
                      have q1259 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1256 q1251 q1258
                      let q1260 := RankCircuits.Cash.Proof.node q1213 q1255
                      have q1261 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1213 q1255) (@RankCircuits.Cash.Proof.aj ℝ q4 q1254 q1260)
                      let q1262 := RankCircuits.Cash.Proof.node q1254 q1260
                      have q1263 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1261 (@RankCircuits.Cash.Proof.aj ℝ q4 q1212 q1262)
                      have q1264 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1212 q1262) q1257
                      have q1265 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1263 q1264
                      have q1266 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1209 q1214) (RankCircuits.Cash.Proof.heqMul _ _ _ q1250 q1259) q1265
                      let q1268 := RankCircuits.Cash.Proof.pre q2 10 RankCircuits.Cash.Proof.eps
                      let q1269 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1268
                      let q1270 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1269) 1 RankCircuits.Cash.Proof.eps
                      let q1271 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1270
                      let q1272 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 480 RankCircuits.Cash.Proof.eps)
                      let q1273 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1272) 1 RankCircuits.Cash.Proof.eps
                      have q1274 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1272
                      have q1275 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1269
                      have q1277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q26) rfl
                      let q1279 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 5 RankCircuits.Cash.Proof.eps)
                      have q1280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q26) rfl
                      let q1282 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 4 RankCircuits.Cash.Proof.eps)
                      have q1283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q26) rfl
                      have q1285 := fun (q1281 : RankCircuits.Cash.L.D q1282 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1283 _ _ _ (RankCircuits.Cash.L.refute _ _ q618) (RankCircuits.Cash.L.refute _ _ q618) q1281 rfl
                      have q1287 := fun (q1278 : RankCircuits.Cash.L.D q1279 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1280 _ 1 _ (RankCircuits.Cash.L.refute _ _ q1285) (RankCircuits.Cash.L.packD _ _ q522) q1278 rfl
                      have q1289 := fun (q1276 : RankCircuits.Cash.L.D q1269 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1277 _ _ _ (RankCircuits.Cash.L.refute _ _ q1287) (RankCircuits.Cash.L.refute _ _ q1287) q1276 rfl
                      have q1290 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2)
                      have q1291 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1290 q616
                      have q1292 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1291 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q607
                      have q1293 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1292 q1159
                      have q1294 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1293 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q1232
                      have q1295 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1294 q1229
                      have q1296 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1295 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q1221
                      have q1297 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1296 q803
                      have q1298 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1297 q786
                      have q1299 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1298 q1015
                      have q1300 := RankCircuits.Cash.Proof.preB q2 _ _ _ 120 120 q26
                      have q1301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1300 rfl
                      have q1302 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1299 q1301
                      have q1303 := RankCircuits.Cash.Proof.preB q2 _ _ _ 240 240 q26
                      have q1304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1303 rfl
                      have q1305 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1302 q1304
                      have q1306 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1291 q1283
                      have q1307 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1306 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q1280
                      have q1308 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1307 q1277
                      have q1309 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1268 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1310 := RankCircuits.Cash.Proof.normNeg _ _ _ q1308 q1309
                      have q1311 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1305 q1310 (@RankCircuits.Cash.Proof.aj ℝ _ q1272 _)
                      have q1313 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1268 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q1314 := @RankCircuits.Cash.Proof.left1 ℝ _ q1272 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1268) q1269 RankCircuits.Cash.Proof.z q1272 q1313 (@RankCircuits.Cash.Proof.azr ℝ q4 q1272)
                      have q1315 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1270 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q1316 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1273
                      have q1317 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1315 (@RankCircuits.Cash.Proof.azl ℝ q4 q1316)
                      have q1318 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1270 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1319 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1273 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q1320 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1318 q1319 q114
                      have q1325 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 469999999999⟩) rfl
                      have q1326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 469999999999⟩) (⟨0, 1, 469999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1270) rfl
                      have q1327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 469999999999⟩) (⟨1, 0, 469999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1273) rfl
                      have q1328 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1326 q1327 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      let q1330 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 469999999999⟩ q1270
                      let q1331 := RankCircuits.Cash.Proof.node q1260 q1330
                      have q1332 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1260 q1330) (@RankCircuits.Cash.Proof.aj ℝ q4 q1254 q1331)
                      let q1333 := RankCircuits.Cash.Proof.node q1254 q1331
                      have q1334 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1332 (@RankCircuits.Cash.Proof.aj ℝ q4 q1212 q1333)
                      let q1335 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 469999999999⟩ q1273
                      have q1336 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1212 q1333) (RankCircuits.Cash.Proof.node q1335 q1257)
                      have q1337 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1334 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1257 q1335) q1336
                      let q1340 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1282) 1 RankCircuits.Cash.Proof.eps
                      let q1341 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1340
                      let q1342 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1279) 1 RankCircuits.Cash.Proof.eps
                      let q1343 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q542 q1341) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1342)
                      have q1344 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1282
                      have q1345 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1279
                      have q1346 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1340 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q1347 := @RankCircuits.Cash.Proof.both ℝ _ q601 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1340) q542 q1341 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q609 q1346 q114
                      have q1348 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1342)
                      have q1349 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1347 q1348
                      have q1350 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1344 q536 q1345 q1280 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1341 q542) q1349
                      have q1351 := @RankCircuits.Cash.L.weaken ℝ _ q1279 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1287)
                      have q1352 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1342 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q1353 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1340 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1354 := @RankCircuits.Cash.Proof.both ℝ _ q542 q1341 q601 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1340) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1244 q1353 q114
                      have q1355 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1354 q1352 q114
                      have q1357 := fun (q1339 : RankCircuits.Cash.L.D q1343 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1350 q1351 (RankCircuits.Cash.L.negD _ _ _ q1355 q1339)
                      have q1358 := @RankCircuits.Cash.L.unpackD ℝ q4 q1343 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1357)
                      have q1359 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 234999999999⟩) (⟨1, 0, 234999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1342) (@Eq.refl Bool true)
                      have q1360 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 234999999999⟩) (⟨0, 1, 234999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) rfl
                      have q1361 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 234999999999⟩) (⟨0, 1, 234999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1340) (@Eq.refl Bool true)
                      let q1362 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 234999999999⟩ q541
                      let q1363 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 234999999999⟩ q1340
                      have q1364 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1360 q1361 (@RankCircuits.Cash.Proof.aj ℝ q4 q1362 q1363)
                      let q1365 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 234999999999⟩ q1342
                      have q1366 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1362 q1363) q1365
                      have q1367 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1364 q1359 q1366
                      have q1368 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q292
                      have q1369 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q289
                      let q1370 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q292) 1 RankCircuits.Cash.Proof.eps
                      have q1371 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1370 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1372 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1370 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q1373 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q289) 1 RankCircuits.Cash.Proof.eps
                      have q1374 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1373)
                      have q1375 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1372 q1374
                      have q1376 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1368 q1369 q290 q1371 q1375
                      have q1377 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1373 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1378 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1370) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1373) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1370) (RankCircuits.Cash.Proof.leaf
                        ⟨0, 1, 0⟩ q1373) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1372 q1377 q114
                      have q1379 := RankCircuits.Cash.L.negD _ _ 4 q1378 (RankCircuits.Cash.L.packD _ _ q1376)
                      have q1380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1370) (@Eq.refl Bool true)
                      have q1381 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1373) (@Eq.refl Bool true)
                      let q1382 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1370
                      let q1383 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1373
                      have q1384 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1380 q1381 (@RankCircuits.Cash.Proof.aj ℝ q4 q1382 q1383)
                      have q1385 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1384 q1379
                      have q1386 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1382 q1383) RankCircuits.Cash.Proof.Kind.eq q1385
                      have q1387 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 624⟩) (⟨0, 8, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1370) rfl
                      have q1388 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 624⟩) (⟨4, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1373) rfl
                      let q1389 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 624⟩ q1370
                      let q1390 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 624⟩ q1373
                      have q1391 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1387 q1388 (@RankCircuits.Cash.Proof.aj ℝ q4 q1389 q1390)
                      have q1392 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1358 q1367) (RankCircuits.Cash.Proof.heqMul _ _ _ q1386 q1391) (@RankCircuits.Cash.Proof.both ℝ _ _ q1365 q1389 q1390 _ _ _
                        (@RankCircuits.Cash.Proof.left1 ℝ _ q1362 q1363 q1389 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1363 q1389) (@RankCircuits.Cash.Proof.aj ℝ _ q1362 _)) (@RankCircuits.Cash.Proof.ajs ℝ _ q1365 q1390)
                        (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have q1393 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q541 (⟨1, 0, 14687499999⟩) (⟨0, 1, 234999999999⟩) (⟨3, 0, 46999999999⟩) rfl
                      let q1394 := RankCircuits.Cash.Proof.node q1363 q1389
                      let q1395 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 46999999999⟩ q541
                      let q1396 := RankCircuits.Cash.Proof.node q1331 q1394
                      have q1397 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1393 (@RankCircuits.Cash.Proof.aj ℝ q4 q1331 q1394) (@RankCircuits.Cash.Proof.aj ℝ q4 q1395 q1396)
                      let q1398 := RankCircuits.Cash.Proof.node q1395 q1396
                      have q1399 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1397 (@RankCircuits.Cash.Proof.aj ℝ q4 q1212 q1398)
                      let q1400 := RankCircuits.Cash.Proof.node q1257 q1390
                      have q1401 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1257 q1390) (@RankCircuits.Cash.Proof.aj ℝ q4 q1400 q1365)
                      let q1402 := RankCircuits.Cash.Proof.node q1400 q1365
                      have q1403 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1401 (@RankCircuits.Cash.Proof.aj ℝ q4 q1335 q1402)
                      have q1404 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1212 q1398) (RankCircuits.Cash.Proof.node q1335 q1402)
                      have q1405 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1399 q1403 q1404
                      let q1407 := RankCircuits.Cash.Proof.node q1395 q1196
                      let q1408 := RankCircuits.Cash.Proof.node q1197 q1396
                      have q1409 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1196 q1395) (@RankCircuits.Cash.Proof.aj ℝ q4 q1197 q1396) (@RankCircuits.Cash.Proof.aj ℝ q4 q1407 q1408)
                      let q1410 := RankCircuits.Cash.Proof.node q1179 q1212
                      let q1411 := RankCircuits.Cash.Proof.node q1407 q1408
                      have q1412 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1179 q1212) q1409 (@RankCircuits.Cash.Proof.aj ℝ q4 q1410 q1411)
                      let q1413 := RankCircuits.Cash.Proof.node q1139 q1335
                      have q1414 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1139 q1335) (@RankCircuits.Cash.Proof.aj ℝ q4 q1413 q1402)
                      have q1415 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1410 q1411) (RankCircuits.Cash.Proof.node q1413 q1402)
                      have q1416 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1412 q1414 q1415
                      let q1418 := RankCircuits.Cash.Proof.node q951 q1212
                      have q1419 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q951 q1212) (@RankCircuits.Cash.Proof.aj ℝ q4 q1179 q1418)
                      let q1420 := RankCircuits.Cash.Proof.node q1179 q1418
                      have q1421 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1419 (@RankCircuits.Cash.Proof.aj ℝ q4 q1420 q1071)
                      have q1422 := @RankCircuits.Cash.Proof.aj ℝ q4 q1051 (RankCircuits.Cash.Proof.node q1420 q1071)
                      have q1423 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1421 q1422
                      have q1424 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q256 (⟨0, 1, 31249999⟩) (⟨0, 128, 1953124⟩) (⟨0, 2049, 31249999⟩) rfl
                      let q1425 := RankCircuits.Cash.Proof.leaf ⟨0, 2049, 31249999⟩ q256
                      have q1426 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1424 (@RankCircuits.Cash.Proof.aj ℝ q4 q972 q1425)
                      let q1427 := RankCircuits.Cash.Proof.node q972 q1425
                      have q1428 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1426 (@RankCircuits.Cash.Proof.aj ℝ q4 q952 q1427)
                      have q1429 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q998 (⟨0, 1, 999999999⟩) (⟨1, 0, 999999999⟩) rfl
                      have q1430 := @RankCircuits.Cash.Proof.left0 ℝ _ q1012 q1035 q1190 RankCircuits.Cash.Proof.z q1035 q1429 (@RankCircuits.Cash.Proof.azl ℝ q4 q1035)
                      let q1431 := RankCircuits.Cash.Proof.node q1035 q1053
                      have q1432 := @RankCircuits.Cash.Proof.left0 ℝ _ q1056 q1053 q1190 q1035 q1431 q1430 (@RankCircuits.Cash.Proof.aj ℝ q4 q1035 q1053)
                      let q1433 := RankCircuits.Cash.Proof.node q952 q1427
                      have q1434 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1428 q1432 (@RankCircuits.Cash.Proof.aj ℝ q4 q1433 q1431)
                      have q1435 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q541 (⟨31, 0, 58749999999⟩) (⟨3, 0, 46999999999⟩) (⟨139, 0, 234999999999⟩) rfl
                      let q1436 := RankCircuits.Cash.Proof.leaf ⟨139, 0, 234999999999⟩ q541
                      have q1437 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1435 (@RankCircuits.Cash.Proof.aj ℝ q4 q909 q1436)
                      let q1438 := RankCircuits.Cash.Proof.node q909 q1436
                      let q1439 := RankCircuits.Cash.Proof.node q1433 q1431
                      have q1440 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1437 q1434 (@RankCircuits.Cash.Proof.aj ℝ q4 q1438 q1439)
                      have q1441 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1438 q1439) q1113
                      have q1442 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1440 q1441
                      have q1443 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q957 (⟨256, 0, 624⟩) (⟨0, 256, 624⟩) rfl
                      have q1444 := @RankCircuits.Cash.Proof.right0 ℝ _ q1213 q1255 q973 RankCircuits.Cash.Proof.z q1255 q1443 (@RankCircuits.Cash.Proof.azl ℝ q4 q1255)
                      let q1445 := RankCircuits.Cash.Proof.node q1255 q1330
                      have q1446 := @RankCircuits.Cash.Proof.right0 ℝ _ q1260 q1330 q973 q1255 q1445 q1444 (@RankCircuits.Cash.Proof.aj ℝ q4 q1255 q1330)
                      have q1447 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1446 (@RankCircuits.Cash.Proof.aj ℝ q4 q1445 q1394)
                      have q1448 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1098 (⟨1, 0, 499999999⟩) (⟨0, 1, 499999999⟩) rfl
                      have q1449 := @RankCircuits.Cash.Proof.right1 ℝ _ q1194 q1191 q1114 RankCircuits.Cash.Proof.z q1194 q1448 (@RankCircuits.Cash.Proof.azr ℝ q4 q1194)
                      let q1450 := RankCircuits.Cash.Proof.node q1138 q1194
                      have q1451 := @RankCircuits.Cash.Proof.right1 ℝ _ q1138 q1195 q1114 q1194 q1450 q1449 (@RankCircuits.Cash.Proof.aj ℝ q4 q1138 q1194)
                      have q1452 := @RankCircuits.Cash.Proof.aj ℝ q4 q1450 (RankCircuits.Cash.Proof.node q1445 q1394)
                      have q1453 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1451 q1447 q1452
                      have q1454 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1442 q1453 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q1455 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1423 q1454 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      let q1456 := RankCircuits.Cash.Proof.node q910 q1365
                      have q1457 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q910 q1365) (@RankCircuits.Cash.Proof.aj ℝ q4 q1013 q1456)
                      let q1458 := RankCircuits.Cash.Proof.node q1013 q1456
                      have q1459 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1457 (@RankCircuits.Cash.Proof.aj ℝ q4 q1458 q985)
                      let q1460 := RankCircuits.Cash.Proof.node q1458 q985
                      have q1461 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1459 (@RankCircuits.Cash.Proof.aj ℝ q4 q1400 q1460)
                      let q1462 := RankCircuits.Cash.Proof.node q1088 q1139
                      have q1463 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1088 q1139) (@RankCircuits.Cash.Proof.aj ℝ q4 q1462 q1335)
                      have q1464 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1462 q1335) (RankCircuits.Cash.Proof.node q1400 q1460)
                      have q1465 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1463 q1461 q1464
                      have q1466 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1455 q1465 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q1468 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q228 (⟨0, 1, 31249999⟩) (⟨1, 0, 31249999⟩) rfl
                      have q1469 := @RankCircuits.Cash.Proof.left0 ℝ _ q247 q881 q1051 RankCircuits.Cash.Proof.z q881 q1468 (@RankCircuits.Cash.Proof.azl ℝ q4 q881)
                      have q1470 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q752 (⟨0, 1, 15624999⟩) (⟨1, 0, 15624999⟩) rfl
                      have q1471 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q792 (⟨0, 1, 58749999999⟩) (⟨1, 0, 58749999999⟩) rfl
                      have q1472 := @RankCircuits.Cash.Proof.left1 ℝ _ q784 q799 q1034 RankCircuits.Cash.Proof.z q784 q1471 (@RankCircuits.Cash.Proof.azr ℝ q4 q784)
                      let q1473 := RankCircuits.Cash.Proof.node q784 q846
                      have q1474 := @RankCircuits.Cash.Proof.left0 ℝ _ q819 q846 q1034 q784 q1473 q1472 (@RankCircuits.Cash.Proof.aj ℝ q4 q784 q846)
                      have q1475 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1470 q1474 (@RankCircuits.Cash.Proof.azl ℝ q4 q1473)
                      have q1476 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q599 (⟨0, 1, 3671874999⟩) (⟨1, 0, 3671874999⟩) rfl
                      have q1477 := @RankCircuits.Cash.Proof.left1 ℝ _ q591 q628 q1179 RankCircuits.Cash.Proof.z q591 q1476 (@RankCircuits.Cash.Proof.azr ℝ q4 q591)
                      have q1478 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q712 (⟨0, 128, 624⟩) (⟨128, 0, 624⟩) rfl
                      have q1479 := @RankCircuits.Cash.Proof.right1 ℝ _ q951 q1212 q720 RankCircuits.Cash.Proof.z q951 q1478 (@RankCircuits.Cash.Proof.azr ℝ q4 q951)
                      let q1480 := RankCircuits.Cash.Proof.node q591 q951
                      have q1481 := @RankCircuits.Cash.Proof.both ℝ _ q733 q720 q1179 q1418 q591 q951 q1480 q1477 q1479 (@RankCircuits.Cash.Proof.aj ℝ q4 q591 q951)
                      have q1482 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1481 q1475 (@RankCircuits.Cash.Proof.aj ℝ q4 q1480 q1473)
                      have q1483 := @RankCircuits.Cash.Proof.aj ℝ q4 q881 (RankCircuits.Cash.Proof.node q1480 q1473)
                      have q1484 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1469 q1482 q1483
                      have q1485 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q755 (⟨1, 0, 31249999⟩) (⟨0, 1, 31249999⟩) rfl
                      have q1486 := @RankCircuits.Cash.Proof.right1 ℝ _ q1035 q1053 q772 RankCircuits.Cash.Proof.z q1035 q1485 (@RankCircuits.Cash.Proof.azr ℝ q4 q1035)
                      have q1487 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q8 (⟨0, 16, 124⟩) (⟨0, 512, 624⟩) (⟨0, 592, 624⟩) rfl
                      have q1488 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q256 (⟨3109, 0, 31249999⟩) (⟨0, 2049, 31249999⟩) (⟨53, 0, 1562499⟩) rfl
                      have q1489 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1487 q1488 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      let q1490 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 592, 624⟩ q8) (RankCircuits.Cash.Proof.leaf ⟨53, 0, 1562499⟩ q256)
                      have q1491 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1489 (@RankCircuits.Cash.Proof.aj ℝ q4 q952 q1490)
                      let q1492 := RankCircuits.Cash.Proof.node q952 q1490
                      have q1493 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1491 q1486 (@RankCircuits.Cash.Proof.aj ℝ q4 q1492 q1035)
                      have q1494 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q541 (⟨1, 0, 3671874999⟩) (⟨139, 0, 234999999999⟩) (⟨203, 0, 234999999999⟩) rfl
                      let q1495 := RankCircuits.Cash.Proof.leaf ⟨203, 0, 234999999999⟩ q541
                      have q1496 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1494 (@RankCircuits.Cash.Proof.aj ℝ q4 q909 q1495)
                      have q1497 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q909 q1495) (RankCircuits.Cash.Proof.node q1492 q1035)
                      have q1498 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1496 q1493 q1497
                      have q1499 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q830 (⟨1, 0, 249999999⟩) (⟨0, 1, 249999999⟩) rfl
                      have q1500 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1498 q1499 (@RankCircuits.Cash.Proof.azr ℝ _ _)
                      have q1501 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q806 (⟨1, 0, 14687499999⟩) (⟨0, 1, 14687499999⟩) rfl
                      have q1502 := @RankCircuits.Cash.Proof.right0 ℝ _ q1255 q1330 q815 RankCircuits.Cash.Proof.z q1330 q1501 (@RankCircuits.Cash.Proof.azl ℝ q4 q1330)
                      have q1503 := @RankCircuits.Cash.Proof.right0 ℝ _ q1445 q1394 q815 q1330 (RankCircuits.Cash.Proof.node q1330 q1394) q1502 (@RankCircuits.Cash.Proof.aj ℝ q4 q1330 q1394)
                      have q1504 := @RankCircuits.Cash.Proof.aj ℝ q4 q1450 (RankCircuits.Cash.Proof.node q1330 q1394)
                      have q1505 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1503 q1504
                      have q1506 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1500 q1505 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q1507 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1484 q1506 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q1508 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q603 (⟨1, 0, 3671874999⟩) (⟨0, 31, 117499999999⟩) (⟨1, 0, 117499999999⟩) rfl
                      let q1509 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 117499999999⟩ q603
                      let q1510 := RankCircuits.Cash.Proof.node q683 q1139
                      have q1511 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1508 (@RankCircuits.Cash.Proof.aj ℝ q4 q683 q1139) (@RankCircuits.Cash.Proof.aj ℝ q4 q1509 q1510)
                      let q1512 := RankCircuits.Cash.Proof.node q1335 q707
                      have q1513 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q707 q1335) (@RankCircuits.Cash.Proof.aj ℝ q4 q1512 q887)
                      let q1514 := RankCircuits.Cash.Proof.node q1509 q1510
                      let q1515 := RankCircuits.Cash.Proof.node q1512 q887
                      have q1516 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1511 q1513 (@RankCircuits.Cash.Proof.aj ℝ q4 q1514 q1515)
                      let q1517 := RankCircuits.Cash.Proof.node q708 q1257
                      have q1518 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q708 q1257) (@RankCircuits.Cash.Proof.aj ℝ q4 q1517 q1390)
                      let q1519 := RankCircuits.Cash.Proof.node q248 q985
                      have q1520 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q248 q985) (@RankCircuits.Cash.Proof.aj ℝ q4 q1458 q1519)
                      let q1521 := RankCircuits.Cash.Proof.node q1517 q1390
                      let q1522 := RankCircuits.Cash.Proof.node q1458 q1519
                      have q1523 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1518 q1520 (@RankCircuits.Cash.Proof.aj ℝ q4 q1521 q1522)
                      have q1524 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1514 q1515) (RankCircuits.Cash.Proof.node q1521 q1522)
                      have q1525 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1516 q1523 q1524
                      have q1526 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1507 q1525 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q1528 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q603 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1529 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q603 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1530 := @RankCircuits.Cash.Proof.left1 ℝ _ q1341 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q603) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q603) RankCircuits.Cash.Proof.z q1341 q1529
                        (@RankCircuits.Cash.Proof.azr ℝ q4 q1341)
                      have q1531 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q605 q1344 q1283 q1528 q1530
                      have q1532 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1531)
                      have q1533 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 234999999999⟩) (⟨1, 0, 234999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1340) rfl
                      have q1534 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 234999999999⟩) (⟨0, 1, 117499999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q603) rfl
                      let q1535 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 234999999999⟩ q1340
                      let q1536 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 117499999999⟩ q603
                      have q1537 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1533 q1534 (@RankCircuits.Cash.Proof.aj ℝ q4 q1535 q1536)
                      have q1538 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q274
                      have q1539 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q270
                      let q1540 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q274) 1 RankCircuits.Cash.Proof.eps
                      have q1541 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1540 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1542 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1540 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q1543 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q270) 1 RankCircuits.Cash.Proof.eps
                      have q1544 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1543)
                      have q1545 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1542 q1544
                      have q1546 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1538 q1539 q272 q1541 q1545
                      have q1547 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1543 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1548 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1540) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1543) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1540) (RankCircuits.Cash.Proof.leaf
                        ⟨0, 1, 0⟩ q1543) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1542 q1547 q114
                      have q1549 := RankCircuits.Cash.L.negD _ _ 4 q1548 (RankCircuits.Cash.L.packD _ _ q1546)
                      have q1550 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1540) (@Eq.refl Bool true)
                      have q1551 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1543) (@Eq.refl Bool true)
                      let q1552 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1540
                      let q1553 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1543
                      have q1554 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1550 q1551 (@RankCircuits.Cash.Proof.aj ℝ q4 q1552 q1553)
                      have q1555 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1554 q1549
                      have q1556 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1552 q1553) RankCircuits.Cash.Proof.Kind.eq q1555
                      have q1557 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1249⟩) (⟨0, 1, 1249⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1540) rfl
                      have q1558 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 1249⟩) (⟨1, 0, 2499⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1543) rfl
                      let q1559 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1249⟩ q1540
                      let q1560 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 2499⟩ q1543
                      have q1561 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1557 q1558 (@RankCircuits.Cash.Proof.aj ℝ q4 q1559 q1560)
                      have q1562 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1019 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1563 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 240 RankCircuits.Cash.Proof.eps))
                      have q1564 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1019 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q1565 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 240 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                      let q1566 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1565
                      have q1567 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1564 (@RankCircuits.Cash.Proof.azl ℝ q4 q1566)
                      have q1568 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1017 q1563 q1301 q1562 q1567
                      have q1569 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1565 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1570 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1564 q1569 q114
                      have q1571 := RankCircuits.Cash.L.negD _ _ 4 q1570 (RankCircuits.Cash.L.packD _ _ q1568)
                      have q1572 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1019) rfl
                      have q1573 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1565) rfl
                      have q1574 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1572 q1573 (@RankCircuits.Cash.Proof.aj ℝ _ q1020 _)
                      have q1575 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1574 q1571
                      have q1576 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1020 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1565)) RankCircuits.Cash.Proof.Kind.eq q1575
                      have q1577 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 117499999999⟩) (⟨1, 0, 117499999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1019) rfl
                      have q1578 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 117499999999⟩) (⟨0, 1, 234999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1565) rfl
                      have q1579 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1577 q1578 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q1580 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1556 q1561) (RankCircuits.Cash.Proof.heqMul _ _ _ q1576 q1579) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                        (@RankCircuits.Cash.Proof.left0 ℝ _ q1559 q1560 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1559 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1560)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have q1581 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1532 q1537) q1580 (@RankCircuits.Cash.Proof.both ℝ _ q1535 q1536 _ _ _ _ _
                        (@RankCircuits.Cash.Proof.ajs ℝ _ q1535 _) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q1560 q1536 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1536 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1560))
                        (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have q1582 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q659 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1583 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q659 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1584 := @RankCircuits.Cash.Proof.left1 ℝ _ q1382 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q659) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q659) RankCircuits.Cash.Proof.z q1382 q1583
                        (@RankCircuits.Cash.Proof.azr ℝ q4 q1382)
                      have q1585 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q662 q1368 q293 q1582 q1584
                      have q1586 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1585)
                      have q1587 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 624⟩) (⟨8, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1370) rfl
                      have q1588 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 624⟩) (⟨0, 16, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q659) rfl
                      let q1589 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 624⟩ q1370
                      let q1590 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 624⟩ q659
                      have q1591 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1587 q1588 (@RankCircuits.Cash.Proof.aj ℝ q4 q1589 q1590)
                      have q1592 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q902 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1593 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q902 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1594 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1128)
                      have q1595 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1593 q1594
                      have q1596 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q898 q1125 q500 q1592 q1595
                      have q1597 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1598 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q902) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1128) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q902) (RankCircuits.Cash.Proof.leaf
                        ⟨0, 1, 0⟩ q1128) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1593 q1597 q114
                      have q1599 := RankCircuits.Cash.L.negD _ _ 4 q1598 (RankCircuits.Cash.L.packD _ _ q1596)
                      have q1600 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q902) rfl
                      have q1601 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1128) rfl
                      let q1602 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1128
                      have q1603 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1600 q1601 (@RankCircuits.Cash.Proof.aj ℝ q4 q903 q1602)
                      have q1604 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1603 q1599
                      have q1605 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q903 q1602) RankCircuits.Cash.Proof.Kind.eq q1604
                      have q1606 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 1953124⟩) (⟨0, 8, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q902) rfl
                      have q1607 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 1953124⟩) (⟨4, 0, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1128) rfl
                      let q1608 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 1953124⟩ q902
                      let q1609 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 1953124⟩ q1128
                      have q1610 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1606 q1607 (@RankCircuits.Cash.Proof.aj ℝ q4 q1608 q1609)
                      have q1611 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1586 q1591) (RankCircuits.Cash.Proof.heqMul _ _ _ q1605 q1610)
                        (@RankCircuits.Cash.Proof.both ℝ _ q1589 q1590 q1608 q1609 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q1589 q1608) (@RankCircuits.Cash.Proof.aj ℝ _ q1590 q1609) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have q1612 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1581 q1611 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                        (@RankCircuits.Cash.Proof.both ℝ _ _ q1535 q1608 q1589 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q1608) (@RankCircuits.Cash.Proof.aj ℝ _ q1535 q1589) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                        (@RankCircuits.Cash.Proof.left0 ℝ _ _ q1560 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1560)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have q1613 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q266
                      let q1614 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q266) 1 RankCircuits.Cash.Proof.eps
                      have q1615 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1614 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1616 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1614 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1617 := @RankCircuits.Cash.Proof.left1 ℝ _ q254 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1614) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1614) RankCircuits.Cash.Proof.z q254 q1616
                        (@RankCircuits.Cash.Proof.azr ℝ q4 q254)
                      have q1618 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1613 q258 q264 q1615 q1617
                      have q1619 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1618)
                      have q1620 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 9999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q253) rfl
                      have q1621 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 4999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1614) (@Eq.refl Bool true)
                      let q1622 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 9999⟩ q253
                      let q1623 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 4999⟩ q1614
                      have q1624 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1620 q1621 (@RankCircuits.Cash.Proof.aj ℝ q4 q1622 q1623)
                      have q1625 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1565 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1626 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1565 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1627 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1626 (@RankCircuits.Cash.Proof.azl ℝ q4 q1316)
                      have q1628 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1563 q1274 q1304 q1625 q1627
                      have q1629 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1273 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1630 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1626 q1629 q114
                      have q1631 := RankCircuits.Cash.L.negD _ _ 4 q1630 (RankCircuits.Cash.L.packD _ _ q1628)
                      have q1632 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1565) rfl
                      have q1633 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1273) rfl
                      have q1634 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1632 q1633 (@RankCircuits.Cash.Proof.aj ℝ _ q1566 _)
                      have q1635 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1634 q1631
                      have q1636 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1566 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1273)) RankCircuits.Cash.Proof.Kind.eq q1635
                      have q1637 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 234999999999⟩) (⟨1, 0, 234999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1565) rfl
                      have q1638 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 234999999999⟩) (⟨0, 1, 469999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1273) rfl
                      have q1639 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1637 q1638 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q1640 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1619 q1624) (RankCircuits.Cash.Proof.heqMul _ _ _ q1636 q1639) (@RankCircuits.Cash.Proof.left1 ℝ _ q1622 q1623 _ _ _
                        (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q1623 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1623 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q1622 _))
                      let q1642 := RankCircuits.Cash.Proof.node q378 (RankCircuits.Cash.Proof.node q701 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q976))
                      have q1643 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q700 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q1644 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q976)
                      have q1645 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1643 q1644
                      have q1646 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q377 q1645 q1644
                      have q1647 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q696 q259 q975 q442 (@RankCircuits.Cash.Proof.ajs ℝ q4 q701 q378) q1646
                      have q1648 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q256 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1649 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q700 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1650 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q976 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q1651 := @RankCircuits.Cash.Proof.both ℝ _ q701 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q976) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q700) (RankCircuits.Cash.Proof.leaf
                        ⟨1, 0, 0⟩ q976) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1649 q1650 q114
                      have q1652 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1648 q1651 q114
                      have q1654 := fun (q1641 : RankCircuits.Cash.L.D q1642 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1647 (RankCircuits.Cash.L.refute _ _ q576) (RankCircuits.Cash.L.negD _ _ _ q1652 q1641)
                      have q1655 := @RankCircuits.Cash.L.unpackD ℝ q4 q1642 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1654)
                      have q1656 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7812499⟩) (⟨0, 1, 7812499⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q256) rfl
                      have q1657 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7812499⟩) (⟨0, 1, 7812499⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q700) rfl
                      have q1658 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 7812499⟩) (⟨1, 0, 7812499⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q976) rfl
                      let q1659 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7812499⟩ q700
                      let q1660 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7812499⟩ q976
                      have q1661 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1657 q1658 (@RankCircuits.Cash.Proof.aj ℝ q4 q1659 q1660)
                      let q1662 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7812499⟩ q256
                      have q1663 := @RankCircuits.Cash.Proof.aj ℝ q4 q1662 (RankCircuits.Cash.Proof.node q1659 q1660)
                      have q1664 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1656 q1661 q1663
                      let q1665 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 469999999999⟩ q1273
                      let q1666 := RankCircuits.Cash.Proof.node q1623 q1665
                      let q1667 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 234999999999⟩ q1565
                      let q1668 := RankCircuits.Cash.Proof.node q1666 q1659
                      have q1669 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1666 q1659) (@RankCircuits.Cash.Proof.aj ℝ q4 q1667 q1668)
                      let q1670 := RankCircuits.Cash.Proof.node q1667 q1668
                      have q1671 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1669 (@RankCircuits.Cash.Proof.aj ℝ q4 q1670 q1660)
                      have q1672 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1622 q1662) (RankCircuits.Cash.Proof.node q1670 q1660)
                      have q1673 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1622 q1662) q1671 q1672
                      have q1674 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1640 (RankCircuits.Cash.Proof.heqMul _ _ _ q1655 q1664) q1673
                      let q1676 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q775
                      let q1677 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1676 q203) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q397)
                      have q1678 := @RankCircuits.Cash.Proof.left1 ℝ _ q1676 q203 q9 RankCircuits.Cash.Proof.z q1676 q200 (@RankCircuits.Cash.Proof.azr ℝ q4 q1676)
                      have q1679 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q397 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q1680 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q1676 q203) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q397) q9 q398 q1676 RankCircuits.Cash.Proof.z q1676 q1678 q1679
                        (@RankCircuits.Cash.Proof.azr ℝ q4 q1676)
                      have q1681 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q393 q10 q774 q302 (@RankCircuits.Cash.Proof.ajs ℝ q4 q398 q9) q1680
                      have q1682 := @RankCircuits.Cash.L.weaken ℝ _ q301 1 3 rfl (RankCircuits.Cash.L.refute _ _ q329)
                      have q1684 := fun (q1675 : RankCircuits.Cash.L.D q1677 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1681 q1682 q1675
                      have q1685 := @RankCircuits.Cash.L.unpackD ℝ q4 q1677 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1684)
                      have q1686 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 624⟩) (⟨0, 32, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q397) rfl
                      have q1687 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 624⟩) (⟨32, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q775) rfl
                      have q1688 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 624⟩) (⟨0, 32, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                      let q1689 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 624⟩ q775
                      let q1690 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 624⟩ q8
                      have q1691 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1687 q1688 (@RankCircuits.Cash.Proof.aj ℝ q4 q1689 q1690)
                      let q1692 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 624⟩ q397
                      have q1693 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1689 q1690) q1692
                      have q1694 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1691 q1686 q1693
                      have q1695 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q285
                      have q1696 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q281
                      let q1697 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q285) 1 RankCircuits.Cash.Proof.eps
                      have q1698 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1697 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1699 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1697 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q1700 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q281) 1 RankCircuits.Cash.Proof.eps
                      let q1701 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1700
                      have q1702 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1699 (@RankCircuits.Cash.Proof.azl ℝ q4 q1701)
                      have q1703 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1695 q1696 q283 q1698 q1702
                      have q1704 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1700 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1705 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1699 q1704 q114
                      have q1706 := RankCircuits.Cash.L.negD _ _ 4 q1705 (RankCircuits.Cash.L.packD _ _ q1703)
                      have q1707 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1697) (@Eq.refl Bool true)
                      have q1708 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1700) rfl
                      let q1709 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1697
                      let q1710 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1700
                      have q1711 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1707 q1708 (@RankCircuits.Cash.Proof.aj ℝ q4 q1709 q1710)
                      have q1712 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1711 q1706
                      have q1713 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1709 q1710) RankCircuits.Cash.Proof.Kind.eq q1712
                      have q1714 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 624⟩) (⟨0, 2, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1697) rfl
                      have q1715 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 624⟩) (⟨1, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1700) rfl
                      let q1716 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 624⟩ q1697
                      let q1717 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 624⟩ q1700
                      have q1718 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1714 q1715 (@RankCircuits.Cash.Proof.aj ℝ q4 q1716 q1717)
                      have q1719 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1685 q1694) (RankCircuits.Cash.Proof.heqMul _ _ _ q1713 q1718) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q1692 _ _ _
                        (@RankCircuits.Cash.Proof.right0 ℝ _ q1716 q1717 q1692 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1692 q1716) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1717)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      let q1720 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 97 RankCircuits.Cash.Proof.eps)
                      have q1721 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1720
                      let q1722 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1720) 1 RankCircuits.Cash.Proof.eps
                      have q1723 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1722 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1724 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1722 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1725 := @RankCircuits.Cash.Proof.left1 ℝ _ q427 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1722) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1722) RankCircuits.Cash.Proof.z q427 q1724
                        (@RankCircuits.Cash.Proof.azr ℝ q4 q427)
                      have q1726 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1721 q424 q506 q1723 q1725
                      have q1727 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1726)
                      have q1728 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1953124⟩) (⟨1, 0, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q422) rfl
                      have q1729 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1953124⟩) (⟨0, 2, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1722) (@Eq.refl Bool true)
                      let q1730 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1953124⟩ q422
                      let q1731 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 1953124⟩ q1722
                      have q1732 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1728 q1729 (@RankCircuits.Cash.Proof.aj ℝ q4 q1730 q1731)
                      have q1733 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1719 (RankCircuits.Cash.Proof.heqMul _ _ _ q1727 q1732) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                        (@RankCircuits.Cash.Proof.both ℝ _ _ q1717 q1730 q1731 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1730) (@RankCircuits.Cash.Proof.ajs ℝ _ q1717 q1731) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                        (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      let q1734 := RankCircuits.Cash.Proof.node q1622 q1689
                      let q1735 := RankCircuits.Cash.Proof.node q1690 q1662
                      have q1736 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1622 q1689) (@RankCircuits.Cash.Proof.ajs ℝ q4 q1662 q1690) (@RankCircuits.Cash.Proof.aj ℝ q4 q1734 q1735)
                      let q1737 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1692 q1716) q1730
                      let q1738 := RankCircuits.Cash.Proof.node q1668 q1737
                      have q1739 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1668 q1737) (@RankCircuits.Cash.Proof.aj ℝ q4 q1667 q1738)
                      let q1740 := RankCircuits.Cash.Proof.node q1717 q1660
                      have q1741 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1660 q1717) (@RankCircuits.Cash.Proof.aj ℝ q4 q1731 q1740)
                      let q1742 := RankCircuits.Cash.Proof.node q1667 q1738
                      let q1743 := RankCircuits.Cash.Proof.node q1731 q1740
                      have q1744 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1739 q1741 (@RankCircuits.Cash.Proof.aj ℝ q4 q1742 q1743)
                      have q1745 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1734 q1735) (RankCircuits.Cash.Proof.node q1742 q1743)
                      have q1746 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1736 q1744 q1745
                      have q1747 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1674 q1733 q1746
                      let q1748 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 117499999999⟩ q1019
                      let q1749 := RankCircuits.Cash.Proof.node q1735 q1748
                      have q1750 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1748 q1735) (@RankCircuits.Cash.Proof.aj ℝ q4 q1608 q1749)
                      let q1751 := RankCircuits.Cash.Proof.node q1608 q1749
                      let q1752 := RankCircuits.Cash.Proof.node q1535 q1589
                      have q1753 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1750 (@RankCircuits.Cash.Proof.aj ℝ q4 q1751 q1752)
                      have q1754 := @RankCircuits.Cash.Proof.aj ℝ q4 q1734 (RankCircuits.Cash.Proof.node q1751 q1752)
                      have q1755 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1753 q1754
                      have q1756 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1565 (⟨0, 1, 234999999999⟩) (⟨1, 0, 234999999999⟩) rfl
                      have q1757 := @RankCircuits.Cash.Proof.left1 ℝ _ q1559 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 234999999999⟩ q1565) q1667 RankCircuits.Cash.Proof.z q1559 q1756 (@RankCircuits.Cash.Proof.azr ℝ q4 q1559)
                      have q1758 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1757 (@RankCircuits.Cash.Proof.aj ℝ q4 q1536 q1559)
                      let q1759 := RankCircuits.Cash.Proof.node q1536 q1559
                      let q1760 := RankCircuits.Cash.Proof.node q1590 q1609
                      have q1761 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1758 (@RankCircuits.Cash.Proof.aj ℝ q4 q1759 q1760)
                      let q1762 := RankCircuits.Cash.Proof.node q1759 q1760
                      have q1763 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1761 (@RankCircuits.Cash.Proof.aj ℝ q4 q1762 q1738)
                      let q1764 := RankCircuits.Cash.Proof.node q1560 q1740
                      have q1765 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1560 q1740) (@RankCircuits.Cash.Proof.aj ℝ q4 q1731 q1764)
                      have q1766 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1762 q1738) (RankCircuits.Cash.Proof.node q1731 q1764)
                      have q1767 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1763 q1765 q1766
                      have q1768 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1755 q1767 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q1769 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1612 q1747 q1768
                      have q1770 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q419 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1771 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q419 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1772 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q697)
                      have q1773 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1771 q1772
                      have q1774 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q425 q695 q434 q1770 q1773
                      have q1775 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q697 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1776 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q419) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q697) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q419) (RankCircuits.Cash.Proof.leaf
                        ⟨0, 1, 0⟩ q697) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1771 q1775 q114
                      have q1777 := RankCircuits.Cash.L.negD _ _ 4 q1776 (RankCircuits.Cash.L.packD _ _ q1774)
                      have q1778 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q419) rfl
                      have q1779 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q697) rfl
                      let q1780 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q697
                      have q1781 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1778 q1779 (@RankCircuits.Cash.Proof.aj ℝ q4 q420 q1780)
                      have q1782 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1781 q1777
                      have q1783 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q420 q1780) RankCircuits.Cash.Proof.Kind.eq q1782
                      have q1784 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1953124⟩) (⟨0, 1, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q419) rfl
                      have q1785 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 1953124⟩) (⟨1, 0, 3906249⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q697) rfl
                      let q1786 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1953124⟩ q419
                      let q1787 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3906249⟩ q697
                      have q1788 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1784 q1785 (@RankCircuits.Cash.Proof.aj ℝ q4 q1786 q1787)
                      let q1790 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1231) 1 RankCircuits.Cash.Proof.eps
                      let q1791 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q542 q1165) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1790)
                      have q1792 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1231
                      have q1793 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1164 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q1794 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q609 q1793 q114
                      let q1795 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1790
                      have q1796 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1794 (@RankCircuits.Cash.Proof.azl ℝ q4 q1795)
                      have q1797 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1162 q536 q1792 q1232 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1165 q542) q1796
                      have q1798 := @RankCircuits.Cash.L.weaken ℝ _ q1231 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1237)
                      have q1800 := fun (q1789 : RankCircuits.Cash.L.D q1791 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1797 q1798 (@RankCircuits.Cash.L.negD ℝ _ q1791 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q1795 _ _ _
                        (@RankCircuits.Cash.Proof.both ℝ _ q542 q1165 q601 _ _ _ _ q1244 q1168 q114) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q1790 _ _ (@Eq.refl Bool true)) q114) q1789)
                      have q1801 := @RankCircuits.Cash.L.unpackD ℝ q4 q1791 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1800)
                      have q1802 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7343749999⟩) (⟨0, 1, 7343749999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1790) rfl
                      have q1803 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7343749999⟩) (⟨1, 0, 7343749999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) rfl
                      have q1804 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7343749999⟩) (⟨1, 0, 7343749999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1164) rfl
                      have q1805 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1803 q1804 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      let q1806 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7343749999⟩ q1164
                      have q1807 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 7343749999⟩ q541) q1806) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 7343749999⟩ q1790)
                      have q1808 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1805 q1802 q1807
                      let q1810 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q378 q1132) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1722)
                      have q1811 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1131 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q1812 := @RankCircuits.Cash.Proof.both ℝ _ q257 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1131) q378 q1132 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q377 q1811 q114
                      have q1813 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1722)
                      have q1814 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1812 q1813
                      have q1815 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1127 q259 q1721 q504 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1132 q378) q1814
                      have q1819 := fun (q1817 : RankCircuits.Cash.L.D q421 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q426 _ _ _ q1817 (@RankCircuits.Cash.L.topD ℝ q4 q255) (RankCircuits.Cash.L.refute _ _ q584) rfl
                      have q1820 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q506)
                      have q1821 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q1819) q1820
                      have q1823 := fun (q1816 : RankCircuits.Cash.L.D q1720 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q506 _ _ _ q1816 (@RankCircuits.Cash.L.topD ℝ q4 q1720) q1821 rfl
                      have q1824 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1722 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q1825 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1131 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1826 := @RankCircuits.Cash.Proof.both ℝ _ q378 q1132 q257 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1131) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1648 q1825 q114
                      have q1827 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1826 q1824 q114
                      have q1829 := fun (q1809 : RankCircuits.Cash.L.D q1810 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1815 (RankCircuits.Cash.L.refute _ _ q1823) (RankCircuits.Cash.L.negD _ _ _ q1827 q1809)
                      have q1830 := @RankCircuits.Cash.L.unpackD ℝ q4 q1810 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1829)
                      have q1831 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 1953124⟩) (⟨2, 0, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1722) rfl
                      have q1832 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 1953124⟩) (⟨0, 2, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q256) rfl
                      have q1833 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 1953124⟩) (⟨0, 2, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1131) rfl
                      let q1834 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 1953124⟩ q256
                      let q1835 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 1953124⟩ q1131
                      have q1836 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1832 q1833 (@RankCircuits.Cash.Proof.aj ℝ q4 q1834 q1835)
                      let q1837 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 1953124⟩ q1722
                      have q1838 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1834 q1835) q1837
                      have q1839 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1836 q1831 q1838
                      have q1840 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1790 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1841 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1790 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1842 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1790) q1218 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1790) RankCircuits.Cash.Proof.z q1218 q1841
                        (@RankCircuits.Cash.Proof.azl ℝ q4 q1218)
                      have q1843 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1792 q1220 q1229 q1840 q1842
                      have q1844 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1841 q1243 q114
                      have q1845 := RankCircuits.Cash.L.negD _ _ 4 q1844 (RankCircuits.Cash.L.packD _ _ q1843)
                      have q1846 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1790) rfl
                      have q1847 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1217) rfl
                      have q1848 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1846 q1847 (@RankCircuits.Cash.Proof.aj ℝ _ q1795 _)
                      have q1849 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1848 q1845
                      have q1850 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1795 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1217)) RankCircuits.Cash.Proof.Kind.eq q1849
                      have q1851 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7343749999⟩) (⟨1, 0, 7343749999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1790) rfl
                      have q1852 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 7343749999⟩) (⟨0, 1, 14687499999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1217) rfl
                      have q1853 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1851 q1852 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q1854 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1830 q1839) (RankCircuits.Cash.Proof.heqMul _ _ _ q1850 q1853) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q1837 _ _ _
                        (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q1837 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1837 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have q1855 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1801 q1808) q1854 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                        (@RankCircuits.Cash.Proof.both ℝ _ _ q1806 q1834 q1835 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1834) (@RankCircuits.Cash.Proof.ajs ℝ _ q1806 q1835) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                        (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q1790 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have q1856 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1783 q1788) q1855 (@RankCircuits.Cash.Proof.both ℝ _ q1786 q1787 _ _ _ _ _
                        (@RankCircuits.Cash.Proof.aj ℝ _ q1786 _) (@RankCircuits.Cash.Proof.aj ℝ _ q1787 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have q1857 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q278
                      let q1858 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q278) 1 RankCircuits.Cash.Proof.eps
                      have q1859 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1858 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1860 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1858 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1861 := @RankCircuits.Cash.Proof.left1 ℝ _ q1552 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1858) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1858) RankCircuits.Cash.Proof.z q1552 q1860
                        (@RankCircuits.Cash.Proof.azr ℝ q4 q1552)
                      have q1862 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1857 q1538 q276 q1859 q1861
                      have q1863 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1862)
                      have q1864 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1249⟩) (⟨1, 0, 1249⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1540) rfl
                      have q1865 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1249⟩) (⟨0, 1, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1858) (@Eq.refl Bool true)
                      let q1866 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1249⟩ q1540
                      have q1867 := @RankCircuits.Cash.Proof.aj ℝ q4 q1866 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 624⟩ q1858)
                      have q1868 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1864 q1865 q1867
                      have q1869 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1373 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1870 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1373 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1871 := @RankCircuits.Cash.Proof.left1 ℝ _ q1709 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1373) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1373) RankCircuits.Cash.Proof.z q1709 q1870
                        (@RankCircuits.Cash.Proof.azr ℝ q4 q1709)
                      have q1872 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1369 q1695 q287 q1869 q1871
                      have q1873 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1872)
                      have q1874 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 624⟩) (⟨2, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1697) rfl
                      have q1875 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 624⟩) (⟨0, 4, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1373) rfl
                      let q1876 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 624⟩ q1697
                      let q1877 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 624⟩ q1373
                      have q1878 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1874 q1875 (@RankCircuits.Cash.Proof.aj ℝ q4 q1876 q1877)
                      have q1879 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1863 q1868) (RankCircuits.Cash.Proof.heqMul _ _ _ q1873 q1878) (@RankCircuits.Cash.Proof.both ℝ _ q1866 _ q1876 q1877 _ _ _
                        (@RankCircuits.Cash.Proof.aj ℝ _ q1866 q1876) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1877) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have q1880 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1856 q1879 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                        (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have q1881 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1244 q540 q114
                      have q1884 := fun (q1882 : RankCircuits.Cash.L.D q545 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q536 (RankCircuits.Cash.L.linkGiven _ _ _ q520 q521) q538 q543 1 _ 6 _ (RankCircuits.Cash.L.packD _ _ q522)
                        (@RankCircuits.Cash.L.topD ℝ q4 q488) q534 q1882 rfl
                      have q1885 := RankCircuits.Cash.L.negD _ _ _ q1881 (RankCircuits.Cash.L.refute _ _ q1884)
                      have q1886 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q601 q1006) RankCircuits.Cash.Proof.Kind.ge q1885
                      have q1887 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999⟩) rfl
                      have q1888 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999999⟩) (⟨0, 1, 999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) rfl
                      have q1889 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999⟩) (⟨1, 0, 999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q539) rfl
                      have q1890 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1888 q1889 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q1891 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1886 q1887 q1890
                      have q1892 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q935 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1893 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q935 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1894 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q899)
                      have q1895 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1893 q1894
                      have q1896 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q931 q896 q496 q1892 q1895
                      have q1897 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q899 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q1898 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q935) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q899) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q935) (RankCircuits.Cash.Proof.leaf
                        ⟨0, 1, 0⟩ q899) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1893 q1897 q114
                      have q1899 := RankCircuits.Cash.L.negD _ _ 4 q1898 (RankCircuits.Cash.L.packD _ _ q1896)
                      have q1900 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q935) rfl
                      have q1901 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q899) rfl
                      let q1902 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q899
                      have q1903 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1900 q1901 (@RankCircuits.Cash.Proof.aj ℝ q4 q936 q1902)
                      have q1904 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1903 q1899
                      have q1905 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q936 q1902) RankCircuits.Cash.Proof.Kind.eq q1904
                      have q1906 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 1953124⟩) (⟨0, 32, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q935) rfl
                      have q1907 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 1953124⟩) (⟨16, 0, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q899) rfl
                      let q1908 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 1953124⟩ q935
                      let q1909 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 1953124⟩ q899
                      have q1910 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1906 q1907 (@RankCircuits.Cash.Proof.aj ℝ q4 q1908 q1909)
                      have q1911 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1543 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1912 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1543 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1913 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1614)
                      have q1914 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1912 q1913
                      have q1915 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1539 q1613 q268 q1911 q1914
                      have q1916 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1915)
                      have q1917 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4999⟩) (⟨1, 0, 4999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1614) rfl
                      have q1918 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 4999⟩) (⟨0, 1, 2499⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1543) rfl
                      let q1919 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 4999⟩ q1614
                      let q1920 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 2499⟩ q1543
                      have q1921 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1917 q1918 (@RankCircuits.Cash.Proof.aj ℝ q4 q1919 q1920)
                      have q1922 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1342 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1923 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1342 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1924 := @RankCircuits.Cash.Proof.left1 ℝ _ q1271 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1342) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1342) RankCircuits.Cash.Proof.z q1271 q1923
                        (@RankCircuits.Cash.Proof.azr ℝ q4 q1271)
                      have q1925 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1345 q1275 q1277 q1922 q1924
                      have q1926 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1925)
                      have q1927 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 469999999999⟩) (⟨1, 0, 469999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1270) rfl
                      have q1928 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 469999999999⟩) (⟨0, 1, 234999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1342) rfl
                      let q1929 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 469999999999⟩ q1270
                      let q1930 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 234999999999⟩ q1342
                      have q1931 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1927 q1928 (@RankCircuits.Cash.Proof.aj ℝ q4 q1929 q1930)
                      have q1932 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1916 q1921) (RankCircuits.Cash.Proof.heqMul _ _ _ q1926 q1931) (@RankCircuits.Cash.Proof.right1 ℝ _ q1929 q1930 _ _ _
                        (@RankCircuits.Cash.Proof.left1 ℝ _ q1919 q1920 q1930 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1920 q1930) (@RankCircuits.Cash.Proof.aj ℝ _ q1919 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q1929 _))
                      have q1933 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1905 q1910) q1932 (@RankCircuits.Cash.Proof.both ℝ _ q1908 q1909 q1929 _ _ _ _
                        (@RankCircuits.Cash.Proof.aj ℝ _ q1908 q1929) (@RankCircuits.Cash.Proof.right1 ℝ _ q1919 _ q1909 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1909 _) (@RankCircuits.Cash.Proof.aj ℝ _ q1919 _))
                        (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have q1934 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1891 q1933 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                        (@RankCircuits.Cash.Proof.right0 ℝ _ q1908 q1929 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1908) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1929)) (@RankCircuits.Cash.Proof.right1 ℝ _ q1919 _ _ _ _
                        (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q1919 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      let q1936 := RankCircuits.Cash.Proof.node q9 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1858) q1701)
                      have q1937 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1700 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q1938 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1858
                      have q1939 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1937 (@RankCircuits.Cash.Proof.azr ℝ q4 q1938)
                      have q1940 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q200 q1939 (@RankCircuits.Cash.Proof.azl ℝ q4 q1938)
                      have q1941 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1696 q10 q1857 q279 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1701 q9) q1940
                      have q1942 := @RankCircuits.Cash.L.weaken ℝ _ q278 1 3 rfl (RankCircuits.Cash.L.refute _ _ q343)
                      have q1943 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1858 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q1944 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1858) q1701 q1938 (RankCircuits.Cash.Proof.leaf
                        ⟨0, 1, 0⟩ q1700) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1943 q1704 q114
                      have q1945 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q671 q1944 q114
                      have q1947 := fun (q1935 : RankCircuits.Cash.L.D q1936 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1941 q1942 (RankCircuits.Cash.L.negD _ _ _ q1945 q1935)
                      have q1948 := @RankCircuits.Cash.L.unpackD ℝ q4 q1936 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1947)
                      have q1949 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 624⟩) (⟨0, 1, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                      have q1950 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 624⟩) (⟨1, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1858) rfl
                      have q1951 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 624⟩) (⟨0, 1, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1700) rfl
                      let q1952 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 624⟩ q1858
                      let q1953 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 624⟩ q1700
                      have q1954 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1950 q1951 (@RankCircuits.Cash.Proof.aj ℝ q4 q1952 q1953)
                      let q1955 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 624⟩ q8
                      have q1956 := @RankCircuits.Cash.Proof.aj ℝ q4 q1955 (RankCircuits.Cash.Proof.node q1952 q1953)
                      have q1957 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1949 q1954 q1956
                      have q1958 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q231 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1959 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q231 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q1960 := @RankCircuits.Cash.Proof.left1 ℝ _ q839 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q231) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q231) RankCircuits.Cash.Proof.z q839 q1959
                        (@RankCircuits.Cash.Proof.azr ℝ q4 q839)
                      have q1961 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q225 q825 q459 q1958 q1960
                      have q1962 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1961)
                      have q1963 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 124999999⟩) (⟨1, 0, 124999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q827) rfl
                      have q1964 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 124999999⟩) (⟨0, 1, 62499999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q231) rfl
                      let q1965 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 124999999⟩ q827
                      let q1966 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 62499999⟩ q231
                      have q1967 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1963 q1964 (@RankCircuits.Cash.Proof.aj ℝ q4 q1965 q1966)
                      let q1969 := RankCircuits.Cash.Proof.node q944 (RankCircuits.Cash.Proof.node q257 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1144))
                      have q1970 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1144 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q1971 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q377 q1970 q114
                      have q1972 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1971 (@RankCircuits.Cash.Proof.azr ℝ q4 q944)
                      have q1973 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1141 q259 q929 q492 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1145 q378) q1972
                      have q1976 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q494)
                      have q1978 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q496)
                      have q1980 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q498)
                      have q1982 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q500)
                      have q1985 := fun (q1983 : RankCircuits.Cash.L.D q1126 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q504 _ _ _ q1983 (@RankCircuits.Cash.L.topD ℝ q4 q255) (RankCircuits.Cash.L.refute _ _ q1823) rfl
                      have q1986 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q502)
                      have q1987 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q1985) q1986
                      have q1989 := fun (q1981 : RankCircuits.Cash.L.D q1124 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q502 _ 5 _ q1981 q1982 q1987 rfl
                      have q1991 := fun (q1979 : RankCircuits.Cash.L.D q897 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q500 _ 5 _ q1979 q1980 (RankCircuits.Cash.L.refute _ _ q1989) rfl
                      have q1993 := fun (q1977 : RankCircuits.Cash.L.D q895 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q498 _ 5 _ q1977 q1978 (RankCircuits.Cash.L.refute _ _ q1991) rfl
                      have q1995 := fun (q1975 : RankCircuits.Cash.L.D q930 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q496 _ 5 _ q1975 q1976 (RankCircuits.Cash.L.refute _ _ q1993) rfl
                      have q1997 := fun (q1974 : RankCircuits.Cash.L.D q928 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q494 _ _ _ q1974 (@RankCircuits.Cash.L.topD ℝ q4 q928) (RankCircuits.Cash.L.refute _ _ q1995) rfl
                      have q1999 := fun (q1968 : RankCircuits.Cash.L.D q1969 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1973 (RankCircuits.Cash.L.refute _ _ q1997) q1968
                      have q2000 := @RankCircuits.Cash.L.unpackD ℝ q4 q1969 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1999)
                      have q2001 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 1953124⟩) (⟨64, 0, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q932) rfl
                      have q2002 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨64, 0, 1953124⟩) (⟨0, 64, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q256) rfl
                      have q2003 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨64, 0, 1953124⟩) (⟨0, 64, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1144) rfl
                      have q2004 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2002 q2003 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      let q2005 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 1953124⟩ q932
                      let q2006 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 1953124⟩ q256
                      let q2007 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 1953124⟩ q1144
                      have q2008 := @RankCircuits.Cash.Proof.aj ℝ q4 q2005 (RankCircuits.Cash.Proof.node q2006 q2007)
                      have q2009 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2001 q2004 q2008
                      have q2010 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1962 q1967) (RankCircuits.Cash.Proof.heqMul _ _ _ q2000 q2009) (@RankCircuits.Cash.Proof.left0 ℝ _ q1965 q1966 _ _ _
                        (@RankCircuits.Cash.Proof.right0 ℝ _ q2005 _ q1965 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q1965 q2005) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1966))
                      let q2011 := RankCircuits.Cash.Proof.node q1955 q2006
                      have q2012 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1955 q2006) (@RankCircuits.Cash.Proof.aj ℝ q4 q2011 q2007)
                      let q2013 := RankCircuits.Cash.Proof.node q2005 q1965
                      let q2014 := RankCircuits.Cash.Proof.node q2011 q2007
                      have q2015 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2012 (@RankCircuits.Cash.Proof.aj ℝ q4 q2013 q2014)
                      let q2016 := RankCircuits.Cash.Proof.node q1953 q1966
                      have q2017 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1953 q1966) (@RankCircuits.Cash.Proof.aj ℝ q4 q1952 q2016)
                      have q2018 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2013 q2014) (RankCircuits.Cash.Proof.node q1952 q2016)
                      have q2019 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2015 q2017 q2018
                      have q2020 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1948 q1957) q2010 q2019
                      let q2021 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999999⟩ q541
                      let q2022 := RankCircuits.Cash.Proof.node q1908 q2011
                      have q2023 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1908 q2011) (@RankCircuits.Cash.Proof.aj ℝ q4 q2021 q2022)
                      let q2024 := RankCircuits.Cash.Proof.node q2021 q2022
                      let q2025 := RankCircuits.Cash.Proof.node q2007 q1929
                      have q2026 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2023 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1929 q2007) (@RankCircuits.Cash.Proof.aj ℝ q4 q2024 q2025)
                      let q2027 := RankCircuits.Cash.Proof.node q2024 q2025
                      have q2028 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2026 (@RankCircuits.Cash.Proof.aj ℝ q4 q2013 q2027)
                      let q2029 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999⟩ q539
                      let q2030 := RankCircuits.Cash.Proof.node q2029 (RankCircuits.Cash.Proof.node q1909 (RankCircuits.Cash.Proof.node q1920 q1930))
                      let q2031 := RankCircuits.Cash.Proof.node q2030 q2016
                      have q2032 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q2030 q2016) (@RankCircuits.Cash.Proof.aj ℝ q4 q1952 q2031)
                      let q2033 := RankCircuits.Cash.Proof.node q1952 q2031
                      have q2034 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2032 (@RankCircuits.Cash.Proof.aj ℝ q4 q1919 q2033)
                      have q2035 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2013 q2027) (RankCircuits.Cash.Proof.node q1919 q2033)
                      have q2036 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2028 q2034 q2035
                      have q2037 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1934 q2020 q2036
                      have q2038 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q541 (⟨1, 0, 7343749999⟩) (⟨0, 1, 999999999⟩) (⟨0, 203, 234999999999⟩) rfl
                      have q2039 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q256 (⟨0, 2, 1953124⟩) (⟨0, 64, 1953124⟩) (⟨0, 66, 1953124⟩) rfl
                      let q2040 := RankCircuits.Cash.Proof.leaf ⟨0, 66, 1953124⟩ q256
                      have q2041 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2039 (@RankCircuits.Cash.Proof.aj ℝ q4 q1955 q2040)
                      let q2042 := RankCircuits.Cash.Proof.node q1955 q2040
                      have q2043 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2041 (@RankCircuits.Cash.Proof.aj ℝ q4 q1908 q2042)
                      let q2044 := RankCircuits.Cash.Proof.leaf ⟨0, 203, 234999999999⟩ q541
                      let q2045 := RankCircuits.Cash.Proof.node q1908 q2042
                      have q2046 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2038 q2043 (@RankCircuits.Cash.Proof.aj ℝ q4 q2044 q2045)
                      let q2047 := RankCircuits.Cash.Proof.node q2007 q1806
                      have q2048 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1806 q2007) (@RankCircuits.Cash.Proof.aj ℝ q4 q1835 q2047)
                      let q2049 := RankCircuits.Cash.Proof.node q1835 q2047
                      have q2050 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2048 (@RankCircuits.Cash.Proof.aj ℝ q4 q2049 q1929)
                      let q2051 := RankCircuits.Cash.Proof.node q2044 q2045
                      let q2052 := RankCircuits.Cash.Proof.node q2049 q1929
                      have q2053 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2046 q2050 (@RankCircuits.Cash.Proof.aj ℝ q4 q2051 q2052)
                      let q2054 := RankCircuits.Cash.Proof.node q1786 q2005
                      have q2055 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1786 q2005) (@RankCircuits.Cash.Proof.aj ℝ q4 q2054 q1965)
                      have q2056 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2054 q1965) (RankCircuits.Cash.Proof.node q2051 q2052)
                      have q2057 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2055 q2053 q2056
                      have q2058 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1858 (⟨0, 1, 624⟩) (⟨1, 0, 624⟩) rfl
                      have q2059 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 624⟩ q1858) q1877 q1952 RankCircuits.Cash.Proof.z q1877 q2058 (@RankCircuits.Cash.Proof.azl ℝ q4 q1877)
                      let q2060 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 14687499999⟩ q1217
                      let q2061 := RankCircuits.Cash.Proof.node q1787 (RankCircuits.Cash.Proof.node q1837 q2060)
                      have q2062 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2059 (@RankCircuits.Cash.Proof.aj ℝ q4 q2061 q1877)
                      let q2063 := RankCircuits.Cash.Proof.node q2061 q1877
                      have q2064 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2062 (@RankCircuits.Cash.Proof.aj ℝ q4 q2063 q2031)
                      let q2065 := RankCircuits.Cash.Proof.node q1919 q1876
                      have q2066 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1876 q1919) (@RankCircuits.Cash.Proof.aj ℝ q4 q1866 q2065)
                      have q2067 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1866 q2065) (RankCircuits.Cash.Proof.node q2063 q2031)
                      have q2068 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2066 q2064 q2067
                      have q2069 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2057 q2068 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q2070 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q1880 q2037 q2069
                      have q2071 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q8 (⟨0, 32, 624⟩) (⟨0, 1, 624⟩) (⟨0, 33, 624⟩) rfl
                      have q2072 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q256 (⟨0, 1, 7812499⟩) (⟨0, 66, 1953124⟩) (⟨0, 53, 1562499⟩) rfl
                      have q2073 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2071 q2072 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      let q2074 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 33, 624⟩ q8) (RankCircuits.Cash.Proof.leaf ⟨0, 53, 1562499⟩ q256)
                      have q2075 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2073 (@RankCircuits.Cash.Proof.aj ℝ q4 q1908 q2074)
                      let q2076 := RankCircuits.Cash.Proof.node q1908 q2074
                      have q2077 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2075 (@RankCircuits.Cash.Proof.aj ℝ q4 q2076 q1748)
                      let q2078 := RankCircuits.Cash.Proof.node q1608 q2044
                      let q2079 := RankCircuits.Cash.Proof.node q2076 q1748
                      have q2080 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1608 q2044) q2077 (@RankCircuits.Cash.Proof.aj ℝ q4 q2078 q2079)
                      let q2081 := RankCircuits.Cash.Proof.node q1929 q1752
                      have q2082 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1752 q1929) (@RankCircuits.Cash.Proof.aj ℝ q4 q2049 q2081)
                      let q2083 := RankCircuits.Cash.Proof.node q2078 q2079
                      let q2084 := RankCircuits.Cash.Proof.node q2049 q2081
                      have q2085 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2080 q2082 (@RankCircuits.Cash.Proof.aj ℝ q4 q2083 q2084)
                      let q2086 := RankCircuits.Cash.Proof.node q1689 q1965
                      have q2087 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1689 q1965) (@RankCircuits.Cash.Proof.aj ℝ q4 q2054 q2086)
                      let q2088 := RankCircuits.Cash.Proof.node q2054 q2086
                      have q2089 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2087 (@RankCircuits.Cash.Proof.aj ℝ q4 q1622 q2088)
                      have q2090 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1622 q2088) (RankCircuits.Cash.Proof.node q2083 q2084)
                      have q2091 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2089 q2085 q2090
                      have q2092 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1614 (⟨0, 1, 4999⟩) (⟨1, 0, 4999⟩) rfl
                      have q2093 := @RankCircuits.Cash.Proof.left0 ℝ _ q1623 q1665 q1919 RankCircuits.Cash.Proof.z q1665 q2092 (@RankCircuits.Cash.Proof.azl ℝ q4 q1665)
                      let q2094 := RankCircuits.Cash.Proof.node q1665 q1659
                      have q2095 := @RankCircuits.Cash.Proof.left0 ℝ _ q1666 q1659 q1919 q1665 q2094 q2093 (@RankCircuits.Cash.Proof.aj ℝ q4 q1665 q1659)
                      have q2096 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1697 (⟨0, 2, 624⟩) (⟨2, 0, 624⟩) rfl
                      have q2097 := @RankCircuits.Cash.Proof.left1 ℝ _ q1692 q1716 q1876 RankCircuits.Cash.Proof.z q1692 q2096 (@RankCircuits.Cash.Proof.azr ℝ q4 q1692)
                      let q2098 := RankCircuits.Cash.Proof.node q1692 q1730
                      have q2099 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.node q1692 q1716) q1730 q1876 q1692 q2098 q2097 (@RankCircuits.Cash.Proof.aj ℝ q4 q1692 q1730)
                      have q2100 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2095 q2099 (@RankCircuits.Cash.Proof.aj ℝ q4 q2094 q2098)
                      have q2101 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1540 (⟨0, 1, 1249⟩) (⟨1, 0, 1249⟩) rfl
                      have q2102 := @RankCircuits.Cash.Proof.left1 ℝ _ q1536 q1559 q1866 RankCircuits.Cash.Proof.z q1536 q2101 (@RankCircuits.Cash.Proof.azr ℝ q4 q1536)
                      have q2103 := @RankCircuits.Cash.Proof.left0 ℝ _ q1759 q1760 q1866 q1536 (RankCircuits.Cash.Proof.node q1536 q1760) q2102 (@RankCircuits.Cash.Proof.aj ℝ q4 q1536 q1760)
                      have q2104 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1536 q1760) (RankCircuits.Cash.Proof.node q2094 q2098)
                      have q2105 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2103 q2100 q2104
                      have q2106 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1722 (⟨0, 2, 1953124⟩) (⟨2, 0, 1953124⟩) rfl
                      have q2107 := @RankCircuits.Cash.Proof.right0 ℝ _ q1837 q2060 q1731 RankCircuits.Cash.Proof.z q2060 q2106 (@RankCircuits.Cash.Proof.azl ℝ q4 q2060)
                      have q2108 := @RankCircuits.Cash.Proof.right1 ℝ _ q1787 (RankCircuits.Cash.Proof.node q1837 q2060) q1731 q2060 (RankCircuits.Cash.Proof.node q1787 q2060) q2107 (@RankCircuits.Cash.Proof.aj ℝ q4 q1787 q2060)
                      have q2109 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1787 q2060) q1877
                      have q2110 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2108 q2109
                      have q2111 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1543 (⟨1, 0, 2499⟩) (⟨0, 1, 2499⟩) rfl
                      have q2112 := @RankCircuits.Cash.Proof.right0 ℝ _ q1920 q1930 q1560 RankCircuits.Cash.Proof.z q1930 q2111 (@RankCircuits.Cash.Proof.azl ℝ q4 q1930)
                      let q2113 := RankCircuits.Cash.Proof.node q1909 q1930
                      have q2114 := @RankCircuits.Cash.Proof.right1 ℝ _ q1909 (RankCircuits.Cash.Proof.node q1920 q1930) q1560 q1930 q2113 q2112 (@RankCircuits.Cash.Proof.aj ℝ q4 q1909 q1930)
                      have q2115 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2114 (@RankCircuits.Cash.Proof.aj ℝ q4 q2029 q2113)
                      have q2116 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1700 (⟨1, 0, 624⟩) (⟨0, 1, 624⟩) rfl
                      let q2117 := RankCircuits.Cash.Proof.node q1966 q1660
                      have q2118 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2116 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1660 q1966) (@RankCircuits.Cash.Proof.azl ℝ q4 q2117)
                      have q2119 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2029 q2113) q2117
                      have q2120 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2115 q2118 q2119
                      have q2121 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2110 q2120 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q2122 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2105 q2121 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q2123 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2091 q2122 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q2124 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q1769 q2070 q2123
                      have q2125 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q253 (⟨0, 1, 9999⟩) (⟨1, 0, 9999⟩) rfl
                      have q2126 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q419 (⟨1, 0, 1953124⟩) (⟨0, 1, 1953124⟩) rfl
                      have q2127 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q932 (⟨0, 64, 1953124⟩) (⟨64, 0, 1953124⟩) rfl
                      have q2128 := @RankCircuits.Cash.Proof.both ℝ _ q591 q951 q1786 q2005 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2126 q2127 q114
                      have q2129 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q775 (⟨0, 32, 624⟩) (⟨32, 0, 624⟩) rfl
                      have q2130 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q827 (⟨0, 1, 124999999⟩) (⟨1, 0, 124999999⟩) rfl
                      have q2131 := @RankCircuits.Cash.Proof.both ℝ _ q784 q846 q1689 q1965 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2129 q2130 q114
                      have q2132 := @RankCircuits.Cash.Proof.both ℝ _ q1480 q1473 q2054 q2086 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2128 q2131 q114
                      have q2133 := @RankCircuits.Cash.Proof.both ℝ _ q881 (RankCircuits.Cash.Proof.node q1480 q1473) q1622 q2088 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2125 q2132 q114
                      have q2134 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q902 (⟨8, 0, 1953124⟩) (⟨0, 8, 1953124⟩) rfl
                      have q2135 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q541 (⟨203, 0, 234999999999⟩) (⟨0, 203, 234999999999⟩) rfl
                      have q2136 := @RankCircuits.Cash.Proof.both ℝ _ q909 q1495 q1608 q2044 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2134 q2135 q114
                      have q2137 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q935 (⟨32, 0, 1953124⟩) (⟨0, 32, 1953124⟩) rfl
                      have q2138 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q8 (⟨0, 592, 624⟩) (⟨0, 33, 624⟩) (⟨0, 1, 0⟩) rfl
                      have q2139 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q256 (⟨53, 0, 1562499⟩) (⟨0, 53, 1562499⟩) rfl
                      have q2140 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2138 q2139 (@RankCircuits.Cash.Proof.azr ℝ q4 q203)
                      have q2141 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2137 q2140 (@RankCircuits.Cash.Proof.azl ℝ q4 q203)
                      have q2142 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1019 (⟨0, 1, 117499999999⟩) (⟨1, 0, 117499999999⟩) rfl
                      have q2143 := @RankCircuits.Cash.Proof.both ℝ _ q1492 q1035 q2076 q1748 q203 RankCircuits.Cash.Proof.z q203 q2141 q2142 (@RankCircuits.Cash.Proof.azr ℝ q4 q203)
                      have q2144 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q909 q1495) (RankCircuits.Cash.Proof.node q1492 q1035) q2078 q2079 RankCircuits.Cash.Proof.z q203 q203 q2136 q2143
                        (@RankCircuits.Cash.Proof.azl ℝ q4 q203)
                      have q2145 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1131 (⟨2, 0, 1953124⟩) (⟨0, 2, 1953124⟩) rfl
                      have q2146 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1144 (⟨64, 0, 1953124⟩) (⟨0, 64, 1953124⟩) rfl
                      have q2147 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1164 (⟨0, 1, 7343749999⟩) (⟨1, 0, 7343749999⟩) rfl
                      have q2148 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2146 q2147 q114
                      have q2149 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2145 q2148 q114
                      have q2150 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1270 (⟨0, 1, 469999999999⟩) (⟨1, 0, 469999999999⟩) rfl
                      have q2151 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1340 (⟨0, 1, 234999999999⟩) (⟨1, 0, 234999999999⟩) rfl
                      have q2152 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1370 (⟨0, 8, 624⟩) (⟨8, 0, 624⟩) rfl
                      have q2153 := @RankCircuits.Cash.Proof.both ℝ _ q1363 q1389 q1535 q1589 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2151 q2152 q114
                      have q2154 := @RankCircuits.Cash.Proof.both ℝ _ q1330 q1394 q1929 q1752 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2150 q2153 q114
                      have q2155 := @RankCircuits.Cash.Proof.both ℝ _ q1450 (RankCircuits.Cash.Proof.node q1330 q1394) q2049 q2081 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2149 q2154 q114
                      have q2156 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2144 q2155 (@RankCircuits.Cash.Proof.azr ℝ q4 q203)
                      have q2157 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2133 q2156 (@RankCircuits.Cash.Proof.azl ℝ q4 q203)
                      have q2158 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q603 (⟨1, 0, 117499999999⟩) (⟨0, 1, 117499999999⟩) rfl
                      have q2159 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q659 (⟨16, 0, 624⟩) (⟨0, 16, 624⟩) rfl
                      have q2160 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1128 (⟨0, 4, 1953124⟩) (⟨4, 0, 1953124⟩) rfl
                      have q2161 := @RankCircuits.Cash.Proof.both ℝ _ q683 q1139 q1590 q1609 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2159 q2160 q114
                      have q2162 := @RankCircuits.Cash.Proof.both ℝ _ q1509 q1510 q1536 q1760 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2158 q2161 q114
                      have q2163 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1273 (⟨1, 0, 469999999999⟩) (⟨0, 1, 469999999999⟩) rfl
                      have q2164 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q700 (⟨1, 0, 7812499⟩) (⟨0, 1, 7812499⟩) rfl
                      have q2165 := @RankCircuits.Cash.Proof.both ℝ _ q1335 q707 q1665 q1659 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2163 q2164 q114
                      have q2166 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q397 (⟨32, 0, 624⟩) (⟨0, 32, 624⟩) rfl
                      have q2167 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q422 (⟨0, 1, 1953124⟩) (⟨1, 0, 1953124⟩) rfl
                      have q2168 := @RankCircuits.Cash.Proof.both ℝ _ q413 q594 q1692 q1730 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2166 q2167 q114
                      have q2169 := @RankCircuits.Cash.Proof.both ℝ _ q1512 q887 q2094 q2098 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2165 q2168 q114
                      have q2170 := @RankCircuits.Cash.Proof.both ℝ _ q1514 q1515 (RankCircuits.Cash.Proof.node q1536 q1760)
                        (RankCircuits.Cash.Proof.node q2094 q2098) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2162 q2169 q114
                      have q2171 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q539 (⟨0, 1, 999999999⟩) (⟨1, 0, 999999999⟩) rfl
                      have q2172 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q899 (⟨0, 16, 1953124⟩) (⟨16, 0, 1953124⟩) rfl
                      have q2173 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1342 (⟨1, 0, 234999999999⟩) (⟨0, 1, 234999999999⟩) rfl
                      have q2174 := @RankCircuits.Cash.Proof.both ℝ _ q910 q1365 q1909 q1930 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2172 q2173 q114
                      have q2175 := @RankCircuits.Cash.Proof.both ℝ _ q1013 q1456 q2029 q2113 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2171 q2174 q114
                      have q2176 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q231 (⟨1, 0, 62499999⟩) (⟨0, 1, 62499999⟩) rfl
                      have q2177 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q976 (⟨0, 1, 7812499⟩) (⟨1, 0, 7812499⟩) rfl
                      have q2178 := @RankCircuits.Cash.Proof.both ℝ _ q248 q985 q1966 q1660 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2176 q2177 q114
                      have q2179 := @RankCircuits.Cash.Proof.both ℝ _ q1458 q1519 (RankCircuits.Cash.Proof.node q2029 q2113) q2117 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2175 q2178 q114
                      have q2180 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q697 (⟨0, 1, 3906249⟩) (⟨1, 0, 3906249⟩) rfl
                      have q2181 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1217 (⟨1, 0, 14687499999⟩) (⟨0, 1, 14687499999⟩) rfl
                      have q2182 := @RankCircuits.Cash.Proof.both ℝ _ q708 q1257 q1787 q2060 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2180 q2181 q114
                      have q2183 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1373 (⟨4, 0, 624⟩) (⟨0, 4, 624⟩) rfl
                      have q2184 := @RankCircuits.Cash.Proof.both ℝ _ q1517 q1390 (RankCircuits.Cash.Proof.node q1787 q2060) q1877 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2182 q2183 q114
                      have q2185 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2184 q2179 q114
                      have q2186 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2170 q2185 q114
                      have q2187 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2157 q2186 (@RankCircuits.Cash.Proof.azr ℝ q4 q203)
                      have q2190 := fun (q1 : (¬q2 ^ 480 ≤ q2 ^ 10 :)) => have q1312 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q1311 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q1322 := (fun
                        (q1267 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q1271 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1273)) 5) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q1274 q1275 q1314 q1317 _ _ 1 6
                        (@RankCircuits.Cash.L.topD ℝ q4 q1272) (RankCircuits.Cash.L.refute _ _ q1289) (RankCircuits.Cash.L.packD _ _ q1312) (RankCircuits.Cash.L.negD _ _ _ q1320 q1267) (@Eq.refl Bool true) :);
                        have q1323 := (RankCircuits.Cash.L.negD _ _ _ q1320 (RankCircuits.Cash.L.refute _ _ q1322) :); have q1324 := (@RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                        ⟨0, 1, 0⟩ q1270) q1316) RankCircuits.Cash.Proof.Kind.gt q1323 :); have q1329 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1324 q1325 q1328 :);
                        have q1338 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q1266 q1329 q1337 :);
                        have q1406 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1338 q1392 q1405 :);
                        have q1417 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q1203 q1406 q1416 :);
                        have q1467 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q1123 q1417 q1466 :);
                        have q1527 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q894 q1467 q1526 :);
                        have q2188 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q1527 q2124 q2187 :);
                        have q2189 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q220 q2188 q671 :); (RankCircuits.Cash.Proof.hfalse q2189 :)
                      exact Classical.byContradiction q2190))).mul_left (Nat.cast_nonneg _)

set_option maxHeartbeats 4000000 in
/-- ... then to next hub if not top. -/
theorem ascend (h : j.Open) (x : Node p) : (j.hall x).Sends ((j.next h).attic (· = x)) 1 := by
  have eq : 1 + (j.hall x).jump ((j.next h).attic (· = x)) = 4/x.s.P := by
    rw [Bobbin.ratio]
    change (j.next h).Q / x.s.level j = _
    rw [j.next_Q, Shape.level]
    field_simp [show j.Q ≠ 0 by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 let q3 := RankCircuits.Cash.Proof.pre (Q j) 1 RankCircuits.Cash.Proof.eps
                                 have q4 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                 let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (lift j) 1 RankCircuits.Cash.Proof.eps)
                                 have q8 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q7
                                 have q9 := @RankCircuits.Cash.L.linkOne ℝ q2 RankCircuits.Cash.L.Rules.realLaw
                                 have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q11 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.azl ℝ q2 q7)
                                 have q12 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                 have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (lift j) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q15 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                 have q16 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q13 q14 q15
                                 have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (lift j) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q18 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q10 q17 q15
                                 have q19 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q7 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                   (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) q13) (@RankCircuits.Cash.Proof.ajs ℝ _ q7 _)) (And.left (@lift_rule p j))
                                 have q20 := RankCircuits.Cash.L.negD _ _ 5 q18 (RankCircuits.Cash.L.packD _ _ q19)
                                 have q22 := fun (q6 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q8 q9 q11 (@RankCircuits.Cash.Proof.azr ℝ _ _) _ 1 5 _ q6 (RankCircuits.Cash.L.packD _ _ q12)
                                   (RankCircuits.Cash.L.negD _ _ 6 q16 q20) (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                                 have q24 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                 let q25 := (Stage.e p).s
                                 have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 1 1 q24) rfl
                                 have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q26
                                 have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 2 1 q24) rfl
                                 have q29 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q27 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q25) q28
                                 have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 3 3 q24) rfl
                                 have q31 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q29 q30
                                 have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 6 6 q24) rfl
                                 have q33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q31 q32
                                 have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 12 12 q24) rfl
                                 have q35 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q33 q34
                                 have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 24 24 q24) rfl
                                 have q37 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q35 q36
                                 have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 48 48 q24) rfl
                                 have q39 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q37 q38
                                 have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 96 1 q24) rfl
                                 have q41 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q39 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q25) q40
                                 have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 97 97 q24) rfl
                                 have q43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q41 q42
                                 have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 194 1 q24) rfl
                                 have q45 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q43 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q25) q44
                                 have q46 := RankCircuits.Cash.Proof.preB q25 _ _ _ 195 195 q24
                                 have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
                                 have q48 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q45 q47
                                 have q49 := RankCircuits.Cash.Proof.preB q25 _ _ _ 390 390 q24
                                 have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                                 have q51 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q48 q50
                                 have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 780 1 q24) rfl
                                 have q53 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q51 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q25) q52
                                 have q54 := RankCircuits.Cash.Proof.preB q25 _ _ _ 781 781 q24
                                 have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                                 have q56 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q53 q55
                                 have q57 := RankCircuits.Cash.Proof.preB q25 _ _ _ 1562 1562 q24
                                 have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
                                 have q59 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q56 q58
                                 have q60 := RankCircuits.Cash.Proof.preB q25 _ _ _ 3124 1 q24
                                 have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                                 have q62 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q59 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q25) q61
                                 have q63 := RankCircuits.Cash.Proof.preB q25 _ _ _ 3125 3125 q24
                                 have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
                                 have q65 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q62 q64
                                 have q66 := RankCircuits.Cash.Proof.preB q25 _ _ _ 6250 6250 q24
                                 have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
                                 have q68 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q65 q67
                                 have q69 := RankCircuits.Cash.Proof.preB q25 _ _ _ 12500 12500 q24
                                 have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
                                 have q71 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q68 q70
                                 have q72 := RankCircuits.Cash.Proof.preB q25 _ _ _ 25000 25000 q24
                                 have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
                                 have q74 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q71 q73
                                 have q75 := RankCircuits.Cash.Proof.preB q25 _ _ _ 50000 50000 q24
                                 have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
                                 have q77 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q74 q76
                                 let q78 := q25 ^ 100000
                                 let q79 := q78⁻¹
                                 have q80 := RankCircuits.Cash.Proof.invOther _ _ _ _ q77 q77 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q79)
                                 have q81 := RankCircuits.Cash.L.linkGiven _ _ _ q80 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                 have q83 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q78)
                                 have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre q25 100000 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q90 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q25 100000 RankCircuits.Cash.Proof.eps))
                                 have q91 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q77 q89) q90
                                 have q114 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q25 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q25)
                                   (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q15) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (Stage.s_rule p))
                                 have q116 := fun (q113 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q26 1 1 _ (RankCircuits.Cash.L.packD _ _ q114) (RankCircuits.Cash.L.packD _ _ q114) q113 rfl
                                 have q118 := fun (q112 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ 1 _ (RankCircuits.Cash.L.refute _ _ q116) (RankCircuits.Cash.L.packD _ _ q114) q112 rfl
                                 have q120 := fun (q111 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ _ _ (RankCircuits.Cash.L.refute _ _ q118) (RankCircuits.Cash.L.refute _ _ q118) q111 rfl
                                 have q122 := fun (q110 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 12 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _ (RankCircuits.Cash.L.refute _ _ q120) (RankCircuits.Cash.L.refute _ _ q120) q110 rfl
                                 have q124 := fun (q109 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 24 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ _ _ (RankCircuits.Cash.L.refute _ _ q122) (RankCircuits.Cash.L.refute _ _ q122) q109 rfl
                                 have q126 := fun (q108 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 48 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q36 _ _ _ (RankCircuits.Cash.L.refute _ _ q124) (RankCircuits.Cash.L.refute _ _ q124) q108 rfl
                                 have q128 := fun (q107 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 96 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q38 _ _ _ (RankCircuits.Cash.L.refute _ _ q126) (RankCircuits.Cash.L.refute _ _ q126) q107 rfl
                                 have q130 := fun (q106 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 97 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q40 _ 1 _ (RankCircuits.Cash.L.refute _ _ q128) (RankCircuits.Cash.L.packD _ _ q114) q106 rfl
                                 have q132 := fun (q105 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 194 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q42 _ _ _ (RankCircuits.Cash.L.refute _ _ q130) (RankCircuits.Cash.L.refute _ _ q130) q105 rfl
                                 have q134 := fun (q104 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 195 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q44 _ 1 _ (RankCircuits.Cash.L.refute _ _ q132) (RankCircuits.Cash.L.packD _ _ q114) q104 rfl
                                 have q136 := fun (q103 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 390 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q47 _ _ _ (RankCircuits.Cash.L.refute _ _ q134) (RankCircuits.Cash.L.refute _ _ q134) q103 rfl
                                 have q138 := fun (q102 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 780 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q50 _ _ _ (RankCircuits.Cash.L.refute _ _ q136) (RankCircuits.Cash.L.refute _ _ q136) q102 rfl
                                 have q140 := fun (q101 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 781 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q52 _ 1 _ (RankCircuits.Cash.L.refute _ _ q138) (RankCircuits.Cash.L.packD _ _ q114) q101 rfl
                                 have q142 := fun (q100 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 1562 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q55 _ _ _ (RankCircuits.Cash.L.refute _ _ q140) (RankCircuits.Cash.L.refute _ _ q140) q100 rfl
                                 have q144 := fun (q99 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 3124 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q58 _ _ _ (RankCircuits.Cash.L.refute _ _ q142) (RankCircuits.Cash.L.refute _ _ q142) q99 rfl
                                 have q146 := fun (q98 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 3125 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q61 _ 1 _ (RankCircuits.Cash.L.refute _ _ q144) (RankCircuits.Cash.L.packD _ _ q114) q98 rfl
                                 have q148 := fun (q97 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 6250 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q64 _ _ _ (RankCircuits.Cash.L.refute _ _ q146) (RankCircuits.Cash.L.refute _ _ q146) q97 rfl
                                 have q150 := fun (q96 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 12500 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q67 _ _ _ (RankCircuits.Cash.L.refute _ _ q148) (RankCircuits.Cash.L.refute _ _ q148) q96 rfl
                                 have q152 := fun (q95 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 25000 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q70 _ _ _ (RankCircuits.Cash.L.refute _ _ q150) (RankCircuits.Cash.L.refute _ _ q150) q95 rfl
                                 have q154 := fun (q94 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 50000 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q73 _ _ _ (RankCircuits.Cash.L.refute _ _ q152) (RankCircuits.Cash.L.refute _ _ q152) q94 rfl
                                 have q156 := fun (q93 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 100000 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q76 _ _ _ (RankCircuits.Cash.L.refute _ _ q154) (RankCircuits.Cash.L.refute _ _ q154) q93 rfl
                                 have q157 := RankCircuits.Cash.L.negD _ _ _ q89 (RankCircuits.Cash.L.refute _ _ q156)
                                 have q159 := fun (q88 : q78 ≤ 0) => have q92 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q91 q88 :); have q158 := (RankCircuits.Cash.L.intersect _ 5 2
                                   (RankCircuits.Cash.L.packD _ _ q92) q157 :); (RankCircuits.Cash.L.botD _ q158 :)
                                 have q160 := fun (q82 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q79 1 RankCircuits.Cash.Proof.eps)) 6) => have q87 := (fun (q84 : 0 < q79) =>
                                   have q85 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q79 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q79)
                                   (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q15) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q84 :); have q86 := (RankCircuits.Cash.L.intersect _ 1 _
                                   (RankCircuits.Cash.L.packD _ _ q85) q82 :); (RankCircuits.Cash.L.botD _ q86 :) :); (Or.elim (And.left (And.right q83)) q87 q159 :)
                                 have q161 := @RankCircuits.Cash.Proof.normAtom ℝ q2 ((Stage.e p).zmin)
                                 have q162 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre q79 1 RankCircuits.Cash.Proof.eps)
                                 have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q162 (@Eq.refl Bool true)
                                 have q164 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.normAtom ℝ q2 q79) q163
                                 have q165 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 1 q78) q164
                                 have q166 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre q79 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q167 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q161 (RankCircuits.Cash.Proof.normNeg _ _ _ q165 q166) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q168 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q167 (Stage.zmin_rule p)
                                 have q169 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps))
                                 have q170 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre q79 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q171 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps))
                                 have q172 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q170 q171
                                 have q173 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log q78⁻¹) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q174 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                   (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps))
                                 have q175 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q173 q174
                                 have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log q78⁻¹) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                   (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q178 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q176 q177 q15
                                 have q179 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log q78⁻¹) 1 RankCircuits.Cash.Proof.eps))
                                   (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                   (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps)))
                                 have q181 := fun (q23 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps)) 6) =>
                                   RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q169 q81 q172 q175 _ _ 5 7 q23 (RankCircuits.Cash.L.refute _ _ q160) (RankCircuits.Cash.L.packD _ _ q168) (RankCircuits.Cash.L.negD _ _ _ q178 q179)
                                   (@Eq.refl Bool true)
                                 have q183 := fun (q5 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (lift j) 1 (RankCircuits.Cash.Proof.pre
                                   (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps))) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preL ℝ _ _ _ _ _ 1
                                   (@RankCircuits.Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (RankCircuits.Cash.L.refute _ _ q22) (RankCircuits.Cash.L.refute _ _ q181) q5 rfl
                                 have q184 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q185 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q186 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (Q j)) q185
                                 have q187 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                 have q188 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q186 q187
                                 have q191 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps)
                                 have q192 := RankCircuits.Cash.Proof.preL (lift j) _ _ _ 1 q191
                                 have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q192 rfl
                                 have q194 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (lift j)) q161 q193
                                 have q195 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q194 q186 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q196 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q195 (@Q_eq p j)
                                 have q197 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (lift j) 1 (RankCircuits.Cash.Proof.pre
                                   (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps)))
                                 have q198 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (lift j) 1 (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps)))
                                 have q199 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q184 q198
                                 have q200 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q201 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                   (RankCircuits.Cash.Proof.pre (lift j) 1 (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps)))) 1 RankCircuits.Cash.Proof.eps))
                                 have q202 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q200 q201
                                 have q203 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q204 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (lift j) 1
                                   (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps)))) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q205 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q203 q204 q15
                                 have q206 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨1, 0, 0⟩ q3)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                   (RankCircuits.Cash.Proof.pre (lift j) 1 (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps)))) 1 RankCircuits.Cash.Proof.eps)))
                                 have q208 := fun (q1 : ¬Q j ≠ 0) => have q189 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q188 (Classical.byContradiction q1) :);
                                   have q190 := (RankCircuits.Cash.L.negD _ _ 4 q184 (RankCircuits.Cash.L.packD _ _ q189) :);
                                   (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q197 q4 q199 q202 _ 4 4 7 (RankCircuits.Cash.L.refute _ _ q183) q190 (RankCircuits.Cash.L.packD _ _ q196) (RankCircuits.Cash.L.negD _ _ _ q205 q206)
                                      (@Eq.refl Bool true) :)
                                 exact Classical.byContradiction q208)]
  refine ⟨by (set_option backward.isDefEq.respectTransparency false in
              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
              let q3 := Bobbin.jump (hall j x) (attic (next j h) fun x_1 => x_1 = x)
              let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
              have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
              have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
              have q7 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
              have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q7 rfl
              have q9 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q8
              have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 1⟩) (⟨5, 0, 1⟩) q7 rfl
              have q11 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 5) q9 q10
              have q12 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 5 2) q11
              let q13 := Shape.P (Node.s x).toShape
              let q14 := RankCircuits.Cash.Proof.pre q13 1 RankCircuits.Cash.Proof.eps
              have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
              have q16 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q13) q15
              let q17 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14
              have q18 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨5, 0, 1⟩ RankCircuits.Cash.Proof.eps) q17
              have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q12 q16 q18
              have q20 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q19 (And.right (@Shape.P_rule p ((Node.s x).toShape)))
              have q21 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 4⟩) rfl
              have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨5, 0, 1⟩) (⟨2, 0, 4⟩) (⟨1, 0, 0⟩) q7 rfl
              have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 4⟩) (⟨0, 2, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q14) rfl
              have q24 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q22 q23 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
              have q25 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q20 q21 q24
              let q27 := q13⁻¹
              have q29 := fun (q26 : 0 < q27) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q27 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q27)
                (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q26
              have q31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q16 (@RankCircuits.Cash.Proof.azl ℝ q4 q17)
              have q33 := fun (q30 : q13 ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q31 q30
              have q34 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q4 q13)
              have q36 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
              have q37 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨3, 0, 1⟩) rfl
              have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨3, 0, 1⟩) q7 rfl
              have q39 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q36 q37 q38
              have q40 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
              have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 1⟩) (⟨3, 0, 1⟩) q7 rfl
              have q42 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 3) q9 q41
              have q43 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 3 2) q42
              have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
              have q45 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q13) (RankCircuits.Cash.Proof.normNeg _ _ _ q43 q44) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
              have q46 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q45 (And.left (@Shape.P_rule p ((Node.s x).toShape)))
              have q47 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q39 q46 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q44 (@RankCircuits.Cash.Proof.azl ℝ _ _))
              have q48 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
              have q50 := fun (q35 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q17) => have q49 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q35 q47 q48 :);
                (RankCircuits.Cash.Proof.hfalse q49 :)
              have q51 := Or.resolve_right (Or.imp q29 q33 (And.left (And.right q34))) q50
              let q52 := RankCircuits.Cash.Proof.pre q27 1 RankCircuits.Cash.Proof.eps
              have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q52) (@Eq.refl Bool true)
              have q54 := RankCircuits.Cash.Proof.preL q13 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q52)
              have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 4⟩) (⟨1, 0, 0⟩) (⟨0, 2, 4⟩) q54 rfl
              let q56 := RankCircuits.Cash.Proof.pre q13 1 q52
              have q57 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q52) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 4⟩ q56)
              have q58 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q53 q55 q57
              have q59 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q25 q51 q58
              have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q52) rfl
              let q61 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q52
              have q62 := @RankCircuits.Cash.Proof.normMul ℝ _ 4 q27 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q52) q61 (@RankCircuits.Cash.Proof.normNat ℝ q4 4)
                (@RankCircuits.Cash.Proof.normAtom ℝ q4 q27) q60
              have q63 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 4 q13) q62
              let q64 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
              have q65 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64)
              have q66 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q65
              have q67 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
              have q68 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
              have q69 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
              have q70 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64) (RankCircuits.Cash.Proof.leaf
                ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q64) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q67 q68 q69
              have q71 := @RankCircuits.Cash.Proof.ajs ℝ q4 q61 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
              have q72 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q61) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q64)
              have q73 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q63 (RankCircuits.Cash.Proof.normNeg _ _ _ q66 q70) (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q71 q72)
              have q74 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q73 eq
              have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 24⟩) (⟨8, 0, 24⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q64) (@Eq.refl Bool true)
              have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 24⟩) (⟨8, 0, 24⟩) q7 rfl
              have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨0, 8, 24⟩) (⟨0, 32, 24⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q52) (@Eq.refl Bool true)
              let q78 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 24⟩ q52
              have q79 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 24⟩ RankCircuits.Cash.Proof.eps) q78
              have q80 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q76 q77 q79
              let q81 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 24⟩ q64
              have q82 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨8, 0, 24⟩ RankCircuits.Cash.Proof.eps) q78) q81
              have q83 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q80 q75 q82
              have q84 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨7, 0, 24⟩) rfl
              have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7, 0, 24⟩) (⟨7, 0, 24⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q52) rfl
              have q86 := @RankCircuits.Cash.Proof.hmul ℝ _ RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q52) (RankCircuits.Cash.Proof.leaf ⟨7, 0, 24⟩ RankCircuits.Cash.Proof.eps)
                (RankCircuits.Cash.Proof.leaf ⟨7, 0, 24⟩ q52) q51 q84 q85
              have q87 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q52 (⟨7, 0, 24⟩) (⟨0, 32, 24⟩) (⟨0, 1, 0⟩) rfl
              let q88 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q52
              have q89 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 24⟩ RankCircuits.Cash.Proof.eps) q88
              have q90 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨8, 0, 24⟩ RankCircuits.Cash.Proof.eps) q88) q81
              have q91 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q87 q89) q90
              have q92 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q86 (RankCircuits.Cash.Proof.heqMul _ _ _ q74 q83) q91
              have q95 := fun (q93 : q13 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q31 q93
              have q97 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
              have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
              have q99 := @RankCircuits.Cash.Proof.normMul ℝ _ q13 q27 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q52) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q56)
                (@RankCircuits.Cash.Proof.normAtom ℝ q4 q13) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q27) q98
              have q100 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q56)
              have q101 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q99 q97) q100
              have q103 := fun (q96 : q13 * q27 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q101 q96
              have q104 := Or.imp q95 q103 (And.right (And.right (And.right q34)))
              have q107 := fun (q105 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q17) => RankCircuits.Cash.Proof.hfalse (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ q17 _ _ q105 q47 q48)
              have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 4⟩) (⟨0, 2, 4⟩) q7 rfl
              have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 4⟩) (⟨2, 0, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q56) (@Eq.refl Bool true)
              let q110 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 4⟩ q56
              have q111 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 4⟩ RankCircuits.Cash.Proof.eps) q110
              have q112 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q108 q109 q111
              have q113 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q104 q107) q112
              have q114 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨8, 0, 24⟩) (⟨0, 2, 4⟩) (⟨0, 2, 24⟩) rfl
              have q115 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 24⟩ RankCircuits.Cash.Proof.eps) q88
              let q116 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 24⟩ RankCircuits.Cash.Proof.eps) q88
              have q117 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨8, 0, 24⟩ RankCircuits.Cash.Proof.eps) q88 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 4⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                ⟨0, 2, 24⟩ RankCircuits.Cash.Proof.eps) q116 q114 q115
              have q118 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q117 (@RankCircuits.Cash.Proof.aj ℝ q4 q116 q110)
              have q119 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q116 q110) q81
              have q120 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q118 q119
              have q121 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q92 q113 q120
              have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) q7 rfl
              have q123 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 4) q122
              have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) q7 rfl
              have q125 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q123 q124
              have q126 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 1 4) q125
              have q127 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q126 (@RankCircuits.Cash.Proof.normNeg ℝ _ q3 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q68) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
              have q129 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨8, 0, 24⟩) rfl
              have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨8, 0, 24⟩) (⟨2, 0, 24⟩) q7 rfl
              have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 24⟩) (⟨0, 8, 24⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q64) rfl
              have q132 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 24⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 8, 24⟩ q64)
              have q133 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q130 q131 q132
              have q135 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q64 (⟨8, 0, 24⟩) (⟨0, 8, 24⟩) rfl
              have q136 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 2, 24⟩) (⟨2, 0, 24⟩) rfl
              have q137 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 24⟩ RankCircuits.Cash.Proof.eps) q88 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 24⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q88 q136
                (@RankCircuits.Cash.Proof.azl ℝ q4 q88)
              have q138 := @RankCircuits.Cash.Proof.left0 ℝ _ q116 q110 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 24⟩ RankCircuits.Cash.Proof.eps) q88 (RankCircuits.Cash.Proof.node q88 q110) q137 (@RankCircuits.Cash.Proof.aj ℝ q4 q88 q110)
              have q139 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.node q88 q110)
              have q140 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q138 q135 q139
              have q143 := fun (q1 : ¬1 / 4 ≤ q3) => have q128 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q127 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                have q134 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q128 q129 q133 :); have q141 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q121 q134 q140 :);
                have q142 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q59 q141 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q88 q110 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q52 _ _
                (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q56 _ _ (@Eq.refl Bool true)) q69) :); (RankCircuits.Cash.Proof.hfalse q142 :)
              exact Classical.byContradiction q143), by (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 := Bobbin.jump (hall j x) (attic (next j h) fun x_1 => x_1 = x)
                                                         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                         let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                         let q5 := Shape.P (Node.s x).toShape
                                                         have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                         have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         have q8 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                                         have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q8 rfl
                                                         have q10 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q9
                                                         have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 1⟩) (⟨3, 0, 1⟩) q8 rfl
                                                         have q12 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 3) q10 q11
                                                         have q13 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 3 2) q12
                                                         have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                                                         have q15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q14)
                                                           (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                         have q16 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q15 (And.left (@Shape.P_rule p ((Node.s x).toShape)))
                                                         have q17 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 2⟩) rfl
                                                         have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 3, 1⟩) (⟨2, 0, 2⟩) (⟨0, 1, 0⟩) q8 rfl
                                                         let q19 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
                                                         have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 2⟩) (⟨2, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q19) rfl
                                                         have q21 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q18 q20 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                         have q22 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q16 q17 q21
                                                         have q23 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
                                                         have q24 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨11, 0, 3⟩) rfl
                                                         have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 3⟩) (⟨11, 0, 3⟩) q8 rfl
                                                         have q26 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q23 q24 q25
                                                         have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                         let q28 := q5⁻¹
                                                         let q29 := RankCircuits.Cash.Proof.pre q28 1 RankCircuits.Cash.Proof.eps
                                                         have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q29) (@Eq.refl Bool true)
                                                         have q31 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 4) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q28) q30
                                                         have q32 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 4 q5) q31
                                                         let q33 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                                         have q34 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q33)
                                                         have q35 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q34
                                                         have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q38 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                                         have q39 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q33)
                                                           (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                           ⟨0, 1, 0⟩ q33) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q36 q37 q38
                                                         let q40 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q29
                                                         have q41 := @RankCircuits.Cash.Proof.ajs ℝ q4 q40 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                         have q42 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q40) (RankCircuits.Cash.Proof.leaf
                                                           ⟨0, 1, 0⟩ q33)
                                                         have q43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q32 (RankCircuits.Cash.Proof.normNeg _ _ _ q35 q39) (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q41 q42)
                                                         have q44 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q43 eq
                                                         have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q33) (@Eq.refl Bool true)
                                                         have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) q8 rfl
                                                         have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q29) (@Eq.refl Bool true)
                                                         let q48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                                                         have q49 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ RankCircuits.Cash.Proof.eps) q48
                                                         have q50 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q46 q47 q49
                                                         let q51 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ q33
                                                         have q52 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ RankCircuits.Cash.Proof.eps) q48) q51
                                                         have q53 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q50 q45 q52
                                                         have q54 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨11, 0, 3⟩) (⟨0, 1, 3⟩) (⟨5, 0, 1⟩) rfl
                                                         have q55 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨5, 0, 1⟩ RankCircuits.Cash.Proof.eps) q48
                                                         let q56 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨5, 0, 1⟩ RankCircuits.Cash.Proof.eps) q48
                                                         have q57 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ RankCircuits.Cash.Proof.eps) q48 (RankCircuits.Cash.Proof.leaf
                                                           ⟨11, 0, 3⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨5, 0, 1⟩ RankCircuits.Cash.Proof.eps) q56 q54 q55
                                                         have q58 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q57 (@RankCircuits.Cash.Proof.aj ℝ q4 q56 q51)
                                                         have q59 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q26 (RankCircuits.Cash.Proof.heqMul _ _ _ q44 q53) q58
                                                         have q60 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                         have q61 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 10) q60
                                                         have q62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q61 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                         have q64 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 3⟩) rfl
                                                         have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 3⟩) (⟨0, 5, 1⟩) q8 rfl
                                                         have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q33) rfl
                                                         have q67 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 5, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q33)
                                                         have q68 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q65 q66 q67
                                                         have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q29) rfl
                                                         have q72 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q29)
                                                         have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 2⟩) (⟨1, 0, 0⟩) (⟨2, 0, 2⟩) q72 rfl
                                                         let q74 := RankCircuits.Cash.Proof.pre q5 1 q29
                                                         have q75 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q29) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 2⟩ q74)
                                                         have q76 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q71 q73 q75
                                                         have q78 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨25, 0, 11⟩) rfl
                                                         have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨25, 0, 11⟩) (⟨25, 0, 11⟩) q8 rfl
                                                         have q80 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q23 q78 q79
                                                         have q81 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨25, 0, 11⟩) (⟨0, 1, 3⟩) (⟨11, 0, 5⟩) rfl
                                                         have q82 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨11, 0, 5⟩ RankCircuits.Cash.Proof.eps) q48
                                                         have q83 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ RankCircuits.Cash.Proof.eps) q48 (RankCircuits.Cash.Proof.leaf
                                                           ⟨25, 0, 11⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨11, 0, 5⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                           ⟨11, 0, 5⟩ RankCircuits.Cash.Proof.eps) q48) q81 q82
                                                         have q84 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨11, 0, 5⟩ RankCircuits.Cash.Proof.eps) q48) q51
                                                         have q85 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q80 (RankCircuits.Cash.Proof.heqMul _ _ _ q44 q53) (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q83 q84)
                                                         have q87 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q88 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q87
                                                         let q89 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q19
                                                         have q90 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q88 (@RankCircuits.Cash.Proof.azl ℝ q4 q89)
                                                         have q92 := fun (q86 : q5 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q90 q86
                                                         have q94 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
                                                         have q96 := @RankCircuits.Cash.Proof.normMul ℝ _ q5 q28 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19) q48 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q74)
                                                           (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q28) q95
                                                         have q97 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q74)
                                                         have q98 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q96 q94) q97
                                                         have q100 := fun (q93 : q5 * q28 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q98 q93
                                                         have q101 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q4 q5)
                                                         have q102 := Or.imp q92 q100 (And.right (And.right (And.right q101)))
                                                         have q104 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q105 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨3, 0, 1⟩) rfl
                                                         have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨3, 0, 1⟩) q8 rfl
                                                         have q107 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q23 q105 q106
                                                         have q108 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q107 q16 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q14 (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                                         have q110 := fun (q103 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q89) =>
                                                           have q109 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q103 q108 q104 :); (RankCircuits.Cash.Proof.hfalse q109 :)
                                                         have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 2⟩) (⟨2, 0, 2⟩) q8 rfl
                                                         have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q74) (@Eq.refl Bool true)
                                                         let q113 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 2⟩ q74
                                                         have q114 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 2⟩ RankCircuits.Cash.Proof.eps) q113
                                                         have q115 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q111 q112 q114
                                                         have q116 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q102 q110) q115
                                                         have q117 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨11, 0, 5⟩) (⟨2, 0, 2⟩) (⟨5, 0, 1⟩) rfl
                                                         have q118 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨2, 0, 2⟩ RankCircuits.Cash.Proof.eps) q113 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                           ⟨11, 0, 5⟩ RankCircuits.Cash.Proof.eps) q48) q56 (RankCircuits.Cash.Proof.node q56 q113) (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q117 q55)
                                                           (@RankCircuits.Cash.Proof.aj ℝ q4 q56 q113)
                                                         have q119 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q56 q113) q51
                                                         have q120 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q118 q119
                                                         have q121 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q85 q116 q120
                                                         have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q33 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                                         have q123 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨5, 0, 1⟩) (⟨0, 5, 1⟩) rfl
                                                         have q124 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨5, 0, 1⟩ RankCircuits.Cash.Proof.eps) q48 (RankCircuits.Cash.Proof.leaf
                                                           ⟨0, 5, 1⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q48 q123 (@RankCircuits.Cash.Proof.azl ℝ q4 q48)
                                                         have q125 := @RankCircuits.Cash.Proof.left0 ℝ _ q56 q113 (RankCircuits.Cash.Proof.leaf ⟨0, 5, 1⟩ RankCircuits.Cash.Proof.eps) q48 (RankCircuits.Cash.Proof.node q48 q113) q124
                                                           (@RankCircuits.Cash.Proof.aj ℝ q4 q48 q113)
                                                         have q126 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.node q48 q113)
                                                         have q127 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q125 q122 q126
                                                         have q130 := fun (q1 : ¬q2 ≤ 10) => have q63 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q62 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                           have q69 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q63 q64 q68 :);
                                                           have q70 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q59 q69 (@RankCircuits.Cash.Proof.both ℝ _ q56 q51 _ _ q48 _ q48
                                                           (@RankCircuits.Cash.Proof.left0 ℝ _ _ q48 _ _ q48 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q48))
                                                           (@RankCircuits.Cash.Proof.cLeaf ℝ _ q33 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q48)) :);
                                                           have q77 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q22 q70 q76 :);
                                                           have q128 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q121 q69 q127 :);
                                                           have q129 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q77 q128 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q48 q113 _ _ _
                                                           (@RankCircuits.Cash.Proof.cLeaf ℝ _ q29 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q74 _ _ (@Eq.refl Bool true)) q38) :); (RankCircuits.Cash.Proof.hfalse q129 :)
                                                         exact Classical.byContradiction q130),?_,?_⟩
  · change |(j.next h).paint 1 - x.s.paint 1| = 1; simp
  rw [eq]
  change Close _ ((Nat.card (j.ground x) : ℝ) * _) (Nat.card ((j.next h).roof (· = x)))
  rw [roof_card,shareCount_eq,ground_card,next_echo,div_pow]
  rw [show j.echo * (p.copies : ℝ) * (4^8 / x.s.P^8) = ((4:ℝ)^8*j.echo) * (p.copies / x.s.P^8) by
    show j.echo * (p.copies : ℝ) * (4^8 / x.s.P^8) = _
    ring]
  exact (x.s.shares_close.symm.widen (by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := (Stage.e p).s
                                          let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                          let q5 : ℝ := Nat.cast (Stage.A p)
                                          let q6 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
                                          let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                          let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
                                          let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                          have q10 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q7
                                          have q11 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
                                          have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q13 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.azl ℝ q4 q7)
                                          have q14 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
                                          have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q18 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q17
                                          have q19 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                          have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q18 q19
                                          let q23 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 500 RankCircuits.Cash.Proof.eps)
                                          have q24 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q23
                                          have q26 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                          have q27 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 250 250 q26
                                          have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                                          have q30 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 125 125 q26
                                          have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                                          have q33 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 124 1 q26
                                          have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                          have q36 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 62 62 q26
                                          have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                                          have q39 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 31 31 q26
                                          have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
                                          have q42 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 30 1 q26
                                          have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                                          have q45 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 15 15 q26
                                          have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                                          have q48 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 14 1 q26
                                          have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                                          have q51 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 7 7 q26
                                          have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
                                          have q54 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 1 q26
                                          have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                                          have q57 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q26
                                          have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
                                          have q60 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q26
                                          have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                                          have q63 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q26
                                          have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
                                          let q66 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps)
                                          have q67 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q66
                                          let q69 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                                          let q70 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q69
                                          have q71 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q70
                                          have q72 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                          have q73 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨16, 0, 0⟩) rfl
                                          have q74 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                                          have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q26 rfl
                                          have q76 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                          have q77 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
                                          have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q26 rfl
                                          have q79 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                          have q80 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q72 q72 q74 q74 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q26 rfl)
                                            (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q72 q72 q74 q74 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q26 rfl)
                                            (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q77 q77 q78 q79
                                          have q81 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q80 q72 q73 q74 q75 q76
                                          have q82 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨32, 0, 0⟩) rfl
                                          have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q26 rfl
                                          have q84 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                          have q85 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q81 q81 q82 q82 q83 q84
                                          have q86 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1024, 0, 0⟩) rfl
                                          have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q26 rfl
                                          have q88 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                          have q89 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q85 q85 q86 q86 q87 q88
                                          have q90 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1048576, 0, 0⟩) rfl
                                          have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q26 rfl
                                          have q92 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                          have q93 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q89 q89 q90 q90 q91 q92
                                          have q94 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                          have q95 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q94 (@RankCircuits.Cash.Proof.azl ℝ q4 q70)
                                          have q96 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1099511627776, 0, 0⟩) rfl
                                          have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q26 rfl
                                          have q98 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q96 q97 (RankCircuits.Cash.L.packD _ _ q14)
                                          have q99 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1099511627775⟩) rfl
                                          have q100 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast p.n)
                                          have q101 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2)
                                          have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q26 rfl
                                          have q103 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q101 q102
                                          have q104 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q103 q78
                                          have q105 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q104 (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q75
                                          have q106 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q105 q83
                                          have q107 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q106 q87
                                          have q108 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q107 q91
                                          have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                          have q110 := @RankCircuits.Cash.Proof.ajs ℝ q4 q70 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                                          have q111 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q100 (RankCircuits.Cash.Proof.normNeg _ _ _ q108 q109) q110
                                          have q112 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q111 (Stage.lower p)
                                          have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q114 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                          have q115 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q94 q113 q114
                                          have q116 := RankCircuits.Cash.L.negD _ _ 5 q115 (RankCircuits.Cash.L.packD _ _ q112)
                                          have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q26 rfl
                                          have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q69) rfl
                                          have q119 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q117 q118 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q120 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q99 q119 q116
                                          have q121 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q69 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                          have q123 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q121 q122 q114
                                          have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q26 rfl
                                          have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q69) rfl
                                          have q126 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q70
                                          have q127 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q124 q125 q126
                                          have q128 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q96 q127 (RankCircuits.Cash.L.negD _ _ _ q123 q120)
                                          have q129 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨40, 0, 0⟩) rfl
                                          have q130 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                          have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) q130 rfl
                                          let q132 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q70) 1 RankCircuits.Cash.Proof.eps
                                          have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 39⟩) (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q132) (@Eq.refl Bool true)
                                          let q134 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q132
                                          have q135 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q134
                                          have q136 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q131 q133 q135
                                          have q137 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q138 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q132 (⟨0, 1, 39⟩) (⟨1, 0, 39⟩) rfl
                                          have q139 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 39⟩ q132) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                            (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                            ⟨1, 0, 39⟩ q132) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q137 q138 q114
                                          have q140 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 39⟩ q132))
                                          have q141 := RankCircuits.Cash.L.posScaleD _ _ _ 7 q129 q136 (RankCircuits.Cash.L.negD _ _ _ q139 q140)
                                          have q143 := fun (q68 : RankCircuits.Cash.L.D q70 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q71 q93 q95 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                            (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) _ _ _ _ q68 q98 q128 q141 rfl
                                          have q144 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Stage.N p)
                                          have q145 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q146 := @RankCircuits.Cash.Proof.aj ℝ q4 q70 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps))
                                          have q147 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q100 (RankCircuits.Cash.Proof.normNeg _ _ _ q144 q145) q146
                                          have q148 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q147 (Stage.cast_N p)
                                          have q149 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q150 := @RankCircuits.Cash.Proof.left1 ℝ _ q70 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                            (Stage.N p) 1 RankCircuits.Cash.Proof.eps)) q66 RankCircuits.Cash.Proof.z q70 q149 (@RankCircuits.Cash.Proof.azr ℝ q4 q70)
                                          let q151 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q66) 1 RankCircuits.Cash.Proof.eps
                                          have q152 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q151 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q153 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q152 (@RankCircuits.Cash.Proof.azr ℝ q4 q134)
                                          have q154 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node q134 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q151))
                                          have q156 := fun (q65 : RankCircuits.Cash.L.D q66 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q71 q67 q150 q153 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q143) q65
                                            (RankCircuits.Cash.L.packD _ _ q148) q154 (@Eq.refl Bool true)
                                          have q158 := fun (q62 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q64 _ _ _ (RankCircuits.Cash.L.refute _ _ q156) (RankCircuits.Cash.L.refute _ _ q156) q62 rfl
                                          have q160 := fun (q59 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q61 _ _ _ (RankCircuits.Cash.L.refute _ _ q158) (RankCircuits.Cash.L.refute _ _ q156) q59 rfl
                                          have q162 := fun (q56 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q58 _ _ _ (RankCircuits.Cash.L.refute _ _ q160) (RankCircuits.Cash.L.refute _ _ q160) q56 rfl
                                          have q164 := fun (q53 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 7 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q55 _ _ _ (RankCircuits.Cash.L.refute _ _ q162) (RankCircuits.Cash.L.refute _ _ q156) q53 rfl
                                          have q166 := fun (q50 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 14 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q52 _ _ _ (RankCircuits.Cash.L.refute _ _ q164) (RankCircuits.Cash.L.refute _ _ q164) q50 rfl
                                          have q168 := fun (q47 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 15 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q49 _ _ _ (RankCircuits.Cash.L.refute _ _ q166) (RankCircuits.Cash.L.refute _ _ q156) q47 rfl
                                          have q170 := fun (q44 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 30 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q46 _ _ _ (RankCircuits.Cash.L.refute _ _ q168) (RankCircuits.Cash.L.refute _ _ q168) q44 rfl
                                          have q172 := fun (q41 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 31 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q43 _ _ _ (RankCircuits.Cash.L.refute _ _ q170) (RankCircuits.Cash.L.refute _ _ q156) q41 rfl
                                          have q174 := fun (q38 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 62 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q40 _ _ _ (RankCircuits.Cash.L.refute _ _ q172) (RankCircuits.Cash.L.refute _ _ q172) q38 rfl
                                          have q176 := fun (q35 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 124 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q37 _ _ _ (RankCircuits.Cash.L.refute _ _ q174) (RankCircuits.Cash.L.refute _ _ q174) q35 rfl
                                          have q178 := fun (q32 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 125 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ _ _ (RankCircuits.Cash.L.refute _ _ q176) (RankCircuits.Cash.L.refute _ _ q156) q32 rfl
                                          have q180 := fun (q29 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 250 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q31 _ _ _ (RankCircuits.Cash.L.refute _ _ q178) (RankCircuits.Cash.L.refute _ _ q178) q29 rfl
                                          have q182 := fun (q25 : RankCircuits.Cash.L.D q23 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ (RankCircuits.Cash.L.refute _ _ q180) (RankCircuits.Cash.L.refute _ _ q180) q25 rfl
                                          have q183 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q144) q64
                                          have q184 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q183 q144 q61
                                          have q185 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q184 q58
                                          have q186 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q185 q144 q55
                                          have q187 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q186 q52
                                          have q188 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q187 q144 q49
                                          have q189 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q188 q46
                                          have q190 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q189 q144 q43
                                          have q191 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q190 q40
                                          have q192 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q191 q37
                                          have q193 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q192 q144 q34
                                          have q194 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q193 q31
                                          have q195 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q194 q28
                                          have q196 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q195 q18 (@RankCircuits.Cash.Proof.aj ℝ _ q23 _)
                                          have q197 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q196 (Stage.cast_A p)
                                          have q198 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q199 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q198 (@RankCircuits.Cash.Proof.azr ℝ q4 q23)
                                          have q200 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          let q201 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q23) 1 RankCircuits.Cash.Proof.eps)
                                          have q202 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q200 (@RankCircuits.Cash.Proof.azr ℝ q4 q201)
                                          let q203 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                          have q204 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node q201 q203)
                                          have q206 := fun (q22 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q24 q10 q199 q202 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q182) q22
                                            (RankCircuits.Cash.L.packD _ _ q197) q204 (@Eq.refl Bool true)
                                          have q207 := @RankCircuits.Cash.L.weaken ℝ _ q7 1 3 rfl (RankCircuits.Cash.L.refute _ _ q206)
                                          have q209 := fun (q16 : q5 = 0) => have q21 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q20 q16 :); have q208 := (RankCircuits.Cash.L.intersect _ 4 3
                                            (RankCircuits.Cash.L.packD _ _ q21) (RankCircuits.Cash.L.negD _ _ _ q17 q207) :); (RankCircuits.Cash.L.botD _ q208 :)
                                          have q215 := fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6)) 1) =>
                                            have q213 := (fun (q210 : 1 ≤ q5) => have q211 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q5 _ q7 _ _
                                            (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) q121) (@RankCircuits.Cash.Proof.ajs ℝ _ q7 _)) q210 :);
                                            have q212 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q211) (@RankCircuits.Cash.L.negD ℝ _ _ _ 1
                                            (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q7 _ _ _ q121 q198 q114) q15) :); (RankCircuits.Cash.L.botD _ q212 :) :); (Or.elim (RankCircuits.Cash.L.Rules.natGap (Stage.A p)) q209 q213 :)
                                          have q216 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q121 q198 q114
                                          have q217 := RankCircuits.Cash.L.negD _ _ _ q216 (RankCircuits.Cash.L.refute _ _ q215)
                                          have q219 := fun (q3 : RankCircuits.Cash.L.D q9 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q10 q11 q13 (@RankCircuits.Cash.Proof.azr ℝ q4 q9) _ 1 5 _ (@RankCircuits.Cash.L.topD ℝ q4 q7)
                                            (RankCircuits.Cash.L.packD _ _ q14) q217 q3 rfl
                                          have q220 := @RankCircuits.Cash.L.unpackD ℝ q4 q9 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q219)
                                          have q221 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
                                          let q222 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 3125 RankCircuits.Cash.Proof.eps)
                                          have q223 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q222
                                          let q224 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 6250 RankCircuits.Cash.Proof.eps)
                                          have q225 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q224
                                          have q226 := RankCircuits.Cash.Proof.preB p.L _ _ _ 3125 3125 q26
                                          have q227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q226 rfl
                                          let q228 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q222) 1 RankCircuits.Cash.Proof.eps
                                          have q229 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q228 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q230 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q228 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q231 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q224) 1 RankCircuits.Cash.Proof.eps
                                          have q232 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q231)
                                          have q233 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q230 q232
                                          have q234 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q223 q225 q227 q229 q233
                                          have q235 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q231 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q236 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q228) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q231) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q228)
                                            (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q231) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q230 q235 q114
                                          have q237 := RankCircuits.Cash.L.negD _ _ 4 q236 (RankCircuits.Cash.L.packD _ _ q234)
                                          have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q228) (@Eq.refl Bool true)
                                          have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q231) (@Eq.refl Bool true)
                                          let q240 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q228
                                          let q241 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q231
                                          have q242 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q238 q239 (@RankCircuits.Cash.Proof.aj ℝ q4 q240 q241)
                                          have q243 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q242 q237
                                          have q244 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q240 q241) RankCircuits.Cash.Proof.Kind.eq q243
                                          have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 31249999⟩) (⟨0, 1, 31249999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q228) rfl
                                          have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 31249999⟩) (⟨1, 0, 62499999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q231) rfl
                                          let q247 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 31249999⟩ q228
                                          let q248 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 62499999⟩ q231
                                          have q249 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q245 q246 (@RankCircuits.Cash.Proof.aj ℝ q4 q247 q248)
                                          let q251 := RankCircuits.Cash.Proof.pre q5 10000 RankCircuits.Cash.Proof.eps
                                          let q252 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q251
                                          let q253 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q252) 1 RankCircuits.Cash.Proof.eps
                                          let q254 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q253
                                          let q255 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps)
                                          let q256 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q255) 1 RankCircuits.Cash.Proof.eps
                                          let q257 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q256
                                          have q258 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q252
                                          have q259 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q255
                                          have q260 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q261 := @RankCircuits.Cash.Proof.left1 ℝ _ q252 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps)) q255 RankCircuits.Cash.Proof.z q252 q260
                                            (@RankCircuits.Cash.Proof.azr ℝ q4 q252)
                                          have q263 := RankCircuits.Cash.Proof.preB q5 _ _ _ 5000 5000 q26
                                          have q264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q263 rfl
                                          let q266 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 5000 RankCircuits.Cash.Proof.eps)
                                          have q267 := RankCircuits.Cash.Proof.preB q5 _ _ _ 2500 2500 q26
                                          have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q267 rfl
                                          let q270 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 2500 RankCircuits.Cash.Proof.eps)
                                          have q271 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1250 1250 q26
                                          have q272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q271 rfl
                                          let q274 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1250 RankCircuits.Cash.Proof.eps)
                                          have q275 := RankCircuits.Cash.Proof.preB q5 _ _ _ 625 625 q26
                                          have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q275 rfl
                                          let q278 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 625 RankCircuits.Cash.Proof.eps)
                                          have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 624 1 q26) rfl
                                          let q281 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 624 RankCircuits.Cash.Proof.eps)
                                          have q282 := RankCircuits.Cash.Proof.preB q5 _ _ _ 312 312 q26
                                          have q283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q282 rfl
                                          let q285 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 312 RankCircuits.Cash.Proof.eps)
                                          have q286 := RankCircuits.Cash.Proof.preB q5 _ _ _ 156 156 q26
                                          have q287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q286 rfl
                                          let q289 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 156 RankCircuits.Cash.Proof.eps)
                                          have q290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 78 78 q26) rfl
                                          let q292 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 78 RankCircuits.Cash.Proof.eps)
                                          have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 39 39 q26) rfl
                                          let q295 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 39 RankCircuits.Cash.Proof.eps)
                                          have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 38 1 q26) rfl
                                          let q298 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 38 RankCircuits.Cash.Proof.eps)
                                          have q299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 19 19 q26) rfl
                                          let q301 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 19 RankCircuits.Cash.Proof.eps)
                                          have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 18 1 q26) rfl
                                          let q304 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 18 RankCircuits.Cash.Proof.eps)
                                          have q305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 9 9 q26) rfl
                                          let q307 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 9 RankCircuits.Cash.Proof.eps)
                                          have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 8 1 q26) rfl
                                          let q310 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 8 RankCircuits.Cash.Proof.eps)
                                          have q311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 4 4 q26) rfl
                                          let q313 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 4 RankCircuits.Cash.Proof.eps)
                                          have q314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q26) rfl
                                          let q316 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 2 RankCircuits.Cash.Proof.eps)
                                          have q317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q26) rfl
                                          have q319 := fun (q315 : RankCircuits.Cash.L.D q316 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q317 _ _ _ (RankCircuits.Cash.L.refute _ _ q206) (RankCircuits.Cash.L.refute _ _ q206) q315 rfl
                                          have q321 := fun (q312 : RankCircuits.Cash.L.D q313 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q314 _ _ _ (RankCircuits.Cash.L.refute _ _ q319) (RankCircuits.Cash.L.refute _ _ q319) q312 rfl
                                          have q323 := fun (q309 : RankCircuits.Cash.L.D q310 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q311 _ _ _ (RankCircuits.Cash.L.refute _ _ q321) (RankCircuits.Cash.L.refute _ _ q321) q309 rfl
                                          have q325 := fun (q306 : RankCircuits.Cash.L.D q307 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q308 _ _ _ (RankCircuits.Cash.L.refute _ _ q323) (RankCircuits.Cash.L.refute _ _ q206) q306 rfl
                                          have q327 := fun (q303 : RankCircuits.Cash.L.D q304 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q305 _ _ _ (RankCircuits.Cash.L.refute _ _ q325) (RankCircuits.Cash.L.refute _ _ q325) q303 rfl
                                          have q329 := fun (q300 : RankCircuits.Cash.L.D q301 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q302 _ _ _ (RankCircuits.Cash.L.refute _ _ q327) (RankCircuits.Cash.L.refute _ _ q206) q300 rfl
                                          have q331 := fun (q297 : RankCircuits.Cash.L.D q298 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q299 _ _ _ (RankCircuits.Cash.L.refute _ _ q329) (RankCircuits.Cash.L.refute _ _ q329) q297 rfl
                                          have q333 := fun (q294 : RankCircuits.Cash.L.D q295 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q296 _ _ _ (RankCircuits.Cash.L.refute _ _ q331) (RankCircuits.Cash.L.refute _ _ q206) q294 rfl
                                          have q335 := fun (q291 : RankCircuits.Cash.L.D q292 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q293 _ _ _ (RankCircuits.Cash.L.refute _ _ q333) (RankCircuits.Cash.L.refute _ _ q333) q291 rfl
                                          have q337 := fun (q288 : RankCircuits.Cash.L.D q289 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q290 _ _ _ (RankCircuits.Cash.L.refute _ _ q335) (RankCircuits.Cash.L.refute _ _ q335) q288 rfl
                                          have q339 := fun (q284 : RankCircuits.Cash.L.D q285 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q287 _ _ _ (RankCircuits.Cash.L.refute _ _ q337) (RankCircuits.Cash.L.refute _ _ q337) q284 rfl
                                          have q341 := fun (q280 : RankCircuits.Cash.L.D q281 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q283 _ _ _ (RankCircuits.Cash.L.refute _ _ q339) (RankCircuits.Cash.L.refute _ _ q339) q280 rfl
                                          have q343 := fun (q277 : RankCircuits.Cash.L.D q278 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q279 _ _ _ (RankCircuits.Cash.L.refute _ _ q341) (RankCircuits.Cash.L.refute _ _ q206) q277 rfl
                                          have q345 := fun (q273 : RankCircuits.Cash.L.D q274 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q276 _ _ _ (RankCircuits.Cash.L.refute _ _ q343) (RankCircuits.Cash.L.refute _ _ q343) q273 rfl
                                          have q347 := fun (q269 : RankCircuits.Cash.L.D q270 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q272 _ _ _ (RankCircuits.Cash.L.refute _ _ q345) (RankCircuits.Cash.L.refute _ _ q345) q269 rfl
                                          have q349 := fun (q265 : RankCircuits.Cash.L.D q266 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q268 _ _ _ (RankCircuits.Cash.L.refute _ _ q347) (RankCircuits.Cash.L.refute _ _ q347) q265 rfl
                                          have q351 := fun (q262 : RankCircuits.Cash.L.D q252 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q264 _ _ _ (RankCircuits.Cash.L.refute _ _ q349) (RankCircuits.Cash.L.refute _ _ q349) q262 rfl
                                          have q352 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5)
                                          have q353 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q352 q317
                                          have q354 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q353 q314
                                          have q355 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q354 q311
                                          have q356 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q355 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q308
                                          have q357 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q356 q305
                                          have q358 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q357 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q302
                                          have q359 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q358 q299
                                          have q360 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q359 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q296
                                          have q361 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q360 q293
                                          have q362 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q361 q290
                                          have q363 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q362 q287
                                          have q364 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q363 q283
                                          have q365 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q364 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q279
                                          have q366 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q365 q276
                                          have q367 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q366 q272
                                          have q368 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q367 q268
                                          have q369 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q368 q264
                                          have q370 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q251 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q371 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) (RankCircuits.Cash.Proof.normNeg _ _ _ q369 q370) (@RankCircuits.Cash.Proof.ajs ℝ _ q255 _)
                                          have q372 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q371 (Stage.gap_A p)
                                          have q373 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q251 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q374 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q375 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q373 q374 q114
                                          have q376 := RankCircuits.Cash.L.negD _ _ 5 q375 (RankCircuits.Cash.L.packD _ _ q372)
                                          have q377 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q256 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          let q378 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q256
                                          have q379 := @RankCircuits.Cash.Proof.left1 ℝ _ q254 q257 q378 RankCircuits.Cash.Proof.z q254 q377 (@RankCircuits.Cash.Proof.azr ℝ q4 q254)
                                          have q381 := fun (q250 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q254 q257) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q258 q259 q261 q379 _ _ 6 _
                                            (RankCircuits.Cash.L.refute _ _ q351) (@RankCircuits.Cash.L.topD ℝ q4 q255) q376 q250 (@Eq.refl Bool true)
                                          have q382 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q253 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q383 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q382 q377 q114
                                          have q384 := RankCircuits.Cash.L.negD _ _ _ q383 (RankCircuits.Cash.L.refute _ _ q381)
                                          have q385 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q253) q378) RankCircuits.Cash.Proof.Kind.ge q384
                                          have q386 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 9999⟩) rfl
                                          have q387 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q253) rfl
                                          have q388 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 9999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q256) rfl
                                          have q389 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q387 q388 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q390 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q385 q386 q389
                                          have q391 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q244 q249) q390 (@RankCircuits.Cash.Proof.left0 ℝ _ q247 q248 _ _ _
                                            (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ q247 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q247 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q248))
                                          have q392 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q307
                                          have q393 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q304
                                          let q394 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q307) 1 RankCircuits.Cash.Proof.eps
                                          have q395 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q394 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q396 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q394 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q397 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q304) 1 RankCircuits.Cash.Proof.eps
                                          let q398 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q397
                                          have q399 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q396 (@RankCircuits.Cash.Proof.azl ℝ q4 q398)
                                          have q400 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q392 q393 q305 q395 q399
                                          have q401 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q397 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q402 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q396 q401 q114
                                          have q403 := RankCircuits.Cash.L.negD _ _ 4 q402 (RankCircuits.Cash.L.packD _ _ q400)
                                          have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q394) (@Eq.refl Bool true)
                                          have q405 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q397) rfl
                                          let q406 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q394
                                          let q407 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q397
                                          have q408 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q404 q405 (@RankCircuits.Cash.Proof.aj ℝ q4 q406 q407)
                                          have q409 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q408 q403
                                          have q410 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q406 q407) RankCircuits.Cash.Proof.Kind.eq q409
                                          have q411 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 624⟩) (⟨0, 64, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q394) rfl
                                          have q412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 624⟩) (⟨32, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q397) rfl
                                          let q413 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 624⟩ q397
                                          have q414 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 64, 624⟩ q394) q413
                                          have q415 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q411 q412 q414
                                          have q416 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q391 (RankCircuits.Cash.Proof.heqMul _ _ _ q410 q415) (@RankCircuits.Cash.Proof.both ℝ _ _ q248 _ q413 _ _ _
                                            (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.ajs ℝ _ q248 q413)
                                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          let q418 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 195 RankCircuits.Cash.Proof.eps)
                                          let q419 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q418) 1 RankCircuits.Cash.Proof.eps
                                          let q420 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q419
                                          let q421 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 194 RankCircuits.Cash.Proof.eps)
                                          let q422 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q421) 1 RankCircuits.Cash.Proof.eps
                                          let q423 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q420 q257) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q422)
                                          have q424 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q421
                                          have q425 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q418
                                          have q426 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 194 1 q26) rfl
                                          let q427 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q422
                                          have q428 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q377 (@RankCircuits.Cash.Proof.azr ℝ q4 q420)
                                          have q429 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q422 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q430 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q420 q257) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q422) q378 q427 q420 RankCircuits.Cash.Proof.z q420 q428 q429
                                            (@RankCircuits.Cash.Proof.azr ℝ q4 q420)
                                          have q431 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q424 q259 q425 q426 (@RankCircuits.Cash.Proof.ajs ℝ q4 q427 q378) q430
                                          have q433 := RankCircuits.Cash.Proof.preB p.L _ _ _ 195 195 q26
                                          have q434 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q433 rfl
                                          let q436 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 390 RankCircuits.Cash.Proof.eps)
                                          have q437 := RankCircuits.Cash.Proof.preB p.L _ _ _ 390 390 q26
                                          have q438 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q437 rfl
                                          have q439 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q434)
                                          let q441 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 780 RankCircuits.Cash.Proof.eps)
                                          have q442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 780 1 q26) rfl
                                          let q444 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 781 RankCircuits.Cash.Proof.eps)
                                          have q445 := RankCircuits.Cash.Proof.preB p.L _ _ _ 781 781 q26
                                          have q446 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q445 rfl
                                          let q448 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 1562 RankCircuits.Cash.Proof.eps)
                                          have q449 := RankCircuits.Cash.Proof.preB p.L _ _ _ 1562 1562 q26
                                          have q450 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q449 rfl
                                          have q451 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q446)
                                          let q453 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 3124 RankCircuits.Cash.Proof.eps)
                                          have q454 := RankCircuits.Cash.Proof.preB p.L _ _ _ 3124 1 q26
                                          have q455 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q454 rfl
                                          have q458 := RankCircuits.Cash.Proof.preB p.L _ _ _ 6250 6250 q26
                                          have q459 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q458 rfl
                                          have q460 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q227)
                                          let q462 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 12500 RankCircuits.Cash.Proof.eps)
                                          have q463 := RankCircuits.Cash.Proof.preB p.L _ _ _ 12500 12500 q26
                                          have q464 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q463 rfl
                                          have q465 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q459)
                                          let q467 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 25000 RankCircuits.Cash.Proof.eps)
                                          have q468 := RankCircuits.Cash.Proof.preB p.L _ _ _ 25000 25000 q26
                                          have q469 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q468 rfl
                                          have q470 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q464)
                                          let q472 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 50000 RankCircuits.Cash.Proof.eps)
                                          have q473 := RankCircuits.Cash.Proof.preB p.L _ _ _ 50000 50000 q26
                                          have q474 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q473 rfl
                                          have q475 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q469)
                                          let q477 := p.L ^ 100000
                                          have q478 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q4 q477)
                                          let q480 := q477⁻¹
                                          let q481 := RankCircuits.Cash.Proof.pre q480 1 RankCircuits.Cash.Proof.eps
                                          have q482 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q481 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q483 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q480) q482
                                          have q484 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q481)
                                          have q485 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q483 q484
                                          let q488 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q481
                                          have q489 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L)
                                          have q490 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 1 1 q26) rfl
                                          have q491 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q489 q490
                                          have q492 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 2 1 q26) rfl
                                          have q493 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q491 (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q492
                                          have q494 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 3 3 q26) rfl
                                          have q495 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q493 q494
                                          have q496 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 6 6 q26) rfl
                                          have q497 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q495 q496
                                          have q498 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 12 12 q26) rfl
                                          have q499 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q497 q498
                                          have q500 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 24 24 q26) rfl
                                          have q501 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q499 q500
                                          have q502 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 48 48 q26) rfl
                                          have q503 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q501 q502
                                          have q504 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 96 1 q26) rfl
                                          have q505 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q503 (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q504
                                          have q506 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 97 97 q26) rfl
                                          have q507 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q505 q506
                                          have q508 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q507 (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q426
                                          have q509 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q508 q434
                                          have q510 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q509 q438
                                          have q511 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q510 (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q442
                                          have q512 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q511 q446
                                          have q513 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q512 q450
                                          have q514 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q513 (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q455
                                          have q515 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q514 q227
                                          have q516 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q515 q459
                                          have q517 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q516 q464
                                          have q518 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q517 q469
                                          have q519 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q518 q474
                                          have q520 := RankCircuits.Cash.Proof.invOther _ _ _ _ q519 q519 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q480)
                                          have q521 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q477⁻¹)
                                          have q522 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)
                                            (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q114) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (Stage.s_rule p))
                                          have q523 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q481) (@Eq.refl Bool true)
                                          have q524 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q480 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q488 q488 (@RankCircuits.Cash.Proof.normOne ℝ q4)
                                            (@RankCircuits.Cash.Proof.normAtom ℝ q4 q480) q523
                                          have q525 := @Eq.trans ℝ (1 / q477) (1 * q480) q488 (@RankCircuits.Cash.Rules.div_rule ℝ q4 1 q477) q524
                                          let q526 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                          have q527 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q526 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q528 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q527
                                          have q529 := @RankCircuits.Cash.Proof.aj ℝ q4 q488 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q526)
                                          have q530 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q525 q528 q529
                                          have q531 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q530 (And.right (Stage.s_rule p))
                                          have q532 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q526 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q533 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q482 q532 q114
                                          have q534 := RankCircuits.Cash.L.negD _ _ 5 q533 (RankCircuits.Cash.L.packD _ _ q531)
                                          let q535 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q526
                                          have q536 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q535
                                          have q537 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q481 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q538 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q481) q535 q488 RankCircuits.Cash.Proof.z q535 q537 (@RankCircuits.Cash.Proof.azl ℝ q4 q535)
                                          let q539 := RankCircuits.Cash.Proof.pre (Real.log q477⁻¹) 1 RankCircuits.Cash.Proof.eps
                                          have q540 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q539 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          let q541 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q535) 1 RankCircuits.Cash.Proof.eps
                                          let q542 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q541
                                          have q543 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q540 (@RankCircuits.Cash.Proof.azr ℝ q4 q542)
                                          let q544 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q539
                                          let q545 := RankCircuits.Cash.Proof.node q542 q544
                                          have q547 := fun (q487 : RankCircuits.Cash.L.D q488 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q536 (RankCircuits.Cash.L.linkGiven _ _ _ q520 q521) q538 q543 1 _ 6 _
                                            (RankCircuits.Cash.L.packD _ _ q522) q487 q534 (@RankCircuits.Cash.L.topD ℝ q4 q545) (@Eq.refl Bool true)
                                          have q548 := RankCircuits.Cash.L.negD _ _ _ q482 (RankCircuits.Cash.L.refute _ _ q547)
                                          have q550 := fun (q479 : q480 ≤ 0) => have q486 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q485 q479 :); have q549 := (RankCircuits.Cash.L.intersect _ 5 2
                                            (RankCircuits.Cash.L.packD _ _ q486) q548 :); (RankCircuits.Cash.L.botD _ q549 :)
                                          have q552 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q114
                                          have q553 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 100000 RankCircuits.Cash.Proof.eps))
                                          have q554 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q519 q552 q553
                                          have q558 := fun (q476 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 100000 RankCircuits.Cash.Proof.eps)) 6) => have q557 := (fun
                                            (q551 : 0 < q477) => have q555 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q554 q551 :); have q556 := (RankCircuits.Cash.L.intersect _ 1 _
                                            (RankCircuits.Cash.L.packD _ _ q555) q476 :); (RankCircuits.Cash.L.botD _ q556 :) :); (Or.elim (And.left q478) q550 q557 :)
                                          have q560 := fun (q471 : RankCircuits.Cash.L.D q472 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q474 _ 5 _ q471 q475 (RankCircuits.Cash.L.refute _ _ q558) rfl
                                          have q562 := fun (q466 : RankCircuits.Cash.L.D q467 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q469 _ 5 _ q466 q470 (RankCircuits.Cash.L.refute _ _ q560) rfl
                                          have q564 := fun (q461 : RankCircuits.Cash.L.D q462 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q464 _ 5 _ q461 q465 (RankCircuits.Cash.L.refute _ _ q562) rfl
                                          have q566 := fun (q457 : RankCircuits.Cash.L.D q224 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q459 _ 5 _ q457 q460 (RankCircuits.Cash.L.refute _ _ q564) rfl
                                          have q568 := fun (q456 : RankCircuits.Cash.L.D q222 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q227 _ _ _ q456 (@RankCircuits.Cash.L.topD ℝ q4 q222) (RankCircuits.Cash.L.refute _ _ q566) rfl
                                          have q570 := fun (q452 : RankCircuits.Cash.L.D q453 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q455 _ _ _ q452 (@RankCircuits.Cash.L.topD ℝ q4 q255) (RankCircuits.Cash.L.refute _ _ q568) rfl
                                          have q571 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q450)
                                          have q572 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q570) q571
                                          have q574 := fun (q447 : RankCircuits.Cash.L.D q448 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q450 _ 5 _ q447 q451 q572 rfl
                                          have q576 := fun (q443 : RankCircuits.Cash.L.D q444 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q446 _ _ _ q443 (@RankCircuits.Cash.L.topD ℝ q4 q444) (RankCircuits.Cash.L.refute _ _ q574) rfl
                                          have q578 := fun (q440 : RankCircuits.Cash.L.D q441 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q442 _ _ _ q440 (@RankCircuits.Cash.L.topD ℝ q4 q255) (RankCircuits.Cash.L.refute _ _ q576) rfl
                                          have q579 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q438)
                                          have q580 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q578) q579
                                          have q582 := fun (q435 : RankCircuits.Cash.L.D q436 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q438 _ 5 _ q435 q439 q580 rfl
                                          have q584 := fun (q432 : RankCircuits.Cash.L.D q418 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q434 _ _ _ q432 (@RankCircuits.Cash.L.topD ℝ q4 q418) (RankCircuits.Cash.L.refute _ _ q582) rfl
                                          have q586 := fun (q417 : RankCircuits.Cash.L.D q423 3) => RankCircuits.Cash.L.orClash _ _ _ _ q431 (RankCircuits.Cash.L.refute _ _ q584) q417
                                          have q587 := @RankCircuits.Cash.L.unpackD ℝ q4 q423 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q586)
                                          have q588 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1953124⟩) (⟨0, 1, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q422) (@Eq.refl Bool true)
                                          have q589 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1953124⟩) (⟨1, 0, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q419) (@Eq.refl Bool true)
                                          have q590 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1953124⟩) (⟨0, 1, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q256) rfl
                                          let q591 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1953124⟩ q419
                                          let q592 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1953124⟩ q256
                                          have q593 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q589 q590 (@RankCircuits.Cash.Proof.aj ℝ q4 q591 q592)
                                          let q594 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1953124⟩ q422
                                          have q595 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q591 q592) q594
                                          have q596 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q593 q588 q595
                                          let q598 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps)
                                          let q599 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q598) 1 RankCircuits.Cash.Proof.eps
                                          let q600 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q599
                                          let q601 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q541
                                          let q602 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps)
                                          let q603 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q602) 1 RankCircuits.Cash.Proof.eps
                                          let q604 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q600 q601) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q603)
                                          have q605 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q602
                                          have q606 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q598
                                          have q607 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q26) rfl
                                          let q608 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q603
                                          have q609 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q541 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q610 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q609 (@RankCircuits.Cash.Proof.azr ℝ q4 q600)
                                          have q611 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q603 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q612 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q610 q611 (@RankCircuits.Cash.Proof.azr ℝ q4 q600)
                                          have q613 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q605 q536 q606 q607 (@RankCircuits.Cash.Proof.ajs ℝ q4 q608 q542) q612
                                          have q616 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q26) rfl
                                          have q618 := fun (q615 : RankCircuits.Cash.L.D q602 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q616 1 1 _ (RankCircuits.Cash.L.packD _ _ q522) (RankCircuits.Cash.L.packD _ _ q522) q615 rfl
                                          have q620 := fun (q614 : RankCircuits.Cash.L.D q598 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q607 _ 1 _ (RankCircuits.Cash.L.refute _ _ q618) (RankCircuits.Cash.L.packD _ _ q522) q614 rfl
                                          have q621 := @RankCircuits.Cash.L.weaken ℝ _ q598 1 3 rfl (RankCircuits.Cash.L.refute _ _ q620)
                                          have q623 := fun (q597 : RankCircuits.Cash.L.D q604 3) => RankCircuits.Cash.L.orClash _ _ _ _ q613 q621 q597
                                          have q624 := @RankCircuits.Cash.L.unpackD ℝ q4 q604 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q623)
                                          have q625 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 3671874999⟩) (⟨1, 0, 3671874999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q603) rfl
                                          have q626 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3671874999⟩) (⟨0, 1, 3671874999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q599) (@Eq.refl Bool true)
                                          have q627 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 3671874999⟩) (⟨1, 0, 3671874999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) rfl
                                          let q628 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 3671874999⟩ q599
                                          let q629 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3671874999⟩ q541
                                          have q630 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q626 q627 (@RankCircuits.Cash.Proof.aj ℝ q4 q628 q629)
                                          let q631 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3671874999⟩ q603
                                          have q632 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q628 q629) q631
                                          have q633 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q630 q625 q632
                                          have q634 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q587 q596) (RankCircuits.Cash.Proof.heqMul _ _ _ q624 q633)
                                            (@RankCircuits.Cash.Proof.both ℝ _ _ q594 _ q631 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q591 q592 q628 q629 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q591 q628)
                                            (@RankCircuits.Cash.Proof.ajs ℝ _ q592 q629) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.ajs ℝ _ q594 q631) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          let q636 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q310) 1 RankCircuits.Cash.Proof.eps
                                          let q637 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q406 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q636)) q203
                                          have q638 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q310
                                          let q639 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q636
                                          have q640 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q636 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q641 := @RankCircuits.Cash.Proof.left1 ℝ _ q406 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q636) q639 RankCircuits.Cash.Proof.z q406 q640 (@RankCircuits.Cash.Proof.azr ℝ q4 q406)
                                          have q642 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q641 q200 (@RankCircuits.Cash.Proof.azr ℝ q4 q406)
                                          have q643 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q638 q10 q392 q308 (@RankCircuits.Cash.Proof.aj ℝ q4 q639 q9) q642
                                          have q644 := @RankCircuits.Cash.L.weaken ℝ _ q307 1 3 rfl (RankCircuits.Cash.L.refute _ _ q325)
                                          have q646 := fun (q635 : RankCircuits.Cash.L.D q637 3) => RankCircuits.Cash.L.orClash _ _ _ _ q643 q644 q635
                                          have q647 := @RankCircuits.Cash.L.unpackD ℝ q4 q637 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q646)
                                          have q648 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨64, 0, 624⟩) (⟨0, 64, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                          have q649 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 624⟩) (⟨64, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q394) rfl
                                          have q650 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨64, 0, 624⟩) (⟨0, 64, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q636) (@Eq.refl Bool true)
                                          let q651 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 624⟩ q394
                                          let q652 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 624⟩ q636
                                          have q653 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q649 q650 (@RankCircuits.Cash.Proof.aj ℝ q4 q651 q652)
                                          have q654 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q651 q652) (RankCircuits.Cash.Proof.leaf ⟨0, 64, 624⟩ q8)
                                          have q655 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q653 q648 q654
                                          let q657 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q298) 1 RankCircuits.Cash.Proof.eps
                                          let q658 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q657
                                          let q659 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q295) 1 RankCircuits.Cash.Proof.eps
                                          let q660 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q658 q9) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q659)
                                          have q661 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q298
                                          have q662 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q295
                                          have q663 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q657 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q664 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q657) q203 q658 q9 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q663 q200 q114
                                          have q665 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q659)
                                          have q666 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q664 q665
                                          have q667 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q661 q10 q662 q296 (@RankCircuits.Cash.Proof.aj ℝ q4 q658 q9) q666
                                          have q668 := @RankCircuits.Cash.L.weaken ℝ _ q295 1 3 rfl (RankCircuits.Cash.L.refute _ _ q333)
                                          have q669 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q659 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q670 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q657 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q671 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q672 := @RankCircuits.Cash.Proof.both ℝ _ q658 q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q657) q203 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q670 q671 q114
                                          have q673 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q672 q669 q114
                                          have q675 := fun (q656 : RankCircuits.Cash.L.D q660 3) => RankCircuits.Cash.L.orClash _ _ _ _ q667 q668 (RankCircuits.Cash.L.negD _ _ _ q673 q656)
                                          have q676 := @RankCircuits.Cash.L.unpackD ℝ q4 q660 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q675)
                                          have q677 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 624⟩) (⟨16, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q659) (@Eq.refl Bool true)
                                          have q678 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 624⟩) (⟨0, 16, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q657) (@Eq.refl Bool true)
                                          have q679 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 624⟩) (⟨0, 16, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                          let q680 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 624⟩ q657
                                          let q681 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 624⟩ q8
                                          have q682 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q678 q679 (@RankCircuits.Cash.Proof.aj ℝ q4 q680 q681)
                                          let q683 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 624⟩ q659
                                          have q684 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q680 q681) q683
                                          have q685 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q682 q677 q684
                                          have q686 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q8 (⟨0, 64, 624⟩) (⟨0, 16, 624⟩) (⟨0, 16, 124⟩) rfl
                                          let q687 := RankCircuits.Cash.Proof.node q652 q680
                                          have q688 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q652 q680) (@RankCircuits.Cash.Proof.aj ℝ q4 q651 q687)
                                          let q689 := RankCircuits.Cash.Proof.node q651 q687
                                          let q690 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 124⟩ q8
                                          have q691 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q688 q686 (@RankCircuits.Cash.Proof.aj ℝ q4 q689 q690)
                                          have q692 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q689 q690) q683
                                          have q693 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q691 q692
                                          have q694 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q647 q655) (RankCircuits.Cash.Proof.heqMul _ _ _ q676 q685) q693
                                          have q695 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q436
                                          have q696 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q441
                                          let q697 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q436) 1 RankCircuits.Cash.Proof.eps
                                          have q698 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q697 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q699 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q697 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q700 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q441) 1 RankCircuits.Cash.Proof.eps
                                          let q701 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q700
                                          have q702 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q699 (@RankCircuits.Cash.Proof.azr ℝ q4 q701)
                                          have q703 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q695 q696 q438 q698 q702
                                          have q704 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q703)
                                          have q705 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7812499⟩) (⟨1, 0, 7812499⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q700) (@Eq.refl Bool true)
                                          have q706 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 7812499⟩) (⟨0, 1, 3906249⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q697) (@Eq.refl Bool true)
                                          let q707 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7812499⟩ q700
                                          let q708 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 3906249⟩ q697
                                          have q709 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q705 q706 (@RankCircuits.Cash.Proof.aj ℝ q4 q707 q708)
                                          have q710 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q694 (RankCircuits.Cash.Proof.heqMul _ _ _ q704 q709) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q683 _ _ _
                                            (@RankCircuits.Cash.Proof.right0 ℝ _ q707 q708 q683 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q683 q707) (@RankCircuits.Cash.Proof.aj ℝ _ _ q708)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          have q711 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q313
                                          let q712 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q313) 1 RankCircuits.Cash.Proof.eps
                                          have q713 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q712 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q714 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q712 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q715 := @RankCircuits.Cash.Proof.left1 ℝ _ q639 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q712) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q712) RankCircuits.Cash.Proof.z q639 q714
                                            (@RankCircuits.Cash.Proof.azr ℝ q4 q639)
                                          have q716 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q711 q638 q311 q713 q715
                                          have q717 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q716)
                                          have q718 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 624⟩) (⟨64, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q636) rfl
                                          have q719 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 624⟩) (⟨0, 128, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q712) (@Eq.refl Bool true)
                                          let q720 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 624⟩ q712
                                          have q721 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨64, 0, 624⟩ q636) q720
                                          have q722 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q718 q719 q721
                                          have q723 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q636 (⟨0, 64, 624⟩) (⟨64, 0, 624⟩) rfl
                                          have q724 := @RankCircuits.Cash.Proof.left0 ℝ _ q652 q680 (RankCircuits.Cash.Proof.leaf ⟨64, 0, 624⟩ q636) RankCircuits.Cash.Proof.z q680 q723 (@RankCircuits.Cash.Proof.azl ℝ q4 q680)
                                          have q725 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q724 (@RankCircuits.Cash.Proof.aj ℝ q4 q680 q720)
                                          let q726 := RankCircuits.Cash.Proof.node q680 q720
                                          have q727 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q725 (@RankCircuits.Cash.Proof.aj ℝ q4 q651 q726)
                                          let q728 := RankCircuits.Cash.Proof.node q651 q726
                                          have q729 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q727 (@RankCircuits.Cash.Proof.aj ℝ q4 q728 q690)
                                          have q730 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q728 q690) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q683 q707) q708)
                                          have q731 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q729 q730
                                          have q732 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q710 (RankCircuits.Cash.Proof.heqMul _ _ _ q717 q722) q731
                                          let q733 := RankCircuits.Cash.Proof.node q591 q628
                                          let q734 := RankCircuits.Cash.Proof.node q733 q726
                                          have q735 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q733 q726) (@RankCircuits.Cash.Proof.aj ℝ q4 q651 q734)
                                          let q736 := RankCircuits.Cash.Proof.node q690 q592
                                          have q737 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q592 q690) (@RankCircuits.Cash.Proof.aj ℝ q4 q629 q736)
                                          let q738 := RankCircuits.Cash.Proof.node q651 q734
                                          let q739 := RankCircuits.Cash.Proof.node q629 q736
                                          have q740 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q735 q737 (@RankCircuits.Cash.Proof.aj ℝ q4 q738 q739)
                                          let q741 := RankCircuits.Cash.Proof.node q631 q683
                                          let q742 := RankCircuits.Cash.Proof.node q707 q594
                                          have q743 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q631 q683) (@RankCircuits.Cash.Proof.ajs ℝ q4 q594 q707) (@RankCircuits.Cash.Proof.aj ℝ q4 q741 q742)
                                          let q744 := RankCircuits.Cash.Proof.node q741 q742
                                          have q745 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q743 (@RankCircuits.Cash.Proof.aj ℝ q4 q744 q708)
                                          let q746 := RankCircuits.Cash.Proof.node q744 q708
                                          have q747 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q738 q739) q746
                                          have q748 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q740 q745 q747
                                          have q749 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q634 q732 q748
                                          have q750 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q448
                                          have q751 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q453
                                          let q752 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q448) 1 RankCircuits.Cash.Proof.eps
                                          have q753 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q752 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q754 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q752 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q755 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q453) 1 RankCircuits.Cash.Proof.eps
                                          let q756 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q755
                                          have q757 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q754 (@RankCircuits.Cash.Proof.azl ℝ q4 q756)
                                          have q758 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q750 q751 q450 q753 q757
                                          have q759 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q755 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q760 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q754 q759 q114
                                          have q761 := RankCircuits.Cash.L.negD _ _ 4 q760 (RankCircuits.Cash.L.packD _ _ q758)
                                          have q762 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q752) (@Eq.refl Bool true)
                                          have q763 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q755) rfl
                                          let q764 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q752
                                          let q765 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q755
                                          have q766 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q762 q763 (@RankCircuits.Cash.Proof.aj ℝ q4 q764 q765)
                                          have q767 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q766 q761
                                          have q768 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q764 q765) RankCircuits.Cash.Proof.Kind.eq q767
                                          have q769 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 15624999⟩) (⟨0, 1, 15624999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q752) rfl
                                          have q770 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 15624999⟩) (⟨1, 0, 31249999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q755) rfl
                                          let q771 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 15624999⟩ q752
                                          let q772 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 31249999⟩ q755
                                          have q773 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q769 q770 (@RankCircuits.Cash.Proof.aj ℝ q4 q771 q772)
                                          have q774 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q301
                                          let q775 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q301) 1 RankCircuits.Cash.Proof.eps
                                          have q776 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q775 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q777 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q775 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q778 := @RankCircuits.Cash.Proof.left1 ℝ _ q658 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q775) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q775) RankCircuits.Cash.Proof.z q658 q777
                                            (@RankCircuits.Cash.Proof.azr ℝ q4 q658)
                                          have q779 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q774 q661 q299 q776 q778
                                          have q780 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q779)
                                          have q781 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 624⟩) (⟨16, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q657) rfl
                                          have q782 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 624⟩) (⟨0, 32, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q775) (@Eq.refl Bool true)
                                          let q783 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 624⟩ q657
                                          let q784 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 624⟩ q775
                                          have q785 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q781 q782 (@RankCircuits.Cash.Proof.aj ℝ q4 q783 q784)
                                          have q786 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 30 30 q26) rfl
                                          have q787 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 30 RankCircuits.Cash.Proof.eps))
                                          have q788 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 60 RankCircuits.Cash.Proof.eps))
                                          let q789 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                            (RankCircuits.Cash.Proof.pre q2 30 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                                          have q790 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q789 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q791 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q789 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q792 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                            (RankCircuits.Cash.Proof.pre q2 60 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                                          let q793 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q792
                                          have q794 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q791 (@RankCircuits.Cash.Proof.azr ℝ q4 q793)
                                          have q795 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q787 q788 q786 q790 q794
                                          have q796 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q795)
                                          have q797 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 58749999999⟩) (⟨0, 1, 58749999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q792) (@Eq.refl Bool true)
                                          have q798 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 58749999999⟩) (⟨1, 0, 29374999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q789) (@Eq.refl Bool true)
                                          let q799 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 58749999999⟩ q792
                                          have q800 := @RankCircuits.Cash.Proof.aj ℝ q4 q799 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 29374999999⟩ q789)
                                          have q801 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q797 q798 q800
                                          have q802 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q780 q785) (RankCircuits.Cash.Proof.heqMul _ _ _ q796 q801)
                                            (@RankCircuits.Cash.Proof.left1 ℝ _ q783 q784 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q799 _ q784 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q784 q799) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                            (@RankCircuits.Cash.Proof.aj ℝ _ q783 _))
                                          have q803 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 15 15 q26) rfl
                                          let q804 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 15 RankCircuits.Cash.Proof.eps)
                                          have q805 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q804
                                          let q806 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q804) 1 RankCircuits.Cash.Proof.eps
                                          have q807 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q806 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q808 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q806 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q809 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q789)
                                          have q810 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q808 q809
                                          have q811 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q805 q787 q803 q807 q810
                                          have q812 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q811)
                                          have q813 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 29374999999⟩) (⟨0, 1, 29374999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q789) rfl
                                          have q814 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 29374999999⟩) (⟨1, 0, 14687499999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q806) (@Eq.refl Bool true)
                                          let q815 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 14687499999⟩ q806
                                          have q816 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 29374999999⟩ q789) q815
                                          have q817 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q813 q814 q816
                                          have q818 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q789 (⟨1, 0, 29374999999⟩) (⟨0, 1, 29374999999⟩) rfl
                                          let q819 := RankCircuits.Cash.Proof.node q784 q799
                                          have q820 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q818 (@RankCircuits.Cash.Proof.azr ℝ q4 q819)
                                          have q821 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q820 (@RankCircuits.Cash.Proof.aj ℝ q4 q783 q819)
                                          have q822 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q783 q819) q815
                                          have q823 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q821 q822
                                          have q824 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q802 (RankCircuits.Cash.Proof.heqMul _ _ _ q812 q817) q823
                                          have q825 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q462
                                          have q826 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q467
                                          let q827 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q462) 1 RankCircuits.Cash.Proof.eps
                                          have q828 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q827 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q829 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q827 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q830 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q467) 1 RankCircuits.Cash.Proof.eps
                                          let q831 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q830
                                          have q832 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q829 (@RankCircuits.Cash.Proof.azl ℝ q4 q831)
                                          have q833 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q825 q826 q464 q828 q832
                                          have q834 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q830 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q835 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q829 q834 q114
                                          have q836 := RankCircuits.Cash.L.negD _ _ 4 q835 (RankCircuits.Cash.L.packD _ _ q833)
                                          have q837 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q827) (@Eq.refl Bool true)
                                          have q838 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q830) rfl
                                          let q839 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q827
                                          let q840 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q830
                                          have q841 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q837 q838 (@RankCircuits.Cash.Proof.aj ℝ q4 q839 q840)
                                          have q842 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q841 q836
                                          have q843 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q839 q840) RankCircuits.Cash.Proof.Kind.eq q842
                                          have q844 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 124999999⟩) (⟨0, 1, 124999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q827) rfl
                                          have q845 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 124999999⟩) (⟨1, 0, 249999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q830) rfl
                                          let q846 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 124999999⟩ q827
                                          let q847 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 249999999⟩ q830
                                          have q848 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q844 q845 (@RankCircuits.Cash.Proof.aj ℝ q4 q846 q847)
                                          have q849 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q824 (RankCircuits.Cash.Proof.heqMul _ _ _ q843 q848) (@RankCircuits.Cash.Proof.both ℝ _ _ q815 q846 q847 _ _ _
                                            (@RankCircuits.Cash.Proof.left1 ℝ _ q783 q819 q846 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q819 q846) (@RankCircuits.Cash.Proof.aj ℝ _ q783 _)) (@RankCircuits.Cash.Proof.ajs ℝ _ q815 q847)
                                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          have q850 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q768 q773) q849 (@RankCircuits.Cash.Proof.both ℝ _ q771 q772 _ _ _ _ _
                                            (@RankCircuits.Cash.Proof.right1 ℝ _ q783 _ q771 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q771 _) (@RankCircuits.Cash.Proof.aj ℝ _ q783 _)) (@RankCircuits.Cash.Proof.right0 ℝ _ q847 q815 q772 _ _
                                            (@RankCircuits.Cash.Proof.aj ℝ _ q772 q847) (@RankCircuits.Cash.Proof.aj ℝ _ _ q815)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          have q851 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q657 (⟨0, 16, 624⟩) (⟨16, 0, 624⟩) rfl
                                          have q852 := @RankCircuits.Cash.Proof.left0 ℝ _ q680 q720 q783 RankCircuits.Cash.Proof.z q720 q851 (@RankCircuits.Cash.Proof.azl ℝ q4 q720)
                                          let q853 := RankCircuits.Cash.Proof.node q733 q720
                                          have q854 := @RankCircuits.Cash.Proof.left1 ℝ _ q733 q726 q783 q720 q853 q852 (@RankCircuits.Cash.Proof.aj ℝ q4 q733 q720)
                                          let q855 := RankCircuits.Cash.Proof.node q771 (RankCircuits.Cash.Proof.node q819 q846)
                                          have q856 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q854 (@RankCircuits.Cash.Proof.aj ℝ q4 q853 q855)
                                          let q857 := RankCircuits.Cash.Proof.node q853 q855
                                          have q858 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q856 (@RankCircuits.Cash.Proof.aj ℝ q4 q651 q857)
                                          let q859 := RankCircuits.Cash.Proof.node q736 q772
                                          have q860 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q736 q772) (@RankCircuits.Cash.Proof.aj ℝ q4 q629 q859)
                                          let q861 := RankCircuits.Cash.Proof.node q629 q859
                                          have q862 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q860 (@RankCircuits.Cash.Proof.aj ℝ q4 q861 q847)
                                          let q863 := RankCircuits.Cash.Proof.node q861 q847
                                          have q864 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q862 (@RankCircuits.Cash.Proof.aj ℝ q4 q863 q815)
                                          have q865 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q858 q864 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q866 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q651 q857) (RankCircuits.Cash.Proof.node q863 q815)) q746
                                          have q867 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q865 q866
                                          have q868 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q749 q850 q867
                                          have q869 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q256 (⟨1, 0, 9999⟩) (⟨0, 1, 1953124⟩) (⟨3109, 0, 31249999⟩) rfl
                                          let q870 := RankCircuits.Cash.Proof.leaf ⟨3109, 0, 31249999⟩ q256
                                          have q871 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q869 (@RankCircuits.Cash.Proof.aj ℝ q4 q690 q870)
                                          let q872 := RankCircuits.Cash.Proof.node q690 q870
                                          have q873 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q871 (@RankCircuits.Cash.Proof.aj ℝ q4 q872 q772)
                                          let q874 := RankCircuits.Cash.Proof.node q872 q772
                                          have q875 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q873 (@RankCircuits.Cash.Proof.aj ℝ q4 q629 q874)
                                          let q876 := RankCircuits.Cash.Proof.node q629 q874
                                          have q877 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q875 (@RankCircuits.Cash.Proof.aj ℝ q4 q876 q847)
                                          let q878 := RankCircuits.Cash.Proof.node q876 q847
                                          have q879 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q877 (@RankCircuits.Cash.Proof.aj ℝ q4 q878 q815)
                                          have q880 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q394 (⟨0, 64, 624⟩) (⟨64, 0, 624⟩) rfl
                                          let q881 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 9999⟩ q253
                                          let q882 := RankCircuits.Cash.Proof.node q247 q881
                                          have q883 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q880 (@RankCircuits.Cash.Proof.azr ℝ q4 q882)
                                          have q884 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q883 (@RankCircuits.Cash.Proof.aj ℝ q4 q882 q857)
                                          have q885 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q882 q857) (RankCircuits.Cash.Proof.node q878 q815)
                                          have q886 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q884 q879 q885
                                          let q887 := RankCircuits.Cash.Proof.node q413 q594
                                          have q888 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q413 q594) (@RankCircuits.Cash.Proof.aj ℝ q4 q707 q887)
                                          let q889 := RankCircuits.Cash.Proof.node q707 q887
                                          have q890 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q888 (@RankCircuits.Cash.Proof.aj ℝ q4 q741 q889)
                                          have q891 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q741 q889) (RankCircuits.Cash.Proof.node q708 q248)
                                          have q892 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q890 (@RankCircuits.Cash.Proof.ajs ℝ q4 q248 q708) q891
                                          have q893 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q886 q892 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q894 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q416 q868 q893
                                          let q895 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 12 RankCircuits.Cash.Proof.eps)
                                          have q896 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q895
                                          let q897 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 24 RankCircuits.Cash.Proof.eps)
                                          have q898 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q897
                                          let q899 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q895) 1 RankCircuits.Cash.Proof.eps
                                          have q900 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q899 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q901 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q899 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q902 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q897) 1 RankCircuits.Cash.Proof.eps
                                          let q903 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q902
                                          have q904 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q901 (@RankCircuits.Cash.Proof.azr ℝ q4 q903)
                                          have q905 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q896 q898 q498 q900 q904
                                          have q906 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q905)
                                          have q907 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 1953124⟩) (⟨8, 0, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q902) (@Eq.refl Bool true)
                                          have q908 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 1953124⟩) (⟨0, 16, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q899) (@Eq.refl Bool true)
                                          let q909 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 1953124⟩ q902
                                          let q910 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 1953124⟩ q899
                                          have q911 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q907 q908 (@RankCircuits.Cash.Proof.aj ℝ q4 q909 q910)
                                          have q912 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q541 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q913 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q541 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q914 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q541) q608 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q541) RankCircuits.Cash.Proof.z q608 q913
                                            (@RankCircuits.Cash.Proof.azl ℝ q4 q608)
                                          have q915 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q536 q605 q616 q912 q914
                                          have q916 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q603 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q917 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q913 q916 q114
                                          have q918 := RankCircuits.Cash.L.negD _ _ 4 q917 (RankCircuits.Cash.L.packD _ _ q915)
                                          have q919 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) rfl
                                          have q920 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q603) rfl
                                          have q921 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q919 q920 (@RankCircuits.Cash.Proof.aj ℝ _ q542 _)
                                          have q922 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q921 q918
                                          have q923 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q542 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q603)) RankCircuits.Cash.Proof.Kind.eq q922
                                          have q924 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨31, 0, 58749999999⟩) (⟨31, 0, 58749999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) rfl
                                          have q925 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨31, 0, 58749999999⟩) (⟨0, 31, 117499999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q603) rfl
                                          have q926 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q924 q925 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q927 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q906 q911) (RankCircuits.Cash.Proof.heqMul _ _ _ q923 q926)
                                            (@RankCircuits.Cash.Proof.both ℝ _ q909 q910 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q909 _) (@RankCircuits.Cash.Proof.ajs ℝ _ q910 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          let q928 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 3 RankCircuits.Cash.Proof.eps)
                                          have q929 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q928
                                          let q930 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 6 RankCircuits.Cash.Proof.eps)
                                          have q931 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q930
                                          let q932 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q928) 1 RankCircuits.Cash.Proof.eps
                                          have q933 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q932 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q934 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q932 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q935 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q930) 1 RankCircuits.Cash.Proof.eps
                                          let q936 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q935
                                          have q937 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q934 (@RankCircuits.Cash.Proof.azl ℝ q4 q936)
                                          have q938 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q929 q931 q494 q933 q937
                                          have q939 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q935 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q940 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q934 q939 q114
                                          have q941 := RankCircuits.Cash.L.negD _ _ 4 q940 (RankCircuits.Cash.L.packD _ _ q938)
                                          have q942 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q932) (@Eq.refl Bool true)
                                          have q943 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q935) rfl
                                          let q944 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q932
                                          let q945 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q935
                                          have q946 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q942 q943 (@RankCircuits.Cash.Proof.aj ℝ q4 q944 q945)
                                          have q947 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q946 q941
                                          have q948 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q944 q945) RankCircuits.Cash.Proof.Kind.eq q947
                                          have q949 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 1953124⟩) (⟨0, 64, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q932) rfl
                                          have q950 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 1953124⟩) (⟨32, 0, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q935) rfl
                                          let q951 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 1953124⟩ q932
                                          let q952 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 1953124⟩ q935
                                          have q953 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q949 q950 (@RankCircuits.Cash.Proof.aj ℝ q4 q951 q952)
                                          have q954 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q316
                                          have q955 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q956 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q957 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q316) 1 RankCircuits.Cash.Proof.eps
                                          have q958 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q957)
                                          have q959 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q956 q958
                                          have q960 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q10 q954 q317 q955 q959
                                          have q961 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q957 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q962 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q8) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q957) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q8)
                                            (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q957) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q956 q961 q114
                                          have q963 := RankCircuits.Cash.L.negD _ _ 4 q962 (RankCircuits.Cash.L.packD _ _ q960)
                                          have q964 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                          have q965 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q957) (@Eq.refl Bool true)
                                          let q966 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q957
                                          have q967 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q964 q965 (@RankCircuits.Cash.Proof.aj ℝ q4 q9 q966)
                                          have q968 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q967 q963
                                          have q969 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q9 q966) RankCircuits.Cash.Proof.Kind.eq q968
                                          have q970 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 624⟩) (⟨0, 512, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                          have q971 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512, 624⟩) (⟨256, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q957) rfl
                                          let q972 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 624⟩ q8
                                          let q973 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 624⟩ q957
                                          have q974 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q970 q971 (@RankCircuits.Cash.Proof.aj ℝ q4 q972 q973)
                                          have q975 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q444
                                          let q976 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q444) 1 RankCircuits.Cash.Proof.eps
                                          have q977 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q976 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q978 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q976 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q979 := @RankCircuits.Cash.Proof.left1 ℝ _ q764 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q976) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q976) RankCircuits.Cash.Proof.z q764 q978
                                            (@RankCircuits.Cash.Proof.azr ℝ q4 q764)
                                          have q980 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q975 q750 q446 q977 q979
                                          have q981 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q980)
                                          have q982 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 15624999⟩) (⟨1, 0, 15624999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q752) rfl
                                          have q983 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 15624999⟩) (⟨0, 1, 7812499⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q976) (@Eq.refl Bool true)
                                          let q984 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 15624999⟩ q752
                                          let q985 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7812499⟩ q976
                                          have q986 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q982 q983 (@RankCircuits.Cash.Proof.aj ℝ q4 q984 q985)
                                          have q987 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q969 q974) (RankCircuits.Cash.Proof.heqMul _ _ _ q981 q986)
                                            (@RankCircuits.Cash.Proof.right0 ℝ _ q984 q985 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q984) (@RankCircuits.Cash.Proof.aj ℝ _ _ q985))
                                          let q988 := RankCircuits.Cash.Proof.node q952 q972
                                          have q989 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q952 q972) (@RankCircuits.Cash.Proof.aj ℝ q4 q988 q973)
                                          let q990 := RankCircuits.Cash.Proof.node q951 q984
                                          let q991 := RankCircuits.Cash.Proof.node q988 q973
                                          have q992 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q951 q984) q989 (@RankCircuits.Cash.Proof.aj ℝ q4 q990 q991)
                                          have q993 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q990 q991) q985
                                          have q994 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q992 q993
                                          have q995 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q948 q953) q987 q994
                                          have q996 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q477))
                                          have q997 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q477)
                                          let q998 := RankCircuits.Cash.Proof.pre (Real.log q477) 1 RankCircuits.Cash.Proof.eps
                                          have q999 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q998 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1000 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q539 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1001 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q998) q544
                                          have q1002 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q997 q999) (RankCircuits.Cash.Proof.normNeg _ _ _ q521 q1000) q1001
                                          have q1003 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q1002 q996
                                          have q1004 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q998 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          let q1005 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q998
                                          let q1006 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q539
                                          have q1007 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf
                                            ⟨0, 1, 0⟩ q998) q544 q1005 q1006 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1004 q540 q114
                                          have q1008 := RankCircuits.Cash.L.negD _ _ 4 q1007 (RankCircuits.Cash.L.packD _ _ q1003)
                                          have q1009 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1005 q1006) RankCircuits.Cash.Proof.Kind.eq q1008
                                          have q1010 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 999999999⟩) (⟨0, 1, 999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q998) (@Eq.refl Bool true)
                                          have q1011 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 999999999⟩) (⟨0, 1, 999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q539) rfl
                                          let q1012 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999999⟩ q998
                                          let q1013 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999999⟩ q539
                                          have q1014 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1010 q1011 (@RankCircuits.Cash.Proof.aj ℝ q4 q1012 q1013)
                                          have q1015 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 60 60 q26) rfl
                                          have q1016 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q792 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1017 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 120 RankCircuits.Cash.Proof.eps))
                                          have q1018 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q792 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q1019 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                            (RankCircuits.Cash.Proof.pre q2 120 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                                          let q1020 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1019
                                          have q1021 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1018 (@RankCircuits.Cash.Proof.azl ℝ q4 q1020)
                                          have q1022 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q788 q1017 q1015 q1016 q1021
                                          have q1023 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1019 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1024 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1018 q1023 q114
                                          have q1025 := RankCircuits.Cash.L.negD _ _ 4 q1024 (RankCircuits.Cash.L.packD _ _ q1022)
                                          have q1026 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q792) rfl
                                          have q1027 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1019) rfl
                                          let q1028 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1019
                                          have q1029 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1026 q1027 (@RankCircuits.Cash.Proof.aj ℝ q4 q793 q1028)
                                          have q1030 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1029 q1025
                                          have q1031 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q793 q1028) RankCircuits.Cash.Proof.Kind.eq q1030
                                          have q1032 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 58749999999⟩) (⟨1, 0, 58749999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q792) rfl
                                          have q1033 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 58749999999⟩) (⟨0, 1, 117499999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1019) rfl
                                          let q1034 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 58749999999⟩ q792
                                          let q1035 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 117499999999⟩ q1019
                                          have q1036 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1032 q1033 (@RankCircuits.Cash.Proof.aj ℝ q4 q1034 q1035)
                                          have q1037 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1009 q1014) (RankCircuits.Cash.Proof.heqMul _ _ _ q1031 q1036)
                                            (@RankCircuits.Cash.Proof.left0 ℝ _ q1012 q1013 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q1034 q1035 q1012 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1012 q1035)
                                            (@RankCircuits.Cash.Proof.aj ℝ _ q1034 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1013))
                                          let q1039 := RankCircuits.Cash.Proof.node q240 (RankCircuits.Cash.Proof.node q257 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q755))
                                          have q1040 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q755 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q1041 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q377 q1040 q114
                                          have q1042 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1041 (@RankCircuits.Cash.Proof.azr ℝ q4 q240)
                                          have q1043 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q751 q259 q223 q455 (@RankCircuits.Cash.Proof.ajs ℝ q4 q756 q378) q1042
                                          have q1045 := fun (q1038 : RankCircuits.Cash.L.D q1039 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1043 (RankCircuits.Cash.L.refute _ _ q568) q1038
                                          have q1046 := @RankCircuits.Cash.L.unpackD ℝ q4 q1039 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1045)
                                          have q1047 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31249999⟩) (⟨1, 0, 31249999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q228) rfl
                                          have q1048 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31249999⟩) (⟨0, 1, 31249999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q256) rfl
                                          have q1049 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31249999⟩) (⟨0, 1, 31249999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q755) rfl
                                          have q1050 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1048 q1049 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          let q1051 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 31249999⟩ q228
                                          let q1052 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 31249999⟩ q256
                                          let q1053 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 31249999⟩ q755
                                          have q1054 := @RankCircuits.Cash.Proof.aj ℝ q4 q1051 (RankCircuits.Cash.Proof.node q1052 q1053)
                                          have q1055 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1047 q1050 q1054
                                          let q1056 := RankCircuits.Cash.Proof.node q1012 q1035
                                          let q1057 := RankCircuits.Cash.Proof.node q1056 q1053
                                          have q1058 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1056 q1053) (@RankCircuits.Cash.Proof.aj ℝ q4 q1052 q1057)
                                          let q1059 := RankCircuits.Cash.Proof.node q1051 q1034
                                          let q1060 := RankCircuits.Cash.Proof.node q1052 q1057
                                          have q1061 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1034 q1051) q1058 (@RankCircuits.Cash.Proof.aj ℝ q4 q1059 q1060)
                                          have q1062 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1059 q1060) q1013
                                          have q1063 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1061 q1062
                                          have q1064 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1037 (RankCircuits.Cash.Proof.heqMul _ _ _ q1046 q1055) q1063
                                          let q1065 := RankCircuits.Cash.Proof.node q972 q1052
                                          have q1066 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q972 q1052) (@RankCircuits.Cash.Proof.aj ℝ q4 q952 q1065)
                                          let q1067 := RankCircuits.Cash.Proof.node q952 q1065
                                          have q1068 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1066 (@RankCircuits.Cash.Proof.aj ℝ q4 q1067 q1057)
                                          let q1069 := RankCircuits.Cash.Proof.node q1067 q1057
                                          have q1070 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1068 (@RankCircuits.Cash.Proof.aj ℝ q4 q1069 q973)
                                          let q1071 := RankCircuits.Cash.Proof.node q984 q1034
                                          have q1072 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q984 q1034) (@RankCircuits.Cash.Proof.aj ℝ q4 q951 q1071)
                                          let q1073 := RankCircuits.Cash.Proof.node q951 q1071
                                          have q1074 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1072 (@RankCircuits.Cash.Proof.aj ℝ q4 q1051 q1073)
                                          let q1075 := RankCircuits.Cash.Proof.node q1051 q1073
                                          let q1076 := RankCircuits.Cash.Proof.node q1069 q973
                                          have q1077 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1074 q1070 (@RankCircuits.Cash.Proof.aj ℝ q4 q1075 q1076)
                                          have q1078 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1075 q1076) (RankCircuits.Cash.Proof.node q1013 q985)
                                          have q1079 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1077 (@RankCircuits.Cash.Proof.ajs ℝ q4 q985 q1013) q1078
                                          have q1080 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q995 q1064 q1079
                                          let q1081 := RankCircuits.Cash.Proof.node q909 (RankCircuits.Cash.Proof.leaf ⟨31, 0, 58749999999⟩ q541)
                                          let q1082 := RankCircuits.Cash.Proof.node q1081 q1069
                                          have q1083 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1081 q1069) (@RankCircuits.Cash.Proof.aj ℝ q4 q1082 q973)
                                          let q1084 := RankCircuits.Cash.Proof.node q1082 q973
                                          have q1085 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1083 (@RankCircuits.Cash.Proof.aj ℝ q4 q1075 q1084)
                                          let q1086 := RankCircuits.Cash.Proof.node q1013 q910
                                          have q1087 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q910 q1013) (@RankCircuits.Cash.Proof.aj ℝ q4 q1086 q985)
                                          let q1088 := RankCircuits.Cash.Proof.leaf ⟨0, 31, 117499999999⟩ q603
                                          let q1089 := RankCircuits.Cash.Proof.node q1086 q985
                                          have q1090 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1087 (@RankCircuits.Cash.Proof.aj ℝ q4 q1088 q1089)
                                          let q1091 := RankCircuits.Cash.Proof.node q1088 q1089
                                          have q1092 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1075 q1084) q1091
                                          have q1093 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1085 q1090 q1092
                                          have q1094 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q927 q1080 q1093
                                          have q1095 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q472
                                          have q1096 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q830 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1097 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q830 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q1098 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q472) 1 RankCircuits.Cash.Proof.eps
                                          have q1099 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1098)
                                          have q1100 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1097 q1099
                                          have q1101 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q826 q1095 q469 q1096 q1100
                                          have q1102 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1098 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1103 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q830) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1098) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q830)
                                            (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1098) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1097 q1102 q114
                                          have q1104 := RankCircuits.Cash.L.negD _ _ 4 q1103 (RankCircuits.Cash.L.packD _ _ q1101)
                                          have q1105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q830) rfl
                                          have q1106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1098) (@Eq.refl Bool true)
                                          let q1107 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1098
                                          have q1108 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1105 q1106 (@RankCircuits.Cash.Proof.aj ℝ q4 q831 q1107)
                                          have q1109 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1108 q1104
                                          have q1110 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q831 q1107) RankCircuits.Cash.Proof.Kind.eq q1109
                                          have q1111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 249999999⟩) (⟨0, 1, 249999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q830) rfl
                                          have q1112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 249999999⟩) (⟨1, 0, 499999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1098) rfl
                                          let q1113 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 249999999⟩ q830
                                          let q1114 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999⟩ q1098
                                          have q1115 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1111 q1112 (@RankCircuits.Cash.Proof.aj ℝ q4 q1113 q1114)
                                          let q1116 := RankCircuits.Cash.Proof.node q1082 q1113
                                          let q1117 := RankCircuits.Cash.Proof.node q1114 q973
                                          have q1118 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1082 q1113) (@RankCircuits.Cash.Proof.ajs ℝ q4 q973 q1114) (@RankCircuits.Cash.Proof.aj ℝ q4 q1116 q1117)
                                          let q1119 := RankCircuits.Cash.Proof.node q1116 q1117
                                          have q1120 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1118 (@RankCircuits.Cash.Proof.aj ℝ q4 q1075 q1119)
                                          have q1121 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1075 q1119) q1091
                                          have q1122 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1120 q1121
                                          have q1123 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1094 (RankCircuits.Cash.Proof.heqMul _ _ _ q1110 q1115) q1122
                                          let q1124 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 48 RankCircuits.Cash.Proof.eps)
                                          have q1125 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1124
                                          let q1126 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 96 RankCircuits.Cash.Proof.eps)
                                          have q1127 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1126
                                          let q1128 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1124) 1 RankCircuits.Cash.Proof.eps
                                          have q1129 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1128 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1130 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1128 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q1131 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1126) 1 RankCircuits.Cash.Proof.eps
                                          let q1132 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1131
                                          have q1133 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1130 (@RankCircuits.Cash.Proof.azr ℝ q4 q1132)
                                          have q1134 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1125 q1127 q502 q1129 q1133
                                          have q1135 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1134)
                                          have q1136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 1953124⟩) (⟨2, 0, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1131) (@Eq.refl Bool true)
                                          have q1137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 1953124⟩) (⟨0, 4, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1128) (@Eq.refl Bool true)
                                          let q1138 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 1953124⟩ q1131
                                          let q1139 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 1953124⟩ q1128
                                          have q1140 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1136 q1137 (@RankCircuits.Cash.Proof.aj ℝ q4 q1138 q1139)
                                          have q1141 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 2 RankCircuits.Cash.Proof.eps))
                                          have q1142 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q256 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1143 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q256 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q1144 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                            (RankCircuits.Cash.Proof.pre p.L 2 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                                          let q1145 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1144
                                          have q1146 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1143 (@RankCircuits.Cash.Proof.azl ℝ q4 q1145)
                                          have q1147 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q259 q1141 q490 q1142 q1146
                                          have q1148 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1144 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1149 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1143 q1148 q114
                                          have q1150 := RankCircuits.Cash.L.negD _ _ 4 q1149 (RankCircuits.Cash.L.packD _ _ q1147)
                                          have q1151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q256) rfl
                                          have q1152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1144) rfl
                                          have q1153 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1151 q1152 (@RankCircuits.Cash.Proof.aj ℝ _ q378 _)
                                          have q1154 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1153 q1150
                                          have q1155 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q378 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1144)) RankCircuits.Cash.Proof.Kind.eq q1154
                                          have q1156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 1953124⟩) (⟨0, 128, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q256) rfl
                                          have q1157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 128, 1953124⟩) (⟨64, 0, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1144) rfl
                                          have q1158 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1156 q1157 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q1159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q26) rfl
                                          have q1160 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q599 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q1161 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 6 RankCircuits.Cash.Proof.eps)
                                          have q1162 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1161
                                          have q1163 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q599 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q1164 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1161) 1 RankCircuits.Cash.Proof.eps
                                          let q1165 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1164
                                          have q1166 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1163 (@RankCircuits.Cash.Proof.azl ℝ q4 q1165)
                                          have q1167 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q606 q1162 q1159 q1160 q1166
                                          have q1168 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1169 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1163 q1168 q114
                                          have q1170 := RankCircuits.Cash.L.negD _ _ 4 q1169 (RankCircuits.Cash.L.packD _ _ q1167)
                                          have q1171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q599) rfl
                                          have q1172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1164) rfl
                                          let q1173 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1164
                                          have q1174 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1171 q1172 (@RankCircuits.Cash.Proof.aj ℝ q4 q600 q1173)
                                          have q1175 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1174 q1170
                                          have q1176 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q600 q1173) RankCircuits.Cash.Proof.Kind.eq q1175
                                          have q1177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3671874999⟩) (⟨1, 0, 3671874999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q599) rfl
                                          have q1178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 3671874999⟩) (⟨0, 1, 7343749999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1164) rfl
                                          let q1179 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3671874999⟩ q599
                                          let q1180 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7343749999⟩ q1164
                                          have q1181 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1177 q1178 (@RankCircuits.Cash.Proof.aj ℝ q4 q1179 q1180)
                                          have q1182 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1155 q1158) (RankCircuits.Cash.Proof.heqMul _ _ _ q1176 q1181)
                                            (@RankCircuits.Cash.Proof.right1 ℝ _ q1179 q1180 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q1180 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1180) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                            (@RankCircuits.Cash.Proof.aj ℝ _ q1179 _))
                                          have q1183 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1098 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1184 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1098 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1185 := @RankCircuits.Cash.Proof.left1 ℝ _ q1005 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1098) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1098) RankCircuits.Cash.Proof.z q1005 q1184
                                            (@RankCircuits.Cash.Proof.azr ℝ q4 q1005)
                                          have q1186 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1095 (RankCircuits.Cash.L.linkGiven _ _ _ q519 q997) q474 q1183 q1185
                                          have q1187 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1186)
                                          have q1188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999⟩) (⟨1, 0, 999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q998) rfl
                                          have q1189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 999999999⟩) (⟨0, 1, 499999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1098) rfl
                                          let q1190 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999⟩ q998
                                          let q1191 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 499999999⟩ q1098
                                          have q1192 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1188 q1189 (@RankCircuits.Cash.Proof.aj ℝ q4 q1190 q1191)
                                          have q1193 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1182 (RankCircuits.Cash.Proof.heqMul _ _ _ q1187 q1192) (@RankCircuits.Cash.Proof.left1 ℝ _ q1179 _ _ _ _
                                            (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1190 q1191 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1190) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1191) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                            (@RankCircuits.Cash.Proof.aj ℝ _ q1179 _))
                                          let q1194 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨64, 0, 1953124⟩ q1144) q1180
                                          let q1195 := RankCircuits.Cash.Proof.node q1194 q1191
                                          let q1196 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 128, 1953124⟩ q256) q1190
                                          let q1197 := RankCircuits.Cash.Proof.node q1138 q1195
                                          have q1198 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1138 q1195) (@RankCircuits.Cash.Proof.aj ℝ q4 q1196 q1197)
                                          let q1199 := RankCircuits.Cash.Proof.node q1196 q1197
                                          have q1200 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1198 (@RankCircuits.Cash.Proof.aj ℝ q4 q1179 q1199)
                                          have q1201 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1179 q1199) q1139
                                          have q1202 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1200 q1201
                                          have q1203 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1135 q1140) q1193 q1202
                                          have q1204 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q957 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1205 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q957 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1206 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q712)
                                          have q1207 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1205 q1206
                                          have q1208 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q954 q711 q314 q1204 q1207
                                          have q1209 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1208)
                                          have q1210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 624⟩) (⟨128, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q712) rfl
                                          have q1211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128, 0, 624⟩) (⟨0, 256, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q957) rfl
                                          let q1212 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 624⟩ q712
                                          let q1213 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 624⟩ q957
                                          have q1214 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1210 q1211 (@RankCircuits.Cash.Proof.aj ℝ q4 q1212 q1213)
                                          let q1216 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 14 RankCircuits.Cash.Proof.eps)
                                          let q1217 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1216) 1 RankCircuits.Cash.Proof.eps
                                          let q1218 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1217
                                          let q1219 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q542 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q806)) q1218
                                          have q1220 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1216
                                          have q1221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 14 1 q26) rfl
                                          have q1222 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1217 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          let q1223 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q806
                                          have q1224 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q609 (@RankCircuits.Cash.Proof.azl ℝ q4 q1223)
                                          have q1225 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1224 q1222 (@RankCircuits.Cash.Proof.azr ℝ q4 q1223)
                                          have q1226 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1220 q536 q805 q1221 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1218 q542) q1225
                                          have q1229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 7 7 q26) rfl
                                          let q1231 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 7 RankCircuits.Cash.Proof.eps)
                                          have q1232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 1 q26) rfl
                                          have q1235 := fun (q1233 : RankCircuits.Cash.L.D q1161 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1159 _ _ _ (RankCircuits.Cash.L.refute _ _ q620)
                                            (RankCircuits.Cash.L.refute _ _ q620) q1233 rfl
                                          have q1237 := fun (q1230 : RankCircuits.Cash.L.D q1231 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1232 _ 1 _ (RankCircuits.Cash.L.refute _ _ q1235)
                                            (RankCircuits.Cash.L.packD _ _ q522) q1230 rfl
                                          have q1239 := fun (q1228 : RankCircuits.Cash.L.D q1216 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1229 _ _ _ (RankCircuits.Cash.L.refute _ _ q1237)
                                            (RankCircuits.Cash.L.refute _ _ q1237) q1228 rfl
                                          have q1241 := fun (q1227 : RankCircuits.Cash.L.D q804 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1221 _ 1 _ (RankCircuits.Cash.L.refute _ _ q1239)
                                            (RankCircuits.Cash.L.packD _ _ q522) q1227 rfl
                                          have q1242 := @RankCircuits.Cash.L.weaken ℝ _ q804 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1241)
                                          have q1243 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1217 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1244 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q541 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1245 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q806 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q1246 := @RankCircuits.Cash.Proof.both ℝ _ q542 (RankCircuits.Cash.Proof.leaf
                                            ⟨0, 1, 0⟩ q806) q601 q1223 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1244 q1245 q114
                                          have q1247 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1246 q1243 q114
                                          have q1249 := fun (q1215 : RankCircuits.Cash.L.D q1219 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1226 q1242 (RankCircuits.Cash.L.negD _ _ _ q1247 q1215)
                                          have q1250 := @RankCircuits.Cash.L.unpackD ℝ q4 q1219 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1249)
                                          have q1251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 14687499999⟩) (⟨1, 0, 14687499999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1217) rfl
                                          have q1252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 14687499999⟩) (⟨1, 0, 14687499999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) rfl
                                          have q1253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 14687499999⟩) (⟨0, 1, 14687499999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q806) rfl
                                          let q1254 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 14687499999⟩ q541
                                          let q1255 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 14687499999⟩ q806
                                          have q1256 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1252 q1253 (@RankCircuits.Cash.Proof.aj ℝ q4 q1254 q1255)
                                          let q1257 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 14687499999⟩ q1217
                                          have q1258 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1254 q1255) q1257
                                          have q1259 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1256 q1251 q1258
                                          let q1260 := RankCircuits.Cash.Proof.node q1213 q1255
                                          have q1261 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1213 q1255) (@RankCircuits.Cash.Proof.aj ℝ q4 q1254 q1260)
                                          let q1262 := RankCircuits.Cash.Proof.node q1254 q1260
                                          have q1263 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1261 (@RankCircuits.Cash.Proof.aj ℝ q4 q1212 q1262)
                                          have q1264 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1212 q1262) q1257
                                          have q1265 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1263 q1264
                                          have q1266 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1209 q1214) (RankCircuits.Cash.Proof.heqMul _ _ _ q1250 q1259) q1265
                                          let q1268 := RankCircuits.Cash.Proof.pre q2 10 RankCircuits.Cash.Proof.eps
                                          let q1269 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1268
                                          let q1270 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1269) 1 RankCircuits.Cash.Proof.eps
                                          let q1271 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1270
                                          let q1272 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 480 RankCircuits.Cash.Proof.eps)
                                          let q1273 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1272) 1 RankCircuits.Cash.Proof.eps
                                          have q1274 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1272
                                          have q1275 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1269
                                          have q1277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q26) rfl
                                          let q1279 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 5 RankCircuits.Cash.Proof.eps)
                                          have q1280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q26) rfl
                                          let q1282 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 4 RankCircuits.Cash.Proof.eps)
                                          have q1283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q26) rfl
                                          have q1285 := fun (q1281 : RankCircuits.Cash.L.D q1282 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1283 _ _ _ (RankCircuits.Cash.L.refute _ _ q618)
                                            (RankCircuits.Cash.L.refute _ _ q618) q1281 rfl
                                          have q1287 := fun (q1278 : RankCircuits.Cash.L.D q1279 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1280 _ 1 _ (RankCircuits.Cash.L.refute _ _ q1285)
                                            (RankCircuits.Cash.L.packD _ _ q522) q1278 rfl
                                          have q1289 := fun (q1276 : RankCircuits.Cash.L.D q1269 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1277 _ _ _ (RankCircuits.Cash.L.refute _ _ q1287)
                                            (RankCircuits.Cash.L.refute _ _ q1287) q1276 rfl
                                          have q1290 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2)
                                          have q1291 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1290 q616
                                          have q1292 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1291 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q607
                                          have q1293 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1292 q1159
                                          have q1294 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1293 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q1232
                                          have q1295 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1294 q1229
                                          have q1296 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1295 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q1221
                                          have q1297 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1296 q803
                                          have q1298 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1297 q786
                                          have q1299 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1298 q1015
                                          have q1300 := RankCircuits.Cash.Proof.preB q2 _ _ _ 120 120 q26
                                          have q1301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1300 rfl
                                          have q1302 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1299 q1301
                                          have q1303 := RankCircuits.Cash.Proof.preB q2 _ _ _ 240 240 q26
                                          have q1304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1303 rfl
                                          have q1305 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1302 q1304
                                          have q1306 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1291 q1283
                                          have q1307 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1306 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q1280
                                          have q1308 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1307 q1277
                                          have q1309 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1268 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1310 := RankCircuits.Cash.Proof.normNeg _ _ _ q1308 q1309
                                          have q1311 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1305 q1310 (@RankCircuits.Cash.Proof.aj ℝ _ q1272 _)
                                          have q1313 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1268 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q1314 := @RankCircuits.Cash.Proof.left1 ℝ _ q1272 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1268) q1269 RankCircuits.Cash.Proof.z q1272 q1313 (@RankCircuits.Cash.Proof.azr ℝ q4 q1272)
                                          have q1315 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1270 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          let q1316 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1273
                                          have q1317 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1315 (@RankCircuits.Cash.Proof.azl ℝ q4 q1316)
                                          have q1318 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1270 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1319 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1273 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q1320 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1318 q1319 q114
                                          have q1325 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 469999999999⟩) rfl
                                          have q1326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 469999999999⟩) (⟨0, 1, 469999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1270) rfl
                                          have q1327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 469999999999⟩) (⟨1, 0, 469999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1273) rfl
                                          have q1328 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1326 q1327 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          let q1330 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 469999999999⟩ q1270
                                          let q1331 := RankCircuits.Cash.Proof.node q1260 q1330
                                          have q1332 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1260 q1330) (@RankCircuits.Cash.Proof.aj ℝ q4 q1254 q1331)
                                          let q1333 := RankCircuits.Cash.Proof.node q1254 q1331
                                          have q1334 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1332 (@RankCircuits.Cash.Proof.aj ℝ q4 q1212 q1333)
                                          let q1335 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 469999999999⟩ q1273
                                          have q1336 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1212 q1333) (RankCircuits.Cash.Proof.node q1335 q1257)
                                          have q1337 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1334 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1257 q1335) q1336
                                          let q1340 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1282) 1 RankCircuits.Cash.Proof.eps
                                          let q1341 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1340
                                          let q1342 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1279) 1 RankCircuits.Cash.Proof.eps
                                          let q1343 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q542 q1341) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1342)
                                          have q1344 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1282
                                          have q1345 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1279
                                          have q1346 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1340 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q1347 := @RankCircuits.Cash.Proof.both ℝ _ q601 (RankCircuits.Cash.Proof.leaf
                                            ⟨0, 1, 0⟩ q1340) q542 q1341 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q609 q1346 q114
                                          have q1348 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1342)
                                          have q1349 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1347 q1348
                                          have q1350 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1344 q536 q1345 q1280 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1341 q542) q1349
                                          have q1351 := @RankCircuits.Cash.L.weaken ℝ _ q1279 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1287)
                                          have q1352 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1342 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q1353 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1340 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1354 := @RankCircuits.Cash.Proof.both ℝ _ q542 q1341 q601 (RankCircuits.Cash.Proof.leaf
                                            ⟨0, 1, 0⟩ q1340) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1244 q1353 q114
                                          have q1355 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1354 q1352 q114
                                          have q1357 := fun (q1339 : RankCircuits.Cash.L.D q1343 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1350 q1351 (RankCircuits.Cash.L.negD _ _ _ q1355 q1339)
                                          have q1358 := @RankCircuits.Cash.L.unpackD ℝ q4 q1343 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1357)
                                          have q1359 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 234999999999⟩) (⟨1, 0, 234999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1342) (@Eq.refl Bool true)
                                          have q1360 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 234999999999⟩) (⟨0, 1, 234999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) rfl
                                          have q1361 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 234999999999⟩) (⟨0, 1, 234999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1340) (@Eq.refl Bool true)
                                          let q1362 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 234999999999⟩ q541
                                          let q1363 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 234999999999⟩ q1340
                                          have q1364 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1360 q1361 (@RankCircuits.Cash.Proof.aj ℝ q4 q1362 q1363)
                                          let q1365 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 234999999999⟩ q1342
                                          have q1366 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1362 q1363) q1365
                                          have q1367 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1364 q1359 q1366
                                          have q1368 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q292
                                          have q1369 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q289
                                          let q1370 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q292) 1 RankCircuits.Cash.Proof.eps
                                          have q1371 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1370 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1372 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1370 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q1373 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q289) 1 RankCircuits.Cash.Proof.eps
                                          have q1374 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1373)
                                          have q1375 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1372 q1374
                                          have q1376 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1368 q1369 q290 q1371 q1375
                                          have q1377 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1373 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1378 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1370) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1373) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1370)
                                            (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1373) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1372 q1377 q114
                                          have q1379 := RankCircuits.Cash.L.negD _ _ 4 q1378 (RankCircuits.Cash.L.packD _ _ q1376)
                                          have q1380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1370) (@Eq.refl Bool true)
                                          have q1381 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1373) (@Eq.refl Bool true)
                                          let q1382 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1370
                                          let q1383 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1373
                                          have q1384 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1380 q1381 (@RankCircuits.Cash.Proof.aj ℝ q4 q1382 q1383)
                                          have q1385 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1384 q1379
                                          have q1386 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1382 q1383) RankCircuits.Cash.Proof.Kind.eq q1385
                                          have q1387 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 624⟩) (⟨0, 8, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1370) rfl
                                          have q1388 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 624⟩) (⟨4, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1373) rfl
                                          let q1389 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 624⟩ q1370
                                          let q1390 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 624⟩ q1373
                                          have q1391 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1387 q1388 (@RankCircuits.Cash.Proof.aj ℝ q4 q1389 q1390)
                                          have q1392 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1358 q1367) (RankCircuits.Cash.Proof.heqMul _ _ _ q1386 q1391)
                                            (@RankCircuits.Cash.Proof.both ℝ _ _ q1365 q1389 q1390 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q1362 q1363 q1389 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1363 q1389)
                                            (@RankCircuits.Cash.Proof.aj ℝ _ q1362 _)) (@RankCircuits.Cash.Proof.ajs ℝ _ q1365 q1390) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          have q1393 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q541 (⟨1, 0, 14687499999⟩) (⟨0, 1, 234999999999⟩) (⟨3, 0, 46999999999⟩) rfl
                                          let q1394 := RankCircuits.Cash.Proof.node q1363 q1389
                                          let q1395 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 46999999999⟩ q541
                                          let q1396 := RankCircuits.Cash.Proof.node q1331 q1394
                                          have q1397 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1393 (@RankCircuits.Cash.Proof.aj ℝ q4 q1331 q1394) (@RankCircuits.Cash.Proof.aj ℝ q4 q1395 q1396)
                                          let q1398 := RankCircuits.Cash.Proof.node q1395 q1396
                                          have q1399 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1397 (@RankCircuits.Cash.Proof.aj ℝ q4 q1212 q1398)
                                          let q1400 := RankCircuits.Cash.Proof.node q1257 q1390
                                          have q1401 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1257 q1390) (@RankCircuits.Cash.Proof.aj ℝ q4 q1400 q1365)
                                          let q1402 := RankCircuits.Cash.Proof.node q1400 q1365
                                          have q1403 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1401 (@RankCircuits.Cash.Proof.aj ℝ q4 q1335 q1402)
                                          have q1404 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1212 q1398) (RankCircuits.Cash.Proof.node q1335 q1402)
                                          have q1405 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1399 q1403 q1404
                                          let q1407 := RankCircuits.Cash.Proof.node q1395 q1196
                                          let q1408 := RankCircuits.Cash.Proof.node q1197 q1396
                                          have q1409 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1196 q1395) (@RankCircuits.Cash.Proof.aj ℝ q4 q1197 q1396) (@RankCircuits.Cash.Proof.aj ℝ q4 q1407 q1408)
                                          let q1410 := RankCircuits.Cash.Proof.node q1179 q1212
                                          let q1411 := RankCircuits.Cash.Proof.node q1407 q1408
                                          have q1412 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1179 q1212) q1409 (@RankCircuits.Cash.Proof.aj ℝ q4 q1410 q1411)
                                          let q1413 := RankCircuits.Cash.Proof.node q1139 q1335
                                          have q1414 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1139 q1335) (@RankCircuits.Cash.Proof.aj ℝ q4 q1413 q1402)
                                          have q1415 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1410 q1411) (RankCircuits.Cash.Proof.node q1413 q1402)
                                          have q1416 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1412 q1414 q1415
                                          let q1418 := RankCircuits.Cash.Proof.node q951 q1212
                                          have q1419 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q951 q1212) (@RankCircuits.Cash.Proof.aj ℝ q4 q1179 q1418)
                                          let q1420 := RankCircuits.Cash.Proof.node q1179 q1418
                                          have q1421 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1419 (@RankCircuits.Cash.Proof.aj ℝ q4 q1420 q1071)
                                          have q1422 := @RankCircuits.Cash.Proof.aj ℝ q4 q1051 (RankCircuits.Cash.Proof.node q1420 q1071)
                                          have q1423 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1421 q1422
                                          have q1424 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q256 (⟨0, 1, 31249999⟩) (⟨0, 128, 1953124⟩) (⟨0, 2049, 31249999⟩) rfl
                                          let q1425 := RankCircuits.Cash.Proof.leaf ⟨0, 2049, 31249999⟩ q256
                                          have q1426 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1424 (@RankCircuits.Cash.Proof.aj ℝ q4 q972 q1425)
                                          let q1427 := RankCircuits.Cash.Proof.node q972 q1425
                                          have q1428 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1426 (@RankCircuits.Cash.Proof.aj ℝ q4 q952 q1427)
                                          have q1429 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q998 (⟨0, 1, 999999999⟩) (⟨1, 0, 999999999⟩) rfl
                                          have q1430 := @RankCircuits.Cash.Proof.left0 ℝ _ q1012 q1035 q1190 RankCircuits.Cash.Proof.z q1035 q1429 (@RankCircuits.Cash.Proof.azl ℝ q4 q1035)
                                          let q1431 := RankCircuits.Cash.Proof.node q1035 q1053
                                          have q1432 := @RankCircuits.Cash.Proof.left0 ℝ _ q1056 q1053 q1190 q1035 q1431 q1430 (@RankCircuits.Cash.Proof.aj ℝ q4 q1035 q1053)
                                          let q1433 := RankCircuits.Cash.Proof.node q952 q1427
                                          have q1434 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1428 q1432 (@RankCircuits.Cash.Proof.aj ℝ q4 q1433 q1431)
                                          have q1435 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q541 (⟨31, 0, 58749999999⟩) (⟨3, 0, 46999999999⟩) (⟨139, 0, 234999999999⟩) rfl
                                          let q1436 := RankCircuits.Cash.Proof.leaf ⟨139, 0, 234999999999⟩ q541
                                          have q1437 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1435 (@RankCircuits.Cash.Proof.aj ℝ q4 q909 q1436)
                                          let q1438 := RankCircuits.Cash.Proof.node q909 q1436
                                          let q1439 := RankCircuits.Cash.Proof.node q1433 q1431
                                          have q1440 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1437 q1434 (@RankCircuits.Cash.Proof.aj ℝ q4 q1438 q1439)
                                          have q1441 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1438 q1439) q1113
                                          have q1442 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1440 q1441
                                          have q1443 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q957 (⟨256, 0, 624⟩) (⟨0, 256, 624⟩) rfl
                                          have q1444 := @RankCircuits.Cash.Proof.right0 ℝ _ q1213 q1255 q973 RankCircuits.Cash.Proof.z q1255 q1443 (@RankCircuits.Cash.Proof.azl ℝ q4 q1255)
                                          let q1445 := RankCircuits.Cash.Proof.node q1255 q1330
                                          have q1446 := @RankCircuits.Cash.Proof.right0 ℝ _ q1260 q1330 q973 q1255 q1445 q1444 (@RankCircuits.Cash.Proof.aj ℝ q4 q1255 q1330)
                                          have q1447 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1446 (@RankCircuits.Cash.Proof.aj ℝ q4 q1445 q1394)
                                          have q1448 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1098 (⟨1, 0, 499999999⟩) (⟨0, 1, 499999999⟩) rfl
                                          have q1449 := @RankCircuits.Cash.Proof.right1 ℝ _ q1194 q1191 q1114 RankCircuits.Cash.Proof.z q1194 q1448 (@RankCircuits.Cash.Proof.azr ℝ q4 q1194)
                                          let q1450 := RankCircuits.Cash.Proof.node q1138 q1194
                                          have q1451 := @RankCircuits.Cash.Proof.right1 ℝ _ q1138 q1195 q1114 q1194 q1450 q1449 (@RankCircuits.Cash.Proof.aj ℝ q4 q1138 q1194)
                                          have q1452 := @RankCircuits.Cash.Proof.aj ℝ q4 q1450 (RankCircuits.Cash.Proof.node q1445 q1394)
                                          have q1453 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1451 q1447 q1452
                                          have q1454 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1442 q1453 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q1455 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1423 q1454 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          let q1456 := RankCircuits.Cash.Proof.node q910 q1365
                                          have q1457 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q910 q1365) (@RankCircuits.Cash.Proof.aj ℝ q4 q1013 q1456)
                                          let q1458 := RankCircuits.Cash.Proof.node q1013 q1456
                                          have q1459 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1457 (@RankCircuits.Cash.Proof.aj ℝ q4 q1458 q985)
                                          let q1460 := RankCircuits.Cash.Proof.node q1458 q985
                                          have q1461 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1459 (@RankCircuits.Cash.Proof.aj ℝ q4 q1400 q1460)
                                          let q1462 := RankCircuits.Cash.Proof.node q1088 q1139
                                          have q1463 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1088 q1139) (@RankCircuits.Cash.Proof.aj ℝ q4 q1462 q1335)
                                          have q1464 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1462 q1335) (RankCircuits.Cash.Proof.node q1400 q1460)
                                          have q1465 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1463 q1461 q1464
                                          have q1466 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1455 q1465 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q1468 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q228 (⟨0, 1, 31249999⟩) (⟨1, 0, 31249999⟩) rfl
                                          have q1469 := @RankCircuits.Cash.Proof.left0 ℝ _ q247 q881 q1051 RankCircuits.Cash.Proof.z q881 q1468 (@RankCircuits.Cash.Proof.azl ℝ q4 q881)
                                          have q1470 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q752 (⟨0, 1, 15624999⟩) (⟨1, 0, 15624999⟩) rfl
                                          have q1471 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q792 (⟨0, 1, 58749999999⟩) (⟨1, 0, 58749999999⟩) rfl
                                          have q1472 := @RankCircuits.Cash.Proof.left1 ℝ _ q784 q799 q1034 RankCircuits.Cash.Proof.z q784 q1471 (@RankCircuits.Cash.Proof.azr ℝ q4 q784)
                                          let q1473 := RankCircuits.Cash.Proof.node q784 q846
                                          have q1474 := @RankCircuits.Cash.Proof.left0 ℝ _ q819 q846 q1034 q784 q1473 q1472 (@RankCircuits.Cash.Proof.aj ℝ q4 q784 q846)
                                          have q1475 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1470 q1474 (@RankCircuits.Cash.Proof.azl ℝ q4 q1473)
                                          have q1476 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q599 (⟨0, 1, 3671874999⟩) (⟨1, 0, 3671874999⟩) rfl
                                          have q1477 := @RankCircuits.Cash.Proof.left1 ℝ _ q591 q628 q1179 RankCircuits.Cash.Proof.z q591 q1476 (@RankCircuits.Cash.Proof.azr ℝ q4 q591)
                                          have q1478 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q712 (⟨0, 128, 624⟩) (⟨128, 0, 624⟩) rfl
                                          have q1479 := @RankCircuits.Cash.Proof.right1 ℝ _ q951 q1212 q720 RankCircuits.Cash.Proof.z q951 q1478 (@RankCircuits.Cash.Proof.azr ℝ q4 q951)
                                          let q1480 := RankCircuits.Cash.Proof.node q591 q951
                                          have q1481 := @RankCircuits.Cash.Proof.both ℝ _ q733 q720 q1179 q1418 q591 q951 q1480 q1477 q1479 (@RankCircuits.Cash.Proof.aj ℝ q4 q591 q951)
                                          have q1482 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1481 q1475 (@RankCircuits.Cash.Proof.aj ℝ q4 q1480 q1473)
                                          have q1483 := @RankCircuits.Cash.Proof.aj ℝ q4 q881 (RankCircuits.Cash.Proof.node q1480 q1473)
                                          have q1484 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1469 q1482 q1483
                                          have q1485 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q755 (⟨1, 0, 31249999⟩) (⟨0, 1, 31249999⟩) rfl
                                          have q1486 := @RankCircuits.Cash.Proof.right1 ℝ _ q1035 q1053 q772 RankCircuits.Cash.Proof.z q1035 q1485 (@RankCircuits.Cash.Proof.azr ℝ q4 q1035)
                                          have q1487 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q8 (⟨0, 16, 124⟩) (⟨0, 512, 624⟩) (⟨0, 592, 624⟩) rfl
                                          have q1488 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q256 (⟨3109, 0, 31249999⟩) (⟨0, 2049, 31249999⟩) (⟨53, 0, 1562499⟩) rfl
                                          have q1489 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1487 q1488 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          let q1490 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 592, 624⟩ q8) (RankCircuits.Cash.Proof.leaf ⟨53, 0, 1562499⟩ q256)
                                          have q1491 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1489 (@RankCircuits.Cash.Proof.aj ℝ q4 q952 q1490)
                                          let q1492 := RankCircuits.Cash.Proof.node q952 q1490
                                          have q1493 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1491 q1486 (@RankCircuits.Cash.Proof.aj ℝ q4 q1492 q1035)
                                          have q1494 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q541 (⟨1, 0, 3671874999⟩) (⟨139, 0, 234999999999⟩) (⟨203, 0, 234999999999⟩) rfl
                                          let q1495 := RankCircuits.Cash.Proof.leaf ⟨203, 0, 234999999999⟩ q541
                                          have q1496 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1494 (@RankCircuits.Cash.Proof.aj ℝ q4 q909 q1495)
                                          have q1497 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q909 q1495) (RankCircuits.Cash.Proof.node q1492 q1035)
                                          have q1498 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1496 q1493 q1497
                                          have q1499 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q830 (⟨1, 0, 249999999⟩) (⟨0, 1, 249999999⟩) rfl
                                          have q1500 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1498 q1499 (@RankCircuits.Cash.Proof.azr ℝ _ _)
                                          have q1501 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q806 (⟨1, 0, 14687499999⟩) (⟨0, 1, 14687499999⟩) rfl
                                          have q1502 := @RankCircuits.Cash.Proof.right0 ℝ _ q1255 q1330 q815 RankCircuits.Cash.Proof.z q1330 q1501 (@RankCircuits.Cash.Proof.azl ℝ q4 q1330)
                                          have q1503 := @RankCircuits.Cash.Proof.right0 ℝ _ q1445 q1394 q815 q1330 (RankCircuits.Cash.Proof.node q1330 q1394) q1502 (@RankCircuits.Cash.Proof.aj ℝ q4 q1330 q1394)
                                          have q1504 := @RankCircuits.Cash.Proof.aj ℝ q4 q1450 (RankCircuits.Cash.Proof.node q1330 q1394)
                                          have q1505 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1503 q1504
                                          have q1506 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1500 q1505 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q1507 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1484 q1506 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q1508 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q603 (⟨1, 0, 3671874999⟩) (⟨0, 31, 117499999999⟩) (⟨1, 0, 117499999999⟩) rfl
                                          let q1509 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 117499999999⟩ q603
                                          let q1510 := RankCircuits.Cash.Proof.node q683 q1139
                                          have q1511 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1508 (@RankCircuits.Cash.Proof.aj ℝ q4 q683 q1139) (@RankCircuits.Cash.Proof.aj ℝ q4 q1509 q1510)
                                          let q1512 := RankCircuits.Cash.Proof.node q1335 q707
                                          have q1513 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q707 q1335) (@RankCircuits.Cash.Proof.aj ℝ q4 q1512 q887)
                                          let q1514 := RankCircuits.Cash.Proof.node q1509 q1510
                                          let q1515 := RankCircuits.Cash.Proof.node q1512 q887
                                          have q1516 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1511 q1513 (@RankCircuits.Cash.Proof.aj ℝ q4 q1514 q1515)
                                          let q1517 := RankCircuits.Cash.Proof.node q708 q1257
                                          have q1518 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q708 q1257) (@RankCircuits.Cash.Proof.aj ℝ q4 q1517 q1390)
                                          let q1519 := RankCircuits.Cash.Proof.node q248 q985
                                          have q1520 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q248 q985) (@RankCircuits.Cash.Proof.aj ℝ q4 q1458 q1519)
                                          let q1521 := RankCircuits.Cash.Proof.node q1517 q1390
                                          let q1522 := RankCircuits.Cash.Proof.node q1458 q1519
                                          have q1523 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1518 q1520 (@RankCircuits.Cash.Proof.aj ℝ q4 q1521 q1522)
                                          have q1524 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1514 q1515) (RankCircuits.Cash.Proof.node q1521 q1522)
                                          have q1525 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1516 q1523 q1524
                                          have q1526 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1507 q1525 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q1528 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q603 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1529 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q603 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1530 := @RankCircuits.Cash.Proof.left1 ℝ _ q1341 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q603) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q603) RankCircuits.Cash.Proof.z q1341 q1529
                                            (@RankCircuits.Cash.Proof.azr ℝ q4 q1341)
                                          have q1531 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q605 q1344 q1283 q1528 q1530
                                          have q1532 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1531)
                                          have q1533 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 234999999999⟩) (⟨1, 0, 234999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1340) rfl
                                          have q1534 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 234999999999⟩) (⟨0, 1, 117499999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q603) rfl
                                          let q1535 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 234999999999⟩ q1340
                                          let q1536 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 117499999999⟩ q603
                                          have q1537 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1533 q1534 (@RankCircuits.Cash.Proof.aj ℝ q4 q1535 q1536)
                                          have q1538 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q274
                                          have q1539 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q270
                                          let q1540 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q274) 1 RankCircuits.Cash.Proof.eps
                                          have q1541 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1540 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1542 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1540 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q1543 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q270) 1 RankCircuits.Cash.Proof.eps
                                          have q1544 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1543)
                                          have q1545 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1542 q1544
                                          have q1546 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1538 q1539 q272 q1541 q1545
                                          have q1547 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1543 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1548 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1540) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1543) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1540)
                                            (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1543) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1542 q1547 q114
                                          have q1549 := RankCircuits.Cash.L.negD _ _ 4 q1548 (RankCircuits.Cash.L.packD _ _ q1546)
                                          have q1550 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1540) (@Eq.refl Bool true)
                                          have q1551 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1543) (@Eq.refl Bool true)
                                          let q1552 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1540
                                          let q1553 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1543
                                          have q1554 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1550 q1551 (@RankCircuits.Cash.Proof.aj ℝ q4 q1552 q1553)
                                          have q1555 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1554 q1549
                                          have q1556 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1552 q1553) RankCircuits.Cash.Proof.Kind.eq q1555
                                          have q1557 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1249⟩) (⟨0, 1, 1249⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1540) rfl
                                          have q1558 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 1249⟩) (⟨1, 0, 2499⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1543) rfl
                                          let q1559 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1249⟩ q1540
                                          let q1560 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 2499⟩ q1543
                                          have q1561 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1557 q1558 (@RankCircuits.Cash.Proof.aj ℝ q4 q1559 q1560)
                                          have q1562 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1019 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1563 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 240 RankCircuits.Cash.Proof.eps))
                                          have q1564 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1019 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q1565 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                            (RankCircuits.Cash.Proof.pre q2 240 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                                          let q1566 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1565
                                          have q1567 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1564 (@RankCircuits.Cash.Proof.azl ℝ q4 q1566)
                                          have q1568 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1017 q1563 q1301 q1562 q1567
                                          have q1569 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1565 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1570 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1564 q1569 q114
                                          have q1571 := RankCircuits.Cash.L.negD _ _ 4 q1570 (RankCircuits.Cash.L.packD _ _ q1568)
                                          have q1572 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1019) rfl
                                          have q1573 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1565) rfl
                                          have q1574 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1572 q1573 (@RankCircuits.Cash.Proof.aj ℝ _ q1020 _)
                                          have q1575 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1574 q1571
                                          have q1576 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1020 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1565)) RankCircuits.Cash.Proof.Kind.eq q1575
                                          have q1577 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 117499999999⟩) (⟨1, 0, 117499999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1019) rfl
                                          have q1578 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 117499999999⟩) (⟨0, 1, 234999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1565) rfl
                                          have q1579 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1577 q1578 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q1580 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1556 q1561) (RankCircuits.Cash.Proof.heqMul _ _ _ q1576 q1579)
                                            (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q1559 q1560 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1559 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1560))
                                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          have q1581 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1532 q1537) q1580 (@RankCircuits.Cash.Proof.both ℝ _ q1535 q1536 _ _ _ _ _
                                            (@RankCircuits.Cash.Proof.ajs ℝ _ q1535 _) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q1560 q1536 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1536 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1560))
                                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          have q1582 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q659 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1583 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q659 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1584 := @RankCircuits.Cash.Proof.left1 ℝ _ q1382 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q659) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q659) RankCircuits.Cash.Proof.z q1382 q1583
                                            (@RankCircuits.Cash.Proof.azr ℝ q4 q1382)
                                          have q1585 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q662 q1368 q293 q1582 q1584
                                          have q1586 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1585)
                                          have q1587 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 624⟩) (⟨8, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1370) rfl
                                          have q1588 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 624⟩) (⟨0, 16, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q659) rfl
                                          let q1589 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 624⟩ q1370
                                          let q1590 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 624⟩ q659
                                          have q1591 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1587 q1588 (@RankCircuits.Cash.Proof.aj ℝ q4 q1589 q1590)
                                          have q1592 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q902 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1593 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q902 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1594 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1128)
                                          have q1595 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1593 q1594
                                          have q1596 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q898 q1125 q500 q1592 q1595
                                          have q1597 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1598 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q902) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1128) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q902)
                                            (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1128) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1593 q1597 q114
                                          have q1599 := RankCircuits.Cash.L.negD _ _ 4 q1598 (RankCircuits.Cash.L.packD _ _ q1596)
                                          have q1600 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q902) rfl
                                          have q1601 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1128) rfl
                                          let q1602 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1128
                                          have q1603 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1600 q1601 (@RankCircuits.Cash.Proof.aj ℝ q4 q903 q1602)
                                          have q1604 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1603 q1599
                                          have q1605 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q903 q1602) RankCircuits.Cash.Proof.Kind.eq q1604
                                          have q1606 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 1953124⟩) (⟨0, 8, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q902) rfl
                                          have q1607 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 1953124⟩) (⟨4, 0, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1128) rfl
                                          let q1608 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 1953124⟩ q902
                                          let q1609 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 1953124⟩ q1128
                                          have q1610 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1606 q1607 (@RankCircuits.Cash.Proof.aj ℝ q4 q1608 q1609)
                                          have q1611 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1586 q1591) (RankCircuits.Cash.Proof.heqMul _ _ _ q1605 q1610)
                                            (@RankCircuits.Cash.Proof.both ℝ _ q1589 q1590 q1608 q1609 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q1589 q1608) (@RankCircuits.Cash.Proof.aj ℝ _ q1590 q1609) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          have q1612 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1581 q1611 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                            (@RankCircuits.Cash.Proof.both ℝ _ _ q1535 q1608 q1589 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q1608) (@RankCircuits.Cash.Proof.aj ℝ _ q1535 q1589) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                            (@RankCircuits.Cash.Proof.left0 ℝ _ _ q1560 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1560)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          have q1613 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q266
                                          let q1614 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q266) 1 RankCircuits.Cash.Proof.eps
                                          have q1615 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1614 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1616 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1614 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1617 := @RankCircuits.Cash.Proof.left1 ℝ _ q254 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1614) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1614) RankCircuits.Cash.Proof.z q254 q1616
                                            (@RankCircuits.Cash.Proof.azr ℝ q4 q254)
                                          have q1618 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1613 q258 q264 q1615 q1617
                                          have q1619 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1618)
                                          have q1620 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 9999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q253) rfl
                                          have q1621 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 4999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1614) (@Eq.refl Bool true)
                                          let q1622 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 9999⟩ q253
                                          let q1623 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 4999⟩ q1614
                                          have q1624 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1620 q1621 (@RankCircuits.Cash.Proof.aj ℝ q4 q1622 q1623)
                                          have q1625 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1565 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1626 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1565 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1627 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1626 (@RankCircuits.Cash.Proof.azl ℝ q4 q1316)
                                          have q1628 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1563 q1274 q1304 q1625 q1627
                                          have q1629 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1273 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1630 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1626 q1629 q114
                                          have q1631 := RankCircuits.Cash.L.negD _ _ 4 q1630 (RankCircuits.Cash.L.packD _ _ q1628)
                                          have q1632 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1565) rfl
                                          have q1633 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1273) rfl
                                          have q1634 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1632 q1633 (@RankCircuits.Cash.Proof.aj ℝ _ q1566 _)
                                          have q1635 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1634 q1631
                                          have q1636 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1566 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1273)) RankCircuits.Cash.Proof.Kind.eq q1635
                                          have q1637 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 234999999999⟩) (⟨1, 0, 234999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1565) rfl
                                          have q1638 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 234999999999⟩) (⟨0, 1, 469999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1273) rfl
                                          have q1639 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1637 q1638 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q1640 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1619 q1624) (RankCircuits.Cash.Proof.heqMul _ _ _ q1636 q1639)
                                            (@RankCircuits.Cash.Proof.left1 ℝ _ q1622 q1623 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q1623 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1623 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                            (@RankCircuits.Cash.Proof.aj ℝ _ q1622 _))
                                          let q1642 := RankCircuits.Cash.Proof.node q378 (RankCircuits.Cash.Proof.node q701 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q976))
                                          have q1643 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q700 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q1644 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q976)
                                          have q1645 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1643 q1644
                                          have q1646 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q377 q1645 q1644
                                          have q1647 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q696 q259 q975 q442 (@RankCircuits.Cash.Proof.ajs ℝ q4 q701 q378) q1646
                                          have q1648 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q256 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1649 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q700 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1650 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q976 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q1651 := @RankCircuits.Cash.Proof.both ℝ _ q701 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q976) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q700) (RankCircuits.Cash.Proof.leaf
                                            ⟨1, 0, 0⟩ q976) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1649 q1650 q114
                                          have q1652 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1648 q1651 q114
                                          have q1654 := fun (q1641 : RankCircuits.Cash.L.D q1642 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1647 (RankCircuits.Cash.L.refute _ _ q576) (RankCircuits.Cash.L.negD _ _ _ q1652 q1641)
                                          have q1655 := @RankCircuits.Cash.L.unpackD ℝ q4 q1642 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1654)
                                          have q1656 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7812499⟩) (⟨0, 1, 7812499⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q256) rfl
                                          have q1657 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7812499⟩) (⟨0, 1, 7812499⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q700) rfl
                                          have q1658 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 7812499⟩) (⟨1, 0, 7812499⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q976) rfl
                                          let q1659 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7812499⟩ q700
                                          let q1660 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7812499⟩ q976
                                          have q1661 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1657 q1658 (@RankCircuits.Cash.Proof.aj ℝ q4 q1659 q1660)
                                          let q1662 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7812499⟩ q256
                                          have q1663 := @RankCircuits.Cash.Proof.aj ℝ q4 q1662 (RankCircuits.Cash.Proof.node q1659 q1660)
                                          have q1664 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1656 q1661 q1663
                                          let q1665 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 469999999999⟩ q1273
                                          let q1666 := RankCircuits.Cash.Proof.node q1623 q1665
                                          let q1667 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 234999999999⟩ q1565
                                          let q1668 := RankCircuits.Cash.Proof.node q1666 q1659
                                          have q1669 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1666 q1659) (@RankCircuits.Cash.Proof.aj ℝ q4 q1667 q1668)
                                          let q1670 := RankCircuits.Cash.Proof.node q1667 q1668
                                          have q1671 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1669 (@RankCircuits.Cash.Proof.aj ℝ q4 q1670 q1660)
                                          have q1672 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1622 q1662) (RankCircuits.Cash.Proof.node q1670 q1660)
                                          have q1673 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1622 q1662) q1671 q1672
                                          have q1674 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1640 (RankCircuits.Cash.Proof.heqMul _ _ _ q1655 q1664) q1673
                                          let q1676 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q775
                                          let q1677 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1676 q203) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q397)
                                          have q1678 := @RankCircuits.Cash.Proof.left1 ℝ _ q1676 q203 q9 RankCircuits.Cash.Proof.z q1676 q200 (@RankCircuits.Cash.Proof.azr ℝ q4 q1676)
                                          have q1679 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q397 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q1680 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q1676 q203) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q397) q9 q398 q1676 RankCircuits.Cash.Proof.z q1676 q1678 q1679
                                            (@RankCircuits.Cash.Proof.azr ℝ q4 q1676)
                                          have q1681 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q393 q10 q774 q302 (@RankCircuits.Cash.Proof.ajs ℝ q4 q398 q9) q1680
                                          have q1682 := @RankCircuits.Cash.L.weaken ℝ _ q301 1 3 rfl (RankCircuits.Cash.L.refute _ _ q329)
                                          have q1684 := fun (q1675 : RankCircuits.Cash.L.D q1677 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1681 q1682 q1675
                                          have q1685 := @RankCircuits.Cash.L.unpackD ℝ q4 q1677 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1684)
                                          have q1686 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 624⟩) (⟨0, 32, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q397) rfl
                                          have q1687 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 624⟩) (⟨32, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q775) rfl
                                          have q1688 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 624⟩) (⟨0, 32, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                          let q1689 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 624⟩ q775
                                          let q1690 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 624⟩ q8
                                          have q1691 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1687 q1688 (@RankCircuits.Cash.Proof.aj ℝ q4 q1689 q1690)
                                          let q1692 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 624⟩ q397
                                          have q1693 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1689 q1690) q1692
                                          have q1694 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1691 q1686 q1693
                                          have q1695 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q285
                                          have q1696 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q281
                                          let q1697 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q285) 1 RankCircuits.Cash.Proof.eps
                                          have q1698 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1697 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1699 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1697 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q1700 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q281) 1 RankCircuits.Cash.Proof.eps
                                          let q1701 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1700
                                          have q1702 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1699 (@RankCircuits.Cash.Proof.azl ℝ q4 q1701)
                                          have q1703 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1695 q1696 q283 q1698 q1702
                                          have q1704 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1700 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1705 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1699 q1704 q114
                                          have q1706 := RankCircuits.Cash.L.negD _ _ 4 q1705 (RankCircuits.Cash.L.packD _ _ q1703)
                                          have q1707 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1697) (@Eq.refl Bool true)
                                          have q1708 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1700) rfl
                                          let q1709 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1697
                                          let q1710 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1700
                                          have q1711 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1707 q1708 (@RankCircuits.Cash.Proof.aj ℝ q4 q1709 q1710)
                                          have q1712 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1711 q1706
                                          have q1713 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1709 q1710) RankCircuits.Cash.Proof.Kind.eq q1712
                                          have q1714 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 624⟩) (⟨0, 2, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1697) rfl
                                          have q1715 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 624⟩) (⟨1, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1700) rfl
                                          let q1716 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 624⟩ q1697
                                          let q1717 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 624⟩ q1700
                                          have q1718 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1714 q1715 (@RankCircuits.Cash.Proof.aj ℝ q4 q1716 q1717)
                                          have q1719 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1685 q1694) (RankCircuits.Cash.Proof.heqMul _ _ _ q1713 q1718)
                                            (@RankCircuits.Cash.Proof.left1 ℝ _ _ q1692 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q1716 q1717 q1692 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1692 q1716)
                                            (@RankCircuits.Cash.Proof.aj ℝ _ _ q1717)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          let q1720 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 97 RankCircuits.Cash.Proof.eps)
                                          have q1721 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1720
                                          let q1722 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1720) 1 RankCircuits.Cash.Proof.eps
                                          have q1723 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1722 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1724 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1722 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1725 := @RankCircuits.Cash.Proof.left1 ℝ _ q427 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1722) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1722) RankCircuits.Cash.Proof.z q427 q1724
                                            (@RankCircuits.Cash.Proof.azr ℝ q4 q427)
                                          have q1726 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1721 q424 q506 q1723 q1725
                                          have q1727 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1726)
                                          have q1728 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1953124⟩) (⟨1, 0, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q422) rfl
                                          have q1729 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1953124⟩) (⟨0, 2, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1722) (@Eq.refl Bool true)
                                          let q1730 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1953124⟩ q422
                                          let q1731 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 1953124⟩ q1722
                                          have q1732 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1728 q1729 (@RankCircuits.Cash.Proof.aj ℝ q4 q1730 q1731)
                                          have q1733 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1719 (RankCircuits.Cash.Proof.heqMul _ _ _ q1727 q1732) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                                            (@RankCircuits.Cash.Proof.both ℝ _ _ q1717 q1730 q1731 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1730) (@RankCircuits.Cash.Proof.ajs ℝ _ q1717 q1731) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          let q1734 := RankCircuits.Cash.Proof.node q1622 q1689
                                          let q1735 := RankCircuits.Cash.Proof.node q1690 q1662
                                          have q1736 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1622 q1689) (@RankCircuits.Cash.Proof.ajs ℝ q4 q1662 q1690) (@RankCircuits.Cash.Proof.aj ℝ q4 q1734 q1735)
                                          let q1737 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1692 q1716) q1730
                                          let q1738 := RankCircuits.Cash.Proof.node q1668 q1737
                                          have q1739 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1668 q1737) (@RankCircuits.Cash.Proof.aj ℝ q4 q1667 q1738)
                                          let q1740 := RankCircuits.Cash.Proof.node q1717 q1660
                                          have q1741 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1660 q1717) (@RankCircuits.Cash.Proof.aj ℝ q4 q1731 q1740)
                                          let q1742 := RankCircuits.Cash.Proof.node q1667 q1738
                                          let q1743 := RankCircuits.Cash.Proof.node q1731 q1740
                                          have q1744 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1739 q1741 (@RankCircuits.Cash.Proof.aj ℝ q4 q1742 q1743)
                                          have q1745 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1734 q1735) (RankCircuits.Cash.Proof.node q1742 q1743)
                                          have q1746 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1736 q1744 q1745
                                          have q1747 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1674 q1733 q1746
                                          let q1748 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 117499999999⟩ q1019
                                          let q1749 := RankCircuits.Cash.Proof.node q1735 q1748
                                          have q1750 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1748 q1735) (@RankCircuits.Cash.Proof.aj ℝ q4 q1608 q1749)
                                          let q1751 := RankCircuits.Cash.Proof.node q1608 q1749
                                          let q1752 := RankCircuits.Cash.Proof.node q1535 q1589
                                          have q1753 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1750 (@RankCircuits.Cash.Proof.aj ℝ q4 q1751 q1752)
                                          have q1754 := @RankCircuits.Cash.Proof.aj ℝ q4 q1734 (RankCircuits.Cash.Proof.node q1751 q1752)
                                          have q1755 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1753 q1754
                                          have q1756 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1565 (⟨0, 1, 234999999999⟩) (⟨1, 0, 234999999999⟩) rfl
                                          have q1757 := @RankCircuits.Cash.Proof.left1 ℝ _ q1559 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 234999999999⟩ q1565) q1667 RankCircuits.Cash.Proof.z q1559 q1756 (@RankCircuits.Cash.Proof.azr ℝ q4 q1559)
                                          have q1758 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1757 (@RankCircuits.Cash.Proof.aj ℝ q4 q1536 q1559)
                                          let q1759 := RankCircuits.Cash.Proof.node q1536 q1559
                                          let q1760 := RankCircuits.Cash.Proof.node q1590 q1609
                                          have q1761 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1758 (@RankCircuits.Cash.Proof.aj ℝ q4 q1759 q1760)
                                          let q1762 := RankCircuits.Cash.Proof.node q1759 q1760
                                          have q1763 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1761 (@RankCircuits.Cash.Proof.aj ℝ q4 q1762 q1738)
                                          let q1764 := RankCircuits.Cash.Proof.node q1560 q1740
                                          have q1765 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1560 q1740) (@RankCircuits.Cash.Proof.aj ℝ q4 q1731 q1764)
                                          have q1766 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1762 q1738) (RankCircuits.Cash.Proof.node q1731 q1764)
                                          have q1767 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1763 q1765 q1766
                                          have q1768 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1755 q1767 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q1769 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1612 q1747 q1768
                                          have q1770 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q419 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1771 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q419 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1772 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q697)
                                          have q1773 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1771 q1772
                                          have q1774 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q425 q695 q434 q1770 q1773
                                          have q1775 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q697 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1776 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q419) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q697) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q419)
                                            (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q697) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1771 q1775 q114
                                          have q1777 := RankCircuits.Cash.L.negD _ _ 4 q1776 (RankCircuits.Cash.L.packD _ _ q1774)
                                          have q1778 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q419) rfl
                                          have q1779 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q697) rfl
                                          let q1780 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q697
                                          have q1781 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1778 q1779 (@RankCircuits.Cash.Proof.aj ℝ q4 q420 q1780)
                                          have q1782 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1781 q1777
                                          have q1783 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q420 q1780) RankCircuits.Cash.Proof.Kind.eq q1782
                                          have q1784 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1953124⟩) (⟨0, 1, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q419) rfl
                                          have q1785 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 1953124⟩) (⟨1, 0, 3906249⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q697) rfl
                                          let q1786 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1953124⟩ q419
                                          let q1787 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3906249⟩ q697
                                          have q1788 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1784 q1785 (@RankCircuits.Cash.Proof.aj ℝ q4 q1786 q1787)
                                          let q1790 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1231) 1 RankCircuits.Cash.Proof.eps
                                          let q1791 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q542 q1165) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1790)
                                          have q1792 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1231
                                          have q1793 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1164 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q1794 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q609 q1793 q114
                                          let q1795 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1790
                                          have q1796 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1794 (@RankCircuits.Cash.Proof.azl ℝ q4 q1795)
                                          have q1797 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1162 q536 q1792 q1232 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1165 q542) q1796
                                          have q1798 := @RankCircuits.Cash.L.weaken ℝ _ q1231 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1237)
                                          have q1800 := fun (q1789 : RankCircuits.Cash.L.D q1791 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1797 q1798 (@RankCircuits.Cash.L.negD ℝ _ q1791 _ 3
                                            (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q1795 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q542 q1165 q601 _ _ _ _ q1244 q1168 q114) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q1790 _ _
                                            (@Eq.refl Bool true)) q114) q1789)
                                          have q1801 := @RankCircuits.Cash.L.unpackD ℝ q4 q1791 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1800)
                                          have q1802 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7343749999⟩) (⟨0, 1, 7343749999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1790) rfl
                                          have q1803 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7343749999⟩) (⟨1, 0, 7343749999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) rfl
                                          have q1804 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7343749999⟩) (⟨1, 0, 7343749999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1164) rfl
                                          have q1805 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1803 q1804 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          let q1806 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7343749999⟩ q1164
                                          have q1807 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 7343749999⟩ q541) q1806) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 7343749999⟩ q1790)
                                          have q1808 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1805 q1802 q1807
                                          let q1810 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q378 q1132) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1722)
                                          have q1811 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1131 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q1812 := @RankCircuits.Cash.Proof.both ℝ _ q257 (RankCircuits.Cash.Proof.leaf
                                            ⟨0, 1, 0⟩ q1131) q378 q1132 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q377 q1811 q114
                                          have q1813 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1722)
                                          have q1814 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1812 q1813
                                          have q1815 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1127 q259 q1721 q504 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1132 q378) q1814
                                          have q1819 := fun (q1817 : RankCircuits.Cash.L.D q421 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q426 _ _ _ q1817 (@RankCircuits.Cash.L.topD ℝ q4 q255)
                                            (RankCircuits.Cash.L.refute _ _ q584) rfl
                                          have q1820 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q506)
                                          have q1821 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q1819) q1820
                                          have q1823 := fun (q1816 : RankCircuits.Cash.L.D q1720 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q506 _ _ _ q1816 (@RankCircuits.Cash.L.topD ℝ q4 q1720) q1821 rfl
                                          have q1824 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1722 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q1825 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1131 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1826 := @RankCircuits.Cash.Proof.both ℝ _ q378 q1132 q257 (RankCircuits.Cash.Proof.leaf
                                            ⟨0, 1, 0⟩ q1131) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1648 q1825 q114
                                          have q1827 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1826 q1824 q114
                                          have q1829 := fun (q1809 : RankCircuits.Cash.L.D q1810 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1815 (RankCircuits.Cash.L.refute _ _ q1823) (RankCircuits.Cash.L.negD _ _ _ q1827 q1809)
                                          have q1830 := @RankCircuits.Cash.L.unpackD ℝ q4 q1810 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1829)
                                          have q1831 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 1953124⟩) (⟨2, 0, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1722) rfl
                                          have q1832 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 1953124⟩) (⟨0, 2, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q256) rfl
                                          have q1833 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 1953124⟩) (⟨0, 2, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1131) rfl
                                          let q1834 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 1953124⟩ q256
                                          let q1835 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 1953124⟩ q1131
                                          have q1836 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1832 q1833 (@RankCircuits.Cash.Proof.aj ℝ q4 q1834 q1835)
                                          let q1837 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 1953124⟩ q1722
                                          have q1838 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1834 q1835) q1837
                                          have q1839 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1836 q1831 q1838
                                          have q1840 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1790 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1841 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1790 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1842 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1790) q1218 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1790) RankCircuits.Cash.Proof.z q1218 q1841
                                            (@RankCircuits.Cash.Proof.azl ℝ q4 q1218)
                                          have q1843 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1792 q1220 q1229 q1840 q1842
                                          have q1844 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1841 q1243 q114
                                          have q1845 := RankCircuits.Cash.L.negD _ _ 4 q1844 (RankCircuits.Cash.L.packD _ _ q1843)
                                          have q1846 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1790) rfl
                                          have q1847 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1217) rfl
                                          have q1848 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1846 q1847 (@RankCircuits.Cash.Proof.aj ℝ _ q1795 _)
                                          have q1849 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1848 q1845
                                          have q1850 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1795 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1217)) RankCircuits.Cash.Proof.Kind.eq q1849
                                          have q1851 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7343749999⟩) (⟨1, 0, 7343749999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1790) rfl
                                          have q1852 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 7343749999⟩) (⟨0, 1, 14687499999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1217) rfl
                                          have q1853 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1851 q1852 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q1854 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1830 q1839) (RankCircuits.Cash.Proof.heqMul _ _ _ q1850 q1853)
                                            (@RankCircuits.Cash.Proof.left1 ℝ _ _ q1837 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q1837 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1837 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          have q1855 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1801 q1808) q1854 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                            (@RankCircuits.Cash.Proof.both ℝ _ _ q1806 q1834 q1835 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1834) (@RankCircuits.Cash.Proof.ajs ℝ _ q1806 q1835) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                            (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q1790 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          have q1856 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1783 q1788) q1855 (@RankCircuits.Cash.Proof.both ℝ _ q1786 q1787 _ _ _ _ _
                                            (@RankCircuits.Cash.Proof.aj ℝ _ q1786 _) (@RankCircuits.Cash.Proof.aj ℝ _ q1787 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          have q1857 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q278
                                          let q1858 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q278) 1 RankCircuits.Cash.Proof.eps
                                          have q1859 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1858 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1860 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1858 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1861 := @RankCircuits.Cash.Proof.left1 ℝ _ q1552 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1858) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1858) RankCircuits.Cash.Proof.z q1552 q1860
                                            (@RankCircuits.Cash.Proof.azr ℝ q4 q1552)
                                          have q1862 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1857 q1538 q276 q1859 q1861
                                          have q1863 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1862)
                                          have q1864 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1249⟩) (⟨1, 0, 1249⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1540) rfl
                                          have q1865 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1249⟩) (⟨0, 1, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1858) (@Eq.refl Bool true)
                                          let q1866 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1249⟩ q1540
                                          have q1867 := @RankCircuits.Cash.Proof.aj ℝ q4 q1866 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 624⟩ q1858)
                                          have q1868 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1864 q1865 q1867
                                          have q1869 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1373 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1870 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1373 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1871 := @RankCircuits.Cash.Proof.left1 ℝ _ q1709 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1373) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1373) RankCircuits.Cash.Proof.z q1709 q1870
                                            (@RankCircuits.Cash.Proof.azr ℝ q4 q1709)
                                          have q1872 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1369 q1695 q287 q1869 q1871
                                          have q1873 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1872)
                                          have q1874 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 624⟩) (⟨2, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1697) rfl
                                          have q1875 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 624⟩) (⟨0, 4, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1373) rfl
                                          let q1876 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 624⟩ q1697
                                          let q1877 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 624⟩ q1373
                                          have q1878 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1874 q1875 (@RankCircuits.Cash.Proof.aj ℝ q4 q1876 q1877)
                                          have q1879 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1863 q1868) (RankCircuits.Cash.Proof.heqMul _ _ _ q1873 q1878)
                                            (@RankCircuits.Cash.Proof.both ℝ _ q1866 _ q1876 q1877 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1866 q1876) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1877) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          have q1880 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1856 q1879 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                                            (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          have q1881 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1244 q540 q114
                                          have q1884 := fun (q1882 : RankCircuits.Cash.L.D q545 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q536 (RankCircuits.Cash.L.linkGiven _ _ _ q520 q521) q538 q543 1 _ 6 _
                                            (RankCircuits.Cash.L.packD _ _ q522) (@RankCircuits.Cash.L.topD ℝ q4 q488) q534 q1882 rfl
                                          have q1885 := RankCircuits.Cash.L.negD _ _ _ q1881 (RankCircuits.Cash.L.refute _ _ q1884)
                                          have q1886 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q601 q1006) RankCircuits.Cash.Proof.Kind.ge q1885
                                          have q1887 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999⟩) rfl
                                          have q1888 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999999⟩) (⟨0, 1, 999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) rfl
                                          have q1889 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999⟩) (⟨1, 0, 999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q539) rfl
                                          have q1890 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1888 q1889 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q1891 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1886 q1887 q1890
                                          have q1892 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q935 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1893 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q935 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1894 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q899)
                                          have q1895 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1893 q1894
                                          have q1896 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q931 q896 q496 q1892 q1895
                                          have q1897 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q899 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q1898 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q935) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q899) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q935)
                                            (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q899) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1893 q1897 q114
                                          have q1899 := RankCircuits.Cash.L.negD _ _ 4 q1898 (RankCircuits.Cash.L.packD _ _ q1896)
                                          have q1900 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q935) rfl
                                          have q1901 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q899) rfl
                                          let q1902 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q899
                                          have q1903 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1900 q1901 (@RankCircuits.Cash.Proof.aj ℝ q4 q936 q1902)
                                          have q1904 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q221 q1903 q1899
                                          have q1905 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q936 q1902) RankCircuits.Cash.Proof.Kind.eq q1904
                                          have q1906 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 1953124⟩) (⟨0, 32, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q935) rfl
                                          have q1907 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 1953124⟩) (⟨16, 0, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q899) rfl
                                          let q1908 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 1953124⟩ q935
                                          let q1909 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 1953124⟩ q899
                                          have q1910 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1906 q1907 (@RankCircuits.Cash.Proof.aj ℝ q4 q1908 q1909)
                                          have q1911 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1543 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1912 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1543 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1913 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1614)
                                          have q1914 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1912 q1913
                                          have q1915 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1539 q1613 q268 q1911 q1914
                                          have q1916 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1915)
                                          have q1917 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4999⟩) (⟨1, 0, 4999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1614) rfl
                                          have q1918 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 4999⟩) (⟨0, 1, 2499⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1543) rfl
                                          let q1919 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 4999⟩ q1614
                                          let q1920 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 2499⟩ q1543
                                          have q1921 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1917 q1918 (@RankCircuits.Cash.Proof.aj ℝ q4 q1919 q1920)
                                          have q1922 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1342 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1923 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1342 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1924 := @RankCircuits.Cash.Proof.left1 ℝ _ q1271 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1342) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1342) RankCircuits.Cash.Proof.z q1271 q1923
                                            (@RankCircuits.Cash.Proof.azr ℝ q4 q1271)
                                          have q1925 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1345 q1275 q1277 q1922 q1924
                                          have q1926 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1925)
                                          have q1927 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 469999999999⟩) (⟨1, 0, 469999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1270) rfl
                                          have q1928 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 469999999999⟩) (⟨0, 1, 234999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1342) rfl
                                          let q1929 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 469999999999⟩ q1270
                                          let q1930 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 234999999999⟩ q1342
                                          have q1931 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1927 q1928 (@RankCircuits.Cash.Proof.aj ℝ q4 q1929 q1930)
                                          have q1932 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1916 q1921) (RankCircuits.Cash.Proof.heqMul _ _ _ q1926 q1931)
                                            (@RankCircuits.Cash.Proof.right1 ℝ _ q1929 q1930 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q1919 q1920 q1930 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1920 q1930)
                                            (@RankCircuits.Cash.Proof.aj ℝ _ q1919 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q1929 _))
                                          have q1933 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1905 q1910) q1932
                                            (@RankCircuits.Cash.Proof.both ℝ _ q1908 q1909 q1929 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1908 q1929) (@RankCircuits.Cash.Proof.right1 ℝ _ q1919 _ q1909 _ _
                                            (@RankCircuits.Cash.Proof.aj ℝ _ q1909 _) (@RankCircuits.Cash.Proof.aj ℝ _ q1919 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          have q1934 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1891 q1933 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                            (@RankCircuits.Cash.Proof.right0 ℝ _ q1908 q1929 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1908) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1929)) (@RankCircuits.Cash.Proof.right1 ℝ _ q1919 _ _ _ _
                                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q1919 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          let q1936 := RankCircuits.Cash.Proof.node q9 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1858) q1701)
                                          have q1937 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1700 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          let q1938 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1858
                                          have q1939 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1937 (@RankCircuits.Cash.Proof.azr ℝ q4 q1938)
                                          have q1940 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q200 q1939 (@RankCircuits.Cash.Proof.azl ℝ q4 q1938)
                                          have q1941 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1696 q10 q1857 q279 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1701 q9) q1940
                                          have q1942 := @RankCircuits.Cash.L.weaken ℝ _ q278 1 3 rfl (RankCircuits.Cash.L.refute _ _ q343)
                                          have q1943 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1858 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q1944 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1858) q1701 q1938 (RankCircuits.Cash.Proof.leaf
                                            ⟨0, 1, 0⟩ q1700) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1943 q1704 q114
                                          have q1945 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q671 q1944 q114
                                          have q1947 := fun (q1935 : RankCircuits.Cash.L.D q1936 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1941 q1942 (RankCircuits.Cash.L.negD _ _ _ q1945 q1935)
                                          have q1948 := @RankCircuits.Cash.L.unpackD ℝ q4 q1936 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1947)
                                          have q1949 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 624⟩) (⟨0, 1, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                          have q1950 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 624⟩) (⟨1, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1858) rfl
                                          have q1951 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 624⟩) (⟨0, 1, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1700) rfl
                                          let q1952 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 624⟩ q1858
                                          let q1953 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 624⟩ q1700
                                          have q1954 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1950 q1951 (@RankCircuits.Cash.Proof.aj ℝ q4 q1952 q1953)
                                          let q1955 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 624⟩ q8
                                          have q1956 := @RankCircuits.Cash.Proof.aj ℝ q4 q1955 (RankCircuits.Cash.Proof.node q1952 q1953)
                                          have q1957 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1949 q1954 q1956
                                          have q1958 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q231 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1959 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q231 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q1960 := @RankCircuits.Cash.Proof.left1 ℝ _ q839 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q231) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q231) RankCircuits.Cash.Proof.z q839 q1959
                                            (@RankCircuits.Cash.Proof.azr ℝ q4 q839)
                                          have q1961 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q225 q825 q459 q1958 q1960
                                          have q1962 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1961)
                                          have q1963 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 124999999⟩) (⟨1, 0, 124999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q827) rfl
                                          have q1964 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 124999999⟩) (⟨0, 1, 62499999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q231) rfl
                                          let q1965 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 124999999⟩ q827
                                          let q1966 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 62499999⟩ q231
                                          have q1967 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1963 q1964 (@RankCircuits.Cash.Proof.aj ℝ q4 q1965 q1966)
                                          let q1969 := RankCircuits.Cash.Proof.node q944 (RankCircuits.Cash.Proof.node q257 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1144))
                                          have q1970 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1144 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q1971 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q377 q1970 q114
                                          have q1972 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1971 (@RankCircuits.Cash.Proof.azr ℝ q4 q944)
                                          have q1973 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1141 q259 q929 q492 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1145 q378) q1972
                                          have q1976 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q494)
                                          have q1978 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q496)
                                          have q1980 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q498)
                                          have q1982 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q500)
                                          have q1985 := fun (q1983 : RankCircuits.Cash.L.D q1126 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q504 _ _ _ q1983 (@RankCircuits.Cash.L.topD ℝ q4 q255)
                                            (RankCircuits.Cash.L.refute _ _ q1823) rfl
                                          have q1986 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q502)
                                          have q1987 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q1985) q1986
                                          have q1989 := fun (q1981 : RankCircuits.Cash.L.D q1124 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q502 _ 5 _ q1981 q1982 q1987 rfl
                                          have q1991 := fun (q1979 : RankCircuits.Cash.L.D q897 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q500 _ 5 _ q1979 q1980 (RankCircuits.Cash.L.refute _ _ q1989) rfl
                                          have q1993 := fun (q1977 : RankCircuits.Cash.L.D q895 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q498 _ 5 _ q1977 q1978 (RankCircuits.Cash.L.refute _ _ q1991) rfl
                                          have q1995 := fun (q1975 : RankCircuits.Cash.L.D q930 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q496 _ 5 _ q1975 q1976 (RankCircuits.Cash.L.refute _ _ q1993) rfl
                                          have q1997 := fun (q1974 : RankCircuits.Cash.L.D q928 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q494 _ _ _ q1974 (@RankCircuits.Cash.L.topD ℝ q4 q928)
                                            (RankCircuits.Cash.L.refute _ _ q1995) rfl
                                          have q1999 := fun (q1968 : RankCircuits.Cash.L.D q1969 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1973 (RankCircuits.Cash.L.refute _ _ q1997) q1968
                                          have q2000 := @RankCircuits.Cash.L.unpackD ℝ q4 q1969 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1999)
                                          have q2001 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 1953124⟩) (⟨64, 0, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q932) rfl
                                          have q2002 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨64, 0, 1953124⟩) (⟨0, 64, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q256) rfl
                                          have q2003 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨64, 0, 1953124⟩) (⟨0, 64, 1953124⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1144) rfl
                                          have q2004 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2002 q2003 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          let q2005 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 1953124⟩ q932
                                          let q2006 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 1953124⟩ q256
                                          let q2007 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 1953124⟩ q1144
                                          have q2008 := @RankCircuits.Cash.Proof.aj ℝ q4 q2005 (RankCircuits.Cash.Proof.node q2006 q2007)
                                          have q2009 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2001 q2004 q2008
                                          have q2010 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1962 q1967) (RankCircuits.Cash.Proof.heqMul _ _ _ q2000 q2009)
                                            (@RankCircuits.Cash.Proof.left0 ℝ _ q1965 q1966 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q2005 _ q1965 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q1965 q2005) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                            (@RankCircuits.Cash.Proof.aj ℝ _ _ q1966))
                                          let q2011 := RankCircuits.Cash.Proof.node q1955 q2006
                                          have q2012 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1955 q2006) (@RankCircuits.Cash.Proof.aj ℝ q4 q2011 q2007)
                                          let q2013 := RankCircuits.Cash.Proof.node q2005 q1965
                                          let q2014 := RankCircuits.Cash.Proof.node q2011 q2007
                                          have q2015 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2012 (@RankCircuits.Cash.Proof.aj ℝ q4 q2013 q2014)
                                          let q2016 := RankCircuits.Cash.Proof.node q1953 q1966
                                          have q2017 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1953 q1966) (@RankCircuits.Cash.Proof.aj ℝ q4 q1952 q2016)
                                          have q2018 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2013 q2014) (RankCircuits.Cash.Proof.node q1952 q2016)
                                          have q2019 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2015 q2017 q2018
                                          have q2020 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1948 q1957) q2010 q2019
                                          let q2021 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999999⟩ q541
                                          let q2022 := RankCircuits.Cash.Proof.node q1908 q2011
                                          have q2023 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1908 q2011) (@RankCircuits.Cash.Proof.aj ℝ q4 q2021 q2022)
                                          let q2024 := RankCircuits.Cash.Proof.node q2021 q2022
                                          let q2025 := RankCircuits.Cash.Proof.node q2007 q1929
                                          have q2026 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2023 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1929 q2007) (@RankCircuits.Cash.Proof.aj ℝ q4 q2024 q2025)
                                          let q2027 := RankCircuits.Cash.Proof.node q2024 q2025
                                          have q2028 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2026 (@RankCircuits.Cash.Proof.aj ℝ q4 q2013 q2027)
                                          let q2029 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999⟩ q539
                                          let q2030 := RankCircuits.Cash.Proof.node q2029 (RankCircuits.Cash.Proof.node q1909 (RankCircuits.Cash.Proof.node q1920 q1930))
                                          let q2031 := RankCircuits.Cash.Proof.node q2030 q2016
                                          have q2032 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q2030 q2016) (@RankCircuits.Cash.Proof.aj ℝ q4 q1952 q2031)
                                          let q2033 := RankCircuits.Cash.Proof.node q1952 q2031
                                          have q2034 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2032 (@RankCircuits.Cash.Proof.aj ℝ q4 q1919 q2033)
                                          have q2035 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2013 q2027) (RankCircuits.Cash.Proof.node q1919 q2033)
                                          have q2036 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2028 q2034 q2035
                                          have q2037 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1934 q2020 q2036
                                          have q2038 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q541 (⟨1, 0, 7343749999⟩) (⟨0, 1, 999999999⟩) (⟨0, 203, 234999999999⟩) rfl
                                          have q2039 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q256 (⟨0, 2, 1953124⟩) (⟨0, 64, 1953124⟩) (⟨0, 66, 1953124⟩) rfl
                                          let q2040 := RankCircuits.Cash.Proof.leaf ⟨0, 66, 1953124⟩ q256
                                          have q2041 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2039 (@RankCircuits.Cash.Proof.aj ℝ q4 q1955 q2040)
                                          let q2042 := RankCircuits.Cash.Proof.node q1955 q2040
                                          have q2043 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2041 (@RankCircuits.Cash.Proof.aj ℝ q4 q1908 q2042)
                                          let q2044 := RankCircuits.Cash.Proof.leaf ⟨0, 203, 234999999999⟩ q541
                                          let q2045 := RankCircuits.Cash.Proof.node q1908 q2042
                                          have q2046 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2038 q2043 (@RankCircuits.Cash.Proof.aj ℝ q4 q2044 q2045)
                                          let q2047 := RankCircuits.Cash.Proof.node q2007 q1806
                                          have q2048 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1806 q2007) (@RankCircuits.Cash.Proof.aj ℝ q4 q1835 q2047)
                                          let q2049 := RankCircuits.Cash.Proof.node q1835 q2047
                                          have q2050 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2048 (@RankCircuits.Cash.Proof.aj ℝ q4 q2049 q1929)
                                          let q2051 := RankCircuits.Cash.Proof.node q2044 q2045
                                          let q2052 := RankCircuits.Cash.Proof.node q2049 q1929
                                          have q2053 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2046 q2050 (@RankCircuits.Cash.Proof.aj ℝ q4 q2051 q2052)
                                          let q2054 := RankCircuits.Cash.Proof.node q1786 q2005
                                          have q2055 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1786 q2005) (@RankCircuits.Cash.Proof.aj ℝ q4 q2054 q1965)
                                          have q2056 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2054 q1965) (RankCircuits.Cash.Proof.node q2051 q2052)
                                          have q2057 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2055 q2053 q2056
                                          have q2058 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1858 (⟨0, 1, 624⟩) (⟨1, 0, 624⟩) rfl
                                          have q2059 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 624⟩ q1858) q1877 q1952 RankCircuits.Cash.Proof.z q1877 q2058 (@RankCircuits.Cash.Proof.azl ℝ q4 q1877)
                                          let q2060 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 14687499999⟩ q1217
                                          let q2061 := RankCircuits.Cash.Proof.node q1787 (RankCircuits.Cash.Proof.node q1837 q2060)
                                          have q2062 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2059 (@RankCircuits.Cash.Proof.aj ℝ q4 q2061 q1877)
                                          let q2063 := RankCircuits.Cash.Proof.node q2061 q1877
                                          have q2064 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2062 (@RankCircuits.Cash.Proof.aj ℝ q4 q2063 q2031)
                                          let q2065 := RankCircuits.Cash.Proof.node q1919 q1876
                                          have q2066 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1876 q1919) (@RankCircuits.Cash.Proof.aj ℝ q4 q1866 q2065)
                                          have q2067 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1866 q2065) (RankCircuits.Cash.Proof.node q2063 q2031)
                                          have q2068 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2066 q2064 q2067
                                          have q2069 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2057 q2068 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q2070 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q1880 q2037 q2069
                                          have q2071 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q8 (⟨0, 32, 624⟩) (⟨0, 1, 624⟩) (⟨0, 33, 624⟩) rfl
                                          have q2072 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q256 (⟨0, 1, 7812499⟩) (⟨0, 66, 1953124⟩) (⟨0, 53, 1562499⟩) rfl
                                          have q2073 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2071 q2072 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          let q2074 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 33, 624⟩ q8) (RankCircuits.Cash.Proof.leaf ⟨0, 53, 1562499⟩ q256)
                                          have q2075 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2073 (@RankCircuits.Cash.Proof.aj ℝ q4 q1908 q2074)
                                          let q2076 := RankCircuits.Cash.Proof.node q1908 q2074
                                          have q2077 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2075 (@RankCircuits.Cash.Proof.aj ℝ q4 q2076 q1748)
                                          let q2078 := RankCircuits.Cash.Proof.node q1608 q2044
                                          let q2079 := RankCircuits.Cash.Proof.node q2076 q1748
                                          have q2080 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1608 q2044) q2077 (@RankCircuits.Cash.Proof.aj ℝ q4 q2078 q2079)
                                          let q2081 := RankCircuits.Cash.Proof.node q1929 q1752
                                          have q2082 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1752 q1929) (@RankCircuits.Cash.Proof.aj ℝ q4 q2049 q2081)
                                          let q2083 := RankCircuits.Cash.Proof.node q2078 q2079
                                          let q2084 := RankCircuits.Cash.Proof.node q2049 q2081
                                          have q2085 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2080 q2082 (@RankCircuits.Cash.Proof.aj ℝ q4 q2083 q2084)
                                          let q2086 := RankCircuits.Cash.Proof.node q1689 q1965
                                          have q2087 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1689 q1965) (@RankCircuits.Cash.Proof.aj ℝ q4 q2054 q2086)
                                          let q2088 := RankCircuits.Cash.Proof.node q2054 q2086
                                          have q2089 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2087 (@RankCircuits.Cash.Proof.aj ℝ q4 q1622 q2088)
                                          have q2090 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1622 q2088) (RankCircuits.Cash.Proof.node q2083 q2084)
                                          have q2091 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2089 q2085 q2090
                                          have q2092 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1614 (⟨0, 1, 4999⟩) (⟨1, 0, 4999⟩) rfl
                                          have q2093 := @RankCircuits.Cash.Proof.left0 ℝ _ q1623 q1665 q1919 RankCircuits.Cash.Proof.z q1665 q2092 (@RankCircuits.Cash.Proof.azl ℝ q4 q1665)
                                          let q2094 := RankCircuits.Cash.Proof.node q1665 q1659
                                          have q2095 := @RankCircuits.Cash.Proof.left0 ℝ _ q1666 q1659 q1919 q1665 q2094 q2093 (@RankCircuits.Cash.Proof.aj ℝ q4 q1665 q1659)
                                          have q2096 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1697 (⟨0, 2, 624⟩) (⟨2, 0, 624⟩) rfl
                                          have q2097 := @RankCircuits.Cash.Proof.left1 ℝ _ q1692 q1716 q1876 RankCircuits.Cash.Proof.z q1692 q2096 (@RankCircuits.Cash.Proof.azr ℝ q4 q1692)
                                          let q2098 := RankCircuits.Cash.Proof.node q1692 q1730
                                          have q2099 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.node q1692 q1716) q1730 q1876 q1692 q2098 q2097 (@RankCircuits.Cash.Proof.aj ℝ q4 q1692 q1730)
                                          have q2100 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2095 q2099 (@RankCircuits.Cash.Proof.aj ℝ q4 q2094 q2098)
                                          have q2101 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1540 (⟨0, 1, 1249⟩) (⟨1, 0, 1249⟩) rfl
                                          have q2102 := @RankCircuits.Cash.Proof.left1 ℝ _ q1536 q1559 q1866 RankCircuits.Cash.Proof.z q1536 q2101 (@RankCircuits.Cash.Proof.azr ℝ q4 q1536)
                                          have q2103 := @RankCircuits.Cash.Proof.left0 ℝ _ q1759 q1760 q1866 q1536 (RankCircuits.Cash.Proof.node q1536 q1760) q2102 (@RankCircuits.Cash.Proof.aj ℝ q4 q1536 q1760)
                                          have q2104 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1536 q1760) (RankCircuits.Cash.Proof.node q2094 q2098)
                                          have q2105 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2103 q2100 q2104
                                          have q2106 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1722 (⟨0, 2, 1953124⟩) (⟨2, 0, 1953124⟩) rfl
                                          have q2107 := @RankCircuits.Cash.Proof.right0 ℝ _ q1837 q2060 q1731 RankCircuits.Cash.Proof.z q2060 q2106 (@RankCircuits.Cash.Proof.azl ℝ q4 q2060)
                                          have q2108 := @RankCircuits.Cash.Proof.right1 ℝ _ q1787 (RankCircuits.Cash.Proof.node q1837 q2060) q1731 q2060 (RankCircuits.Cash.Proof.node q1787 q2060) q2107
                                            (@RankCircuits.Cash.Proof.aj ℝ q4 q1787 q2060)
                                          have q2109 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1787 q2060) q1877
                                          have q2110 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2108 q2109
                                          have q2111 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1543 (⟨1, 0, 2499⟩) (⟨0, 1, 2499⟩) rfl
                                          have q2112 := @RankCircuits.Cash.Proof.right0 ℝ _ q1920 q1930 q1560 RankCircuits.Cash.Proof.z q1930 q2111 (@RankCircuits.Cash.Proof.azl ℝ q4 q1930)
                                          let q2113 := RankCircuits.Cash.Proof.node q1909 q1930
                                          have q2114 := @RankCircuits.Cash.Proof.right1 ℝ _ q1909 (RankCircuits.Cash.Proof.node q1920 q1930) q1560 q1930 q2113 q2112 (@RankCircuits.Cash.Proof.aj ℝ q4 q1909 q1930)
                                          have q2115 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2114 (@RankCircuits.Cash.Proof.aj ℝ q4 q2029 q2113)
                                          have q2116 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1700 (⟨1, 0, 624⟩) (⟨0, 1, 624⟩) rfl
                                          let q2117 := RankCircuits.Cash.Proof.node q1966 q1660
                                          have q2118 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2116 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1660 q1966) (@RankCircuits.Cash.Proof.azl ℝ q4 q2117)
                                          have q2119 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q2029 q2113) q2117
                                          have q2120 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2115 q2118 q2119
                                          have q2121 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2110 q2120 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q2122 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2105 q2121 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q2123 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2091 q2122 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q2124 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q1769 q2070 q2123
                                          have q2125 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q253 (⟨0, 1, 9999⟩) (⟨1, 0, 9999⟩) rfl
                                          have q2126 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q419 (⟨1, 0, 1953124⟩) (⟨0, 1, 1953124⟩) rfl
                                          have q2127 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q932 (⟨0, 64, 1953124⟩) (⟨64, 0, 1953124⟩) rfl
                                          have q2128 := @RankCircuits.Cash.Proof.both ℝ _ q591 q951 q1786 q2005 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2126 q2127 q114
                                          have q2129 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q775 (⟨0, 32, 624⟩) (⟨32, 0, 624⟩) rfl
                                          have q2130 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q827 (⟨0, 1, 124999999⟩) (⟨1, 0, 124999999⟩) rfl
                                          have q2131 := @RankCircuits.Cash.Proof.both ℝ _ q784 q846 q1689 q1965 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2129 q2130 q114
                                          have q2132 := @RankCircuits.Cash.Proof.both ℝ _ q1480 q1473 q2054 q2086 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2128 q2131 q114
                                          have q2133 := @RankCircuits.Cash.Proof.both ℝ _ q881
                                            (RankCircuits.Cash.Proof.node q1480 q1473) q1622 q2088 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2125 q2132 q114
                                          have q2134 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q902 (⟨8, 0, 1953124⟩) (⟨0, 8, 1953124⟩) rfl
                                          have q2135 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q541 (⟨203, 0, 234999999999⟩) (⟨0, 203, 234999999999⟩) rfl
                                          have q2136 := @RankCircuits.Cash.Proof.both ℝ _ q909 q1495 q1608 q2044 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2134 q2135 q114
                                          have q2137 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q935 (⟨32, 0, 1953124⟩) (⟨0, 32, 1953124⟩) rfl
                                          have q2138 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q8 (⟨0, 592, 624⟩) (⟨0, 33, 624⟩) (⟨0, 1, 0⟩) rfl
                                          have q2139 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q256 (⟨53, 0, 1562499⟩) (⟨0, 53, 1562499⟩) rfl
                                          have q2140 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2138 q2139 (@RankCircuits.Cash.Proof.azr ℝ q4 q203)
                                          have q2141 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2137 q2140 (@RankCircuits.Cash.Proof.azl ℝ q4 q203)
                                          have q2142 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1019 (⟨0, 1, 117499999999⟩) (⟨1, 0, 117499999999⟩) rfl
                                          have q2143 := @RankCircuits.Cash.Proof.both ℝ _ q1492 q1035 q2076 q1748 q203 RankCircuits.Cash.Proof.z q203 q2141 q2142 (@RankCircuits.Cash.Proof.azr ℝ q4 q203)
                                          have q2144 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q909 q1495) (RankCircuits.Cash.Proof.node q1492 q1035) q2078 q2079 RankCircuits.Cash.Proof.z q203 q203 q2136 q2143
                                            (@RankCircuits.Cash.Proof.azl ℝ q4 q203)
                                          have q2145 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1131 (⟨2, 0, 1953124⟩) (⟨0, 2, 1953124⟩) rfl
                                          have q2146 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1144 (⟨64, 0, 1953124⟩) (⟨0, 64, 1953124⟩) rfl
                                          have q2147 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1164 (⟨0, 1, 7343749999⟩) (⟨1, 0, 7343749999⟩) rfl
                                          have q2148 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2146 q2147 q114
                                          have q2149 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2145 q2148 q114
                                          have q2150 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1270 (⟨0, 1, 469999999999⟩) (⟨1, 0, 469999999999⟩) rfl
                                          have q2151 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1340 (⟨0, 1, 234999999999⟩) (⟨1, 0, 234999999999⟩) rfl
                                          have q2152 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1370 (⟨0, 8, 624⟩) (⟨8, 0, 624⟩) rfl
                                          have q2153 := @RankCircuits.Cash.Proof.both ℝ _ q1363 q1389 q1535 q1589 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2151 q2152 q114
                                          have q2154 := @RankCircuits.Cash.Proof.both ℝ _ q1330 q1394 q1929 q1752 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2150 q2153 q114
                                          have q2155 := @RankCircuits.Cash.Proof.both ℝ _ q1450
                                            (RankCircuits.Cash.Proof.node q1330 q1394) q2049 q2081 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2149 q2154 q114
                                          have q2156 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2144 q2155 (@RankCircuits.Cash.Proof.azr ℝ q4 q203)
                                          have q2157 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2133 q2156 (@RankCircuits.Cash.Proof.azl ℝ q4 q203)
                                          have q2158 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q603 (⟨1, 0, 117499999999⟩) (⟨0, 1, 117499999999⟩) rfl
                                          have q2159 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q659 (⟨16, 0, 624⟩) (⟨0, 16, 624⟩) rfl
                                          have q2160 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1128 (⟨0, 4, 1953124⟩) (⟨4, 0, 1953124⟩) rfl
                                          have q2161 := @RankCircuits.Cash.Proof.both ℝ _ q683 q1139 q1590 q1609 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2159 q2160 q114
                                          have q2162 := @RankCircuits.Cash.Proof.both ℝ _ q1509 q1510 q1536 q1760 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2158 q2161 q114
                                          have q2163 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1273 (⟨1, 0, 469999999999⟩) (⟨0, 1, 469999999999⟩) rfl
                                          have q2164 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q700 (⟨1, 0, 7812499⟩) (⟨0, 1, 7812499⟩) rfl
                                          have q2165 := @RankCircuits.Cash.Proof.both ℝ _ q1335 q707 q1665 q1659 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2163 q2164 q114
                                          have q2166 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q397 (⟨32, 0, 624⟩) (⟨0, 32, 624⟩) rfl
                                          have q2167 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q422 (⟨0, 1, 1953124⟩) (⟨1, 0, 1953124⟩) rfl
                                          have q2168 := @RankCircuits.Cash.Proof.both ℝ _ q413 q594 q1692 q1730 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2166 q2167 q114
                                          have q2169 := @RankCircuits.Cash.Proof.both ℝ _ q1512 q887 q2094 q2098 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2165 q2168 q114
                                          have q2170 := @RankCircuits.Cash.Proof.both ℝ _ q1514 q1515 (RankCircuits.Cash.Proof.node q1536 q1760)
                                            (RankCircuits.Cash.Proof.node q2094 q2098) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2162 q2169 q114
                                          have q2171 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q539 (⟨0, 1, 999999999⟩) (⟨1, 0, 999999999⟩) rfl
                                          have q2172 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q899 (⟨0, 16, 1953124⟩) (⟨16, 0, 1953124⟩) rfl
                                          have q2173 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1342 (⟨1, 0, 234999999999⟩) (⟨0, 1, 234999999999⟩) rfl
                                          have q2174 := @RankCircuits.Cash.Proof.both ℝ _ q910 q1365 q1909 q1930 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2172 q2173 q114
                                          have q2175 := @RankCircuits.Cash.Proof.both ℝ _ q1013 q1456 q2029 q2113 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2171 q2174 q114
                                          have q2176 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q231 (⟨1, 0, 62499999⟩) (⟨0, 1, 62499999⟩) rfl
                                          have q2177 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q976 (⟨0, 1, 7812499⟩) (⟨1, 0, 7812499⟩) rfl
                                          have q2178 := @RankCircuits.Cash.Proof.both ℝ _ q248 q985 q1966 q1660 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2176 q2177 q114
                                          have q2179 := @RankCircuits.Cash.Proof.both ℝ _ q1458 q1519
                                            (RankCircuits.Cash.Proof.node q2029 q2113) q2117 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2175 q2178 q114
                                          have q2180 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q697 (⟨0, 1, 3906249⟩) (⟨1, 0, 3906249⟩) rfl
                                          have q2181 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1217 (⟨1, 0, 14687499999⟩) (⟨0, 1, 14687499999⟩) rfl
                                          have q2182 := @RankCircuits.Cash.Proof.both ℝ _ q708 q1257 q1787 q2060 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2180 q2181 q114
                                          have q2183 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1373 (⟨4, 0, 624⟩) (⟨0, 4, 624⟩) rfl
                                          have q2184 := @RankCircuits.Cash.Proof.both ℝ _ q1517 q1390
                                            (RankCircuits.Cash.Proof.node q1787 q2060) q1877 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2182 q2183 q114
                                          have q2185 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2184 q2179 q114
                                          have q2186 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2170 q2185 q114
                                          have q2187 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2157 q2186 (@RankCircuits.Cash.Proof.azr ℝ q4 q203)
                                          have q2190 := fun (q1 : (¬q2 ^ 480 ≤ q2 ^ 10 :)) => have q1312 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q1311 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                            have q1322 := (fun (q1267 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q1271 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1273)) 5) =>
                                            RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q1274 q1275 q1314 q1317 _ _ 1 6 (@RankCircuits.Cash.L.topD ℝ q4 q1272) (RankCircuits.Cash.L.refute _ _ q1289)
                                            (RankCircuits.Cash.L.packD _ _ q1312) (RankCircuits.Cash.L.negD _ _ _ q1320 q1267) (@Eq.refl Bool true) :); have q1323 := (RankCircuits.Cash.L.negD _ _ _ q1320
                                            (RankCircuits.Cash.L.refute _ _ q1322) :); have q1324 := (@RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                            ⟨0, 1, 0⟩ q1270) q1316) RankCircuits.Cash.Proof.Kind.gt q1323 :); have q1329 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1324 q1325 q1328 :);
                                            have q1338 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q1266 q1329 q1337 :);
                                            have q1406 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1338 q1392 q1405 :);
                                            have q1417 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q1203 q1406 q1416 :);
                                            have q1467 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q1123 q1417 q1466 :);
                                            have q1527 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q894 q1467 q1526 :);
                                            have q2188 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q1527 q2124 q2187 :);
                                            have q2189 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q220 q2188 q671 :); (RankCircuits.Cash.Proof.hfalse q2189 :)
                                          exact Classical.byContradiction q2190))).mul_left (by positivity)

/-- Can cable directly hub at Z to next hub at X when shares match sufficiently. -/
theorem forward (h : j.Open) (X Z : Mask p)
    (bal : Close (p.e.s^10) (shareCount X) (shareCount Z)) :
    (j.attic Z).Sends ((j.next h).attic X) Hue.red.tag := by
  have eq : 1 + (j.attic Z).jump ((j.next h).attic X) = 4 := by
    rw [Bobbin.ratio]
    change (j.next h).Q / j.Q = _
    rw [j.next_Q,mul_div_cancel_right₀ _ (by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                              let q3 := RankCircuits.Cash.Proof.pre (Q j) 1 RankCircuits.Cash.Proof.eps
                                              have q4 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                              let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (lift j) 1 RankCircuits.Cash.Proof.eps)
                                              have q8 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q7
                                              have q9 := @RankCircuits.Cash.L.linkOne ℝ q2 RankCircuits.Cash.L.Rules.realLaw
                                              have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q11 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.azl ℝ q2 q7)
                                              have q12 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                              have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (lift j) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q15 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                              have q16 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q13 q14 q15
                                              have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (lift j) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q18 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q10 q17 q15
                                              have q19 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q7 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                                (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) q13) (@RankCircuits.Cash.Proof.ajs ℝ _ q7 _)) (And.left (@lift_rule p j))
                                              have q20 := RankCircuits.Cash.L.negD _ _ 5 q18 (RankCircuits.Cash.L.packD _ _ q19)
                                              have q22 := fun (q6 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q8 q9 q11 (@RankCircuits.Cash.Proof.azr ℝ _ _) _ 1 5 _ q6
                                                (RankCircuits.Cash.L.packD _ _ q12) (RankCircuits.Cash.L.negD _ _ 6 q16 q20) (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                                              have q24 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                              let q25 := (Stage.e p).s
                                              have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 1 1 q24) rfl
                                              have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q26
                                              have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 2 1 q24) rfl
                                              have q29 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q27 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q25) q28
                                              have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 3 3 q24) rfl
                                              have q31 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q29 q30
                                              have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 6 6 q24) rfl
                                              have q33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q31 q32
                                              have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 12 12 q24) rfl
                                              have q35 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q33 q34
                                              have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 24 24 q24) rfl
                                              have q37 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q35 q36
                                              have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 48 48 q24) rfl
                                              have q39 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q37 q38
                                              have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 96 1 q24) rfl
                                              have q41 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q39 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q25) q40
                                              have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 97 97 q24) rfl
                                              have q43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q41 q42
                                              have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 194 1 q24) rfl
                                              have q45 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q43 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q25) q44
                                              have q46 := RankCircuits.Cash.Proof.preB q25 _ _ _ 195 195 q24
                                              have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
                                              have q48 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q45 q47
                                              have q49 := RankCircuits.Cash.Proof.preB q25 _ _ _ 390 390 q24
                                              have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                                              have q51 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q48 q50
                                              have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 780 1 q24) rfl
                                              have q53 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q51 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q25) q52
                                              have q54 := RankCircuits.Cash.Proof.preB q25 _ _ _ 781 781 q24
                                              have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                                              have q56 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q53 q55
                                              have q57 := RankCircuits.Cash.Proof.preB q25 _ _ _ 1562 1562 q24
                                              have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
                                              have q59 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q56 q58
                                              have q60 := RankCircuits.Cash.Proof.preB q25 _ _ _ 3124 1 q24
                                              have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                                              have q62 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q59 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q25) q61
                                              have q63 := RankCircuits.Cash.Proof.preB q25 _ _ _ 3125 3125 q24
                                              have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
                                              have q65 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q62 q64
                                              have q66 := RankCircuits.Cash.Proof.preB q25 _ _ _ 6250 6250 q24
                                              have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
                                              have q68 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q65 q67
                                              have q69 := RankCircuits.Cash.Proof.preB q25 _ _ _ 12500 12500 q24
                                              have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
                                              have q71 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q68 q70
                                              have q72 := RankCircuits.Cash.Proof.preB q25 _ _ _ 25000 25000 q24
                                              have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
                                              have q74 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q71 q73
                                              have q75 := RankCircuits.Cash.Proof.preB q25 _ _ _ 50000 50000 q24
                                              have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
                                              have q77 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q74 q76
                                              let q78 := q25 ^ 100000
                                              let q79 := q78⁻¹
                                              have q80 := RankCircuits.Cash.Proof.invOther _ _ _ _ q77 q77 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q79)
                                              have q81 := RankCircuits.Cash.L.linkGiven _ _ _ q80 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                              have q83 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q78)
                                              have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre q25 100000 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q90 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q25 100000 RankCircuits.Cash.Proof.eps))
                                              have q91 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q77 q89) q90
                                              have q114 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q25 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q25)
                                                (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q15) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (Stage.s_rule p))
                                              have q116 := fun (q113 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.Product.conflict _ _ _ q26 1 1 _ (RankCircuits.Cash.L.packD _ _ q114) (RankCircuits.Cash.L.packD _ _ q114) q113 rfl
                                              have q118 := fun (q112 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ 1 _ (RankCircuits.Cash.L.refute _ _ q116) (RankCircuits.Cash.L.packD _ _ q114) q112 rfl
                                              have q120 := fun (q111 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ _ _ (RankCircuits.Cash.L.refute _ _ q118) (RankCircuits.Cash.L.refute _ _ q118) q111 rfl
                                              have q122 := fun (q110 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 12 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _ (RankCircuits.Cash.L.refute _ _ q120) (RankCircuits.Cash.L.refute _ _ q120) q110 rfl
                                              have q124 := fun (q109 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 24 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ _ _ (RankCircuits.Cash.L.refute _ _ q122) (RankCircuits.Cash.L.refute _ _ q122) q109 rfl
                                              have q126 := fun (q108 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 48 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.Product.conflict _ _ _ q36 _ _ _ (RankCircuits.Cash.L.refute _ _ q124) (RankCircuits.Cash.L.refute _ _ q124) q108 rfl
                                              have q128 := fun (q107 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 96 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.Product.conflict _ _ _ q38 _ _ _ (RankCircuits.Cash.L.refute _ _ q126) (RankCircuits.Cash.L.refute _ _ q126) q107 rfl
                                              have q130 := fun (q106 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 97 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.Product.conflict _ _ _ q40 _ 1 _ (RankCircuits.Cash.L.refute _ _ q128) (RankCircuits.Cash.L.packD _ _ q114) q106 rfl
                                              have q132 := fun (q105 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 194 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.Product.conflict _ _ _ q42 _ _ _ (RankCircuits.Cash.L.refute _ _ q130) (RankCircuits.Cash.L.refute _ _ q130) q105 rfl
                                              have q134 := fun (q104 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 195 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.Product.conflict _ _ _ q44 _ 1 _ (RankCircuits.Cash.L.refute _ _ q132) (RankCircuits.Cash.L.packD _ _ q114) q104 rfl
                                              have q136 := fun (q103 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 390 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.Product.conflict _ _ _ q47 _ _ _ (RankCircuits.Cash.L.refute _ _ q134) (RankCircuits.Cash.L.refute _ _ q134) q103 rfl
                                              have q138 := fun (q102 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 780 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.Product.conflict _ _ _ q50 _ _ _ (RankCircuits.Cash.L.refute _ _ q136) (RankCircuits.Cash.L.refute _ _ q136) q102 rfl
                                              have q140 := fun (q101 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 781 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.Product.conflict _ _ _ q52 _ 1 _ (RankCircuits.Cash.L.refute _ _ q138) (RankCircuits.Cash.L.packD _ _ q114) q101 rfl
                                              have q142 := fun (q100 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 1562 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.Product.conflict _ _ _ q55 _ _ _ (RankCircuits.Cash.L.refute _ _ q140) (RankCircuits.Cash.L.refute _ _ q140) q100 rfl
                                              have q144 := fun (q99 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 3124 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.Product.conflict _ _ _ q58 _ _ _ (RankCircuits.Cash.L.refute _ _ q142) (RankCircuits.Cash.L.refute _ _ q142) q99 rfl
                                              have q146 := fun (q98 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 3125 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.Product.conflict _ _ _ q61 _ 1 _ (RankCircuits.Cash.L.refute _ _ q144) (RankCircuits.Cash.L.packD _ _ q114) q98 rfl
                                              have q148 := fun (q97 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 6250 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.Product.conflict _ _ _ q64 _ _ _ (RankCircuits.Cash.L.refute _ _ q146) (RankCircuits.Cash.L.refute _ _ q146) q97 rfl
                                              have q150 := fun (q96 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 12500 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.Product.conflict _ _ _ q67 _ _ _ (RankCircuits.Cash.L.refute _ _ q148) (RankCircuits.Cash.L.refute _ _ q148) q96 rfl
                                              have q152 := fun (q95 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 25000 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.Product.conflict _ _ _ q70 _ _ _ (RankCircuits.Cash.L.refute _ _ q150) (RankCircuits.Cash.L.refute _ _ q150) q95 rfl
                                              have q154 := fun (q94 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 50000 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.Product.conflict _ _ _ q73 _ _ _ (RankCircuits.Cash.L.refute _ _ q152) (RankCircuits.Cash.L.refute _ _ q152) q94 rfl
                                              have q156 := fun (q93 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 100000 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.Product.conflict _ _ _ q76 _ _ _ (RankCircuits.Cash.L.refute _ _ q154) (RankCircuits.Cash.L.refute _ _ q154) q93 rfl
                                              have q157 := RankCircuits.Cash.L.negD _ _ _ q89 (RankCircuits.Cash.L.refute _ _ q156)
                                              have q159 := fun (q88 : q78 ≤ 0) => have q92 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q91 q88 :); have q158 := (RankCircuits.Cash.L.intersect _ 5 2
                                                (RankCircuits.Cash.L.packD _ _ q92) q157 :); (RankCircuits.Cash.L.botD _ q158 :)
                                              have q160 := fun (q82 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q79 1 RankCircuits.Cash.Proof.eps)) 6) => have q87 := (fun (q84 : 0 < q79) =>
                                                have q85 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q79 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q79)
                                                (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q15) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q84 :); have q86 := (RankCircuits.Cash.L.intersect _ 1 _
                                                (RankCircuits.Cash.L.packD _ _ q85) q82 :); (RankCircuits.Cash.L.botD _ q86 :) :); (Or.elim (And.left (And.right q83)) q87 q159 :)
                                              have q161 := @RankCircuits.Cash.Proof.normAtom ℝ q2 ((Stage.e p).zmin)
                                              have q162 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre q79 1 RankCircuits.Cash.Proof.eps)
                                              have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q162 (@Eq.refl Bool true)
                                              have q164 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.normAtom ℝ q2 q79) q163
                                              have q165 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 1 q78) q164
                                              have q166 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre q79 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q167 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q161 (RankCircuits.Cash.Proof.normNeg _ _ _ q165 q166) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                              have q168 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q167 (Stage.zmin_rule p)
                                              have q169 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps))
                                              have q170 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre q79 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q171 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps))
                                              have q172 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q170 q171
                                              have q173 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log q78⁻¹) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q174 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps))
                                              have q175 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q173 q174
                                              have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log q78⁻¹) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q178 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q176 q177 q15
                                              have q179 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log q78⁻¹) 1 RankCircuits.Cash.Proof.eps))
                                                (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps)))
                                              have q181 := fun (q23 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps)) 6) =>
                                                RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q169 q81 q172 q175 _ _ 5 7 q23 (RankCircuits.Cash.L.refute _ _ q160) (RankCircuits.Cash.L.packD _ _ q168)
                                                (RankCircuits.Cash.L.negD _ _ _ q178 q179) (@Eq.refl Bool true)
                                              have q183 := fun (q5 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (lift j) 1 (RankCircuits.Cash.Proof.pre
                                                (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps))) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preL ℝ _ _ _ _ _ 1
                                                (@RankCircuits.Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (RankCircuits.Cash.L.refute _ _ q22) (RankCircuits.Cash.L.refute _ _ q181) q5 rfl
                                              have q184 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q185 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q186 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (Q j)) q185
                                              have q187 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                              have q188 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q186 q187
                                              have q191 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps)
                                              have q192 := RankCircuits.Cash.Proof.preL (lift j) _ _ _ 1 q191
                                              have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q192 rfl
                                              have q194 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (lift j)) q161 q193
                                              have q195 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q194 q186 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                              have q196 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q195 (@Q_eq p j)
                                              have q197 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (lift j) 1 (RankCircuits.Cash.Proof.pre
                                                (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps)))
                                              have q198 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (lift j) 1 (RankCircuits.Cash.Proof.pre
                                                (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps)))
                                              have q199 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q184 q198
                                              have q200 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                                                (⟨1, 0, 0⟩) rfl
                                              have q201 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                (RankCircuits.Cash.Proof.pre (lift j) 1 (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps)))) 1 RankCircuits.Cash.Proof.eps))
                                              have q202 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q200 q201
                                              have q203 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                                                (⟨0, 1, 0⟩) rfl
                                              have q204 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (lift j) 1
                                                (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps)))) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q205 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q203 q204 q15
                                              have q206 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (lift j) 1 (RankCircuits.Cash.Proof.pre (Stage.e p).zmin 1 RankCircuits.Cash.Proof.eps)))) 1 RankCircuits.Cash.Proof.eps)))
                                              have q208 := fun (q1 : ¬Q j ≠ 0) => have q189 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q188 (Classical.byContradiction q1) :);
                                                have q190 := (RankCircuits.Cash.L.negD _ _ 4 q184 (RankCircuits.Cash.L.packD _ _ q189) :);
                                                (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q197 q4 q199 q202 _ 4 4 7 (RankCircuits.Cash.L.refute _ _ q183) q190 (RankCircuits.Cash.L.packD _ _ q196)
                                                   (RankCircuits.Cash.L.negD _ _ _ q205 q206) (@Eq.refl Bool true) :)
                                              exact Classical.byContradiction q208))]
  refine ⟨by linarith only [eq], by linarith only [eq],j.paint_next h,?_⟩
  rw [eq]
  change Close _ ((Nat.card (j.roof Z) : ℝ) * _) (Nat.card ((j.next h).roof X))
  rw [roof_card,roof_card,next_echo,mul_comm _ ((4:ℝ)^8),←mul_assoc]
  exact bal.symm.mul_left (by positivity)

end Layer

end OAI.NumberTheory.EllipticRank.Geo
