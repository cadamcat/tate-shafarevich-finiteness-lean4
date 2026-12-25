-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Geo.Tiles

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

namespace Rise
open scoped Stage Shape Classical
variable {p : Stage} (r : Rise p)

open Apex Finset

def ysep (t : Fin r.T) := r.ymid t + r.span/2

set_option maxHeartbeats 4000000 in
/-- For fixed automaton state, threshold on assigned y index
pulls back to a threshold on z, with a separating location in z-coordinate. -/
theorem zsep_exists (σ : Design p) (i : Fin p.e.d) (s : ℕ) (t : Fin r.T) :
    ∃ b : ℝ, |b| ≤ 1 ∧ ∀ k : Fin p.K,
      (t < r.send i s k → b ≤ r.zmid σ i k - r.row/2) ∧
      (¬ t < r.send i s k → r.zmid σ i k + r.row/2 ≤ b) := by
  let M : Finset (Fin p.K) := {k | ¬ t < r.send i s k}
  have mem (k) : k ∈ M ↔ ¬ t < r.send i s k := by simp only [M,mem_filter,mem_univ,true_and]
  have bounds (k) := r.zmid_bound σ i k
  by_cases h : M.Nonempty
  · let m := M.max' h
    have hm : ¬ t < r.send i s m := (mem m).mp (M.max'_mem h)
    refine ⟨r.zmid σ i m + r.row/2,
      by (set_option backward.isDefEq.respectTransparency false in
          let q2 := zmid r σ i m
          have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          let q4 := q2 + row r / 2
          let q5 := |q4|
          let q7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
          let q8 := |q4|
          let q9 := zmid r σ i (max' M h)
          have q10 := @RankCircuits.Cash.Proof.epsL ℝ q7 RankCircuits.Cash.Proof.eps
          have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q10 rfl
          have q12 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q7 2) q11
          let q13 := RankCircuits.Cash.Proof.pre (row r) 1 RankCircuits.Cash.Proof.eps
          have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q13) rfl
          have q15 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (row r)) q12 q14
          have q16 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q7 (row r) 2) q15
          have q17 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q9) q16 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
          let q18 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
          have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q20 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q5) q19
          let q21 := RankCircuits.Cash.Proof.pre q9 1 RankCircuits.Cash.Proof.eps
          let q22 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21
          let q23 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18
          let q24 := RankCircuits.Cash.Proof.node q23 q22
          have q25 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q13) q24
          have q26 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q22 q23) q25
          have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q17 q20 q26
          have q29 := fun (q6 : q8 = q4) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q27 q6
          have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q13 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
          have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q33 := @RankCircuits.Cash.Proof.azl ℝ q7 RankCircuits.Cash.Proof.z
          let q34 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q13
          let q35 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q21
          have q36 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q13) q22 q34 q35 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q31 q32 q33
          let q37 := RankCircuits.Cash.Proof.node q23 q35
          have q38 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q35 q23) (@RankCircuits.Cash.Proof.aj ℝ q7 q34 q37)
          have q39 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q17 q36) q20 q38
          have q41 := fun (q30 : q8 = -q4) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q39 q30
          have q42 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q7 q4)
          have q44 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Rise.h r)
          let q45 := RankCircuits.Cash.Proof.pre (Rise.h r) 1 RankCircuits.Cash.Proof.eps
          have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q47 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q45)
          have q48 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q7) (RankCircuits.Cash.Proof.normNeg _ _ _ q44 q46) q47
          have q49 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q48 (And.right (@h_rule p r))
          have q50 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl
          have q51 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q7 q2)
          have q52 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q9 _ q35 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ q9 q22 q35
            (@RankCircuits.Cash.Proof.normAtom ℝ q7 q9) q32) (@RankCircuits.Cash.Proof.aj ℝ _ _ q35)) (And.left q51)
          have q53 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl
          let q54 := RankCircuits.Cash.Proof.pre |q2| 1 RankCircuits.Cash.Proof.eps
          have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q54) rfl
          have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q21) (@Eq.refl Bool true)
          have q57 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q54) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q21)
          have q58 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q55 q56 q57
          have q59 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q52 q53 q58
          have q60 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q50 q59 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
          have q61 := @RankCircuits.Cash.Rules.div_rule ℝ q7 (Rise.h r) 2
          have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q45) rfl
          have q63 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q44 q12 q62
          have q64 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (|q2|)) q16 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
          have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q66 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q31 q65 q33
          have q67 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q45) (RankCircuits.Cash.Proof.node q34 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54))
          have q68 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q61 q63) (RankCircuits.Cash.Proof.normNeg _ _ _ q64 q66) q67
          have q69 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q68 (bounds m)
          have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q45) rfl
          have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q13) rfl
          have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q54) rfl
          have q73 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q71 q72 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          let q74 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q54
          let q75 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q45
          have q76 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13) q74) q75
          have q77 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q73 q70 q76
          have q78 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q69 q53 q77
          have q79 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q60 q78 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q75 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q74 _ _ _
            (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q54 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q75) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
          have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q81 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q7) q80
          have q82 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q5) q81 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
          have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q10 rfl
          have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q18) (@Eq.refl Bool true)
          have q86 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q18)
          have q87 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q84 q85 q86
          have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q13) rfl
          have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q18) rfl
          have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q21) rfl
          let q92 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q18
          let q93 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q21
          have q94 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q90 q91 (@RankCircuits.Cash.Proof.aj ℝ q7 q92 q93)
          let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
          have q96 := @RankCircuits.Cash.Proof.aj ℝ q7 q95 (RankCircuits.Cash.Proof.node q92 q93)
          have q97 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q89 q94 q96
          have q99 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
          have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q101 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
          have q102 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q99 q100 q101
          have q103 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q75
          have q104 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q21 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
          have q105 := @RankCircuits.Cash.Proof.left1 ℝ _ q75 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q21) q93 RankCircuits.Cash.Proof.z q75 q104 (@RankCircuits.Cash.Proof.azr ℝ q7 q75)
          have q106 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q102 q105 q103
          have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q109 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q80 q108 q33
          have q113 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q33
          have q114 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (row r)) q113 (@RankCircuits.Cash.Proof.azr ℝ q7 q95)
          let q116 : ℝ := Nat.cast (Stage.A p)
          have q117 := RankCircuits.Cash.Proof.preB q116 _ _ _ 250 250 q10
          have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
          have q120 := RankCircuits.Cash.Proof.preB q116 _ _ _ 125 125 q10
          have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q120 rfl
          have q123 := RankCircuits.Cash.Proof.preB q116 _ _ _ 124 1 q10
          have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 rfl
          have q126 := RankCircuits.Cash.Proof.preB q116 _ _ _ 62 62 q10
          have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q126 rfl
          have q129 := RankCircuits.Cash.Proof.preB q116 _ _ _ 31 31 q10
          have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q129 rfl
          have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q116 _ _ _ 30 1 q10) rfl
          have q134 := RankCircuits.Cash.Proof.preB q116 _ _ _ 15 15 q10
          have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q134 rfl
          have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q116 _ _ _ 14 1 q10) rfl
          have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q116 _ _ _ 7 7 q10) rfl
          have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q116 _ _ _ 6 1 q10) rfl
          have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q116 _ _ _ 3 3 q10) rfl
          have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q116 _ _ _ 2 1 q10) rfl
          have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q116 _ _ _ 1 1 q10) rfl
          let q149 := RankCircuits.Cash.Proof.pre q116 1 RankCircuits.Cash.Proof.eps
          let q150 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q149
          let q151 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 500 RankCircuits.Cash.Proof.eps)
          have q152 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q151
          have q153 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q150
          have q155 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 250 250 q10
          have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q155 rfl
          have q158 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 125 125 q10
          have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q158 rfl
          have q161 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 124 1 q10
          have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q161 rfl
          have q164 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 62 62 q10
          have q165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q164 rfl
          have q167 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 31 31 q10
          have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q167 rfl
          have q170 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 30 1 q10
          have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q170 rfl
          have q173 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 15 15 q10
          have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q173 rfl
          have q176 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 14 1 q10
          have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q176 rfl
          have q179 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 7 7 q10
          have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q179 rfl
          have q182 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 1 q10
          have q183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q182 rfl
          have q185 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q10
          have q186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q185 rfl
          have q188 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q10
          have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q188 rfl
          have q191 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q10
          have q192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q191 rfl
          let q194 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps)
          have q195 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q194
          let q197 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
          let q198 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q197
          have q199 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q198
          have q200 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
          have q201 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨16, 0, 0⟩) rfl
          have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q10 rfl
          have q203 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩)
            (⟨5, 0, 0⟩) rfl
          have q204 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl
          have q205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q10 rfl
          have q206 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩)
            (⟨4, 0, 0⟩) rfl
          have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q10 rfl
          have q208 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
            (⟨2, 0, 0⟩) rfl
          have q209 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q200 q200 q53 q53 q207 q208
          have q210 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q209 q209 q204 q204 q205 q206
          have q211 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q210 q200 q201 q53 q202 q203
          have q212 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨32, 0, 0⟩) rfl
          have q213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q10 rfl
          have q214 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩)
            (⟨10, 0, 0⟩) rfl
          have q215 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q211 q211 q212 q212 q213 q214
          have q216 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1024, 0, 0⟩) rfl
          have q217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q10 rfl
          have q218 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩)
            (⟨20, 0, 0⟩) rfl
          have q219 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q215 q215 q216 q216 q217 q218
          have q220 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1048576, 0, 0⟩) rfl
          have q221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q10 rfl
          have q222 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩)
            (⟨40, 0, 0⟩) rfl
          have q223 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q219 q219 q220 q220 q221 q222
          have q224 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
          have q225 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q198 (RankCircuits.Cash.Proof.leaf
            ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q198 q224 (@RankCircuits.Cash.Proof.azl ℝ q7 q198)
          have q226 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1099511627776, 0, 0⟩) rfl
          have q227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q10 rfl
          have q228 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q226 q227 (RankCircuits.Cash.L.packD _ _ q50)
          have q229 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1, 0, 1099511627775⟩) rfl
          have q230 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Nat.cast p.n)
          have q231 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q7 2)
          have q232 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q231 q207
          have q233 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q232 q205
          have q234 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q233 (@RankCircuits.Cash.Proof.normNat ℝ q7 2) q202
          have q235 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q234 q213
          have q236 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q235 q217
          have q237 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q236 q221
          have q238 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
          have q239 := @RankCircuits.Cash.Proof.ajs ℝ q7 q198 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
          have q240 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q230 (RankCircuits.Cash.Proof.normNeg _ _ _ q237 q238) q239
          have q241 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q240 (Stage.lower p)
          have q242 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q197 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q243 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q224 q242 q33
          have q244 := RankCircuits.Cash.L.negD _ _ 5 q243 (RankCircuits.Cash.L.packD _ _ q241)
          have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q10 rfl
          have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q197) rfl
          have q247 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q245 q246 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          have q248 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q229 q247 q244
          have q249 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q197 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
          have q250 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q80 q249 q33
          have q251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q10 rfl
          have q252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q197) rfl
          have q253 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q198
          have q254 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q251 q252 q253
          have q255 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q226 q254 (RankCircuits.Cash.L.negD _ _ _ q250 q248)
          have q256 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 40, 0⟩)
            (⟨40, 0, 0⟩) rfl
          let q257 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q198) 1 RankCircuits.Cash.Proof.eps)
          have q258 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q256 (@RankCircuits.Cash.Proof.azr ℝ q7 q257)
          have q259 := @RankCircuits.Cash.L.topD ℝ q7 (RankCircuits.Cash.Proof.node q257 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
          have q261 := fun (q196 : RankCircuits.Cash.L.D q198 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q199 q223 q225 q258 _ _ _ _ q196 q228 q255 q259 (@Eq.refl Bool true)
          have q262 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Stage.N p)
          have q263 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q264 := @RankCircuits.Cash.Proof.ajs ℝ q7 q198 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps))
          have q265 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q230 (RankCircuits.Cash.Proof.normNeg _ _ _ q262 q263) q264
          have q266 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q265 (Stage.cast_N p)
          have q267 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q268 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q267 q242 q33
          have q269 := RankCircuits.Cash.L.negD _ _ 4 q268 (RankCircuits.Cash.L.packD _ _ q266)
          have q270 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q197 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q271 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q263 q270 q33
          have q272 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q267 (@RankCircuits.Cash.Proof.azl ℝ q7 q198)
          let q273 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q194) 1 RankCircuits.Cash.Proof.eps
          have q274 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q273 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q275 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q274 (@RankCircuits.Cash.Proof.azr ℝ q7 q257)
          have q276 := @RankCircuits.Cash.L.topD ℝ q7 (RankCircuits.Cash.Proof.node q257 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q273))
          have q278 := fun (q193 : RankCircuits.Cash.L.D q194 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q199 q195 q272 q275 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q261) q193 (RankCircuits.Cash.L.negD _ _ 4 q271 q269) q276
            (@Eq.refl Bool true)
          have q280 := fun (q190 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q192 _ _ _
            (RankCircuits.Cash.L.refute _ _ q278) (RankCircuits.Cash.L.refute _ _ q278) q190 rfl
          have q282 := fun (q187 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 3 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q189 _ _ _
            (RankCircuits.Cash.L.refute _ _ q280) (RankCircuits.Cash.L.refute _ _ q278) q187 rfl
          have q284 := fun (q184 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 6 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q186 _ _ _
            (RankCircuits.Cash.L.refute _ _ q282) (RankCircuits.Cash.L.refute _ _ q282) q184 rfl
          have q286 := fun (q181 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 7 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q183 _ _ _
            (RankCircuits.Cash.L.refute _ _ q284) (RankCircuits.Cash.L.refute _ _ q278) q181 rfl
          have q288 := fun (q178 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 14 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q180 _ _ _
            (RankCircuits.Cash.L.refute _ _ q286) (RankCircuits.Cash.L.refute _ _ q286) q178 rfl
          have q290 := fun (q175 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 15 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q177 _ _ _
            (RankCircuits.Cash.L.refute _ _ q288) (RankCircuits.Cash.L.refute _ _ q278) q175 rfl
          have q292 := fun (q172 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 30 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q174 _ _ _
            (RankCircuits.Cash.L.refute _ _ q290) (RankCircuits.Cash.L.refute _ _ q290) q172 rfl
          have q294 := fun (q169 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 31 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q171 _ _ _
            (RankCircuits.Cash.L.refute _ _ q292) (RankCircuits.Cash.L.refute _ _ q278) q169 rfl
          have q296 := fun (q166 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 62 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q168 _ _ _
            (RankCircuits.Cash.L.refute _ _ q294) (RankCircuits.Cash.L.refute _ _ q294) q166 rfl
          have q298 := fun (q163 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 124 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q165 _ _ _
            (RankCircuits.Cash.L.refute _ _ q296) (RankCircuits.Cash.L.refute _ _ q296) q163 rfl
          have q300 := fun (q160 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 125 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q162 _ _ _
            (RankCircuits.Cash.L.refute _ _ q298) (RankCircuits.Cash.L.refute _ _ q278) q160 rfl
          have q302 := fun (q157 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 250 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q159 _ _ _
            (RankCircuits.Cash.L.refute _ _ q300) (RankCircuits.Cash.L.refute _ _ q300) q157 rfl
          have q304 := fun (q154 : RankCircuits.Cash.L.D q151 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q156 _ _ _ (RankCircuits.Cash.L.refute _ _ q302) (RankCircuits.Cash.L.refute _ _ q302) q154 rfl
          have q305 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q262) q192
          have q306 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q305 q262 q189
          have q307 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q306 q186
          have q308 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q307 q262 q183
          have q309 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q308 q180
          have q310 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q309 q262 q177
          have q311 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q310 q174
          have q312 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q311 q262 q171
          have q313 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q312 q168
          have q314 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q313 q165
          have q315 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q314 q262 q162
          have q316 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q315 q159
          have q317 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q316 q156
          have q318 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q149 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q319 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q116) q318
          have q320 := @RankCircuits.Cash.Proof.aj ℝ q7 q151 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q149)
          have q321 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q317 q319 q320
          have q322 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q321 (Stage.cast_A p)
          have q323 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q149 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q324 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q323 (@RankCircuits.Cash.Proof.azr ℝ q7 q151)
          let q325 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q150) 1 RankCircuits.Cash.Proof.eps
          have q326 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q325 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          let q327 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q151) 1 RankCircuits.Cash.Proof.eps)
          have q328 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q326 (@RankCircuits.Cash.Proof.azr ℝ q7 q327)
          have q329 := @RankCircuits.Cash.L.topD ℝ q7 (RankCircuits.Cash.Proof.node q327 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q325))
          have q331 := fun (q148 : RankCircuits.Cash.L.D q150 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q152 q153 q324 q328 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q304) q148 (RankCircuits.Cash.L.packD _ _ q322) q329
            (@Eq.refl Bool true)
          have q333 := fun (q146 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q116 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q147 _ _ _
            (RankCircuits.Cash.L.refute _ _ q331) (RankCircuits.Cash.L.refute _ _ q331) q146 rfl
          have q335 := fun (q144 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q116 3 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q145 _ _ _
            (RankCircuits.Cash.L.refute _ _ q333) (RankCircuits.Cash.L.refute _ _ q331) q144 rfl
          have q337 := fun (q142 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q116 6 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q143 _ _ _
            (RankCircuits.Cash.L.refute _ _ q335) (RankCircuits.Cash.L.refute _ _ q335) q142 rfl
          have q339 := fun (q140 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q116 7 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q141 _ _ _
            (RankCircuits.Cash.L.refute _ _ q337) (RankCircuits.Cash.L.refute _ _ q331) q140 rfl
          have q341 := fun (q138 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q116 14 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q139 _ _ _
            (RankCircuits.Cash.L.refute _ _ q339) (RankCircuits.Cash.L.refute _ _ q339) q138 rfl
          have q343 := fun (q136 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q116 15 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q137 _ _ _
            (RankCircuits.Cash.L.refute _ _ q341) (RankCircuits.Cash.L.refute _ _ q331) q136 rfl
          have q345 := fun (q133 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q116 30 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q135 _ _ _
            (RankCircuits.Cash.L.refute _ _ q343) (RankCircuits.Cash.L.refute _ _ q343) q133 rfl
          have q347 := fun (q131 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q116 31 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q132 _ _ _
            (RankCircuits.Cash.L.refute _ _ q345) (RankCircuits.Cash.L.refute _ _ q331) q131 rfl
          have q349 := fun (q128 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q116 62 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q130 _ _ _
            (RankCircuits.Cash.L.refute _ _ q347) (RankCircuits.Cash.L.refute _ _ q347) q128 rfl
          have q351 := fun (q125 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q116 124 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q127 _ _ _
            (RankCircuits.Cash.L.refute _ _ q349) (RankCircuits.Cash.L.refute _ _ q349) q125 rfl
          have q353 := fun (q122 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q116 125 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q124 _ _ _
            (RankCircuits.Cash.L.refute _ _ q351) (RankCircuits.Cash.L.refute _ _ q331) q122 rfl
          have q355 := fun (q119 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q116 250 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q121 _ _ _
            (RankCircuits.Cash.L.refute _ _ q353) (RankCircuits.Cash.L.refute _ _ q353) q119 rfl
          let q357 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q116 500 RankCircuits.Cash.Proof.eps)
          have q358 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q357
          let q360 : ℝ := Nat.cast (Stage.K p)
          let q361 := RankCircuits.Cash.Proof.pre q360 1 RankCircuits.Cash.Proof.eps
          have q362 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q7 q360)
          let q364 := q360⁻¹
          let q367 := RankCircuits.Cash.Proof.pre q364 1 RankCircuits.Cash.Proof.eps
          let q368 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q367
          let q370 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (zone r) 1 RankCircuits.Cash.Proof.eps)
          have q371 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q370
          let q373 := RankCircuits.Cash.Proof.pre (Stage.band p) 1 q45
          let q374 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q373
          have q375 := RankCircuits.Cash.Proof.preL (Stage.band p) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q45)
          have q376 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q375 rfl
          let q378 := RankCircuits.Cash.Proof.pre (Stage.band p) 1 RankCircuits.Cash.Proof.eps
          let q379 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q378
          have q380 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q379
          have q381 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
          have q382 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q381 (@RankCircuits.Cash.Proof.azl ℝ q7 q379)
          have q383 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl
          have q384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q10 rfl
          have q385 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q383 q384 (RankCircuits.Cash.L.packD _ _ q50)
          have q386 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q378 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
          have q387 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q80 q386 q33
          have q388 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q378 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q389 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q381 q388 q33
          have q390 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Stage.band p)
          have q391 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q7) q12 q384
          have q392 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q7 1 2) q391
          have q393 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
          have q394 := @RankCircuits.Cash.Proof.ajs ℝ q7 q379 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps)
          have q395 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q390 (RankCircuits.Cash.Proof.normNeg _ _ _ q392 q393) q394
          have q396 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q395 (And.left (Stage.band_rule p))
          have q397 := RankCircuits.Cash.L.negD _ _ 5 q389 (RankCircuits.Cash.L.packD _ _ q396)
          have q398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
          have q399 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q378) rfl
          have q400 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q378)
          have q401 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q398 q399 q400
          have q402 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q53 q401 q397
          have q403 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q10 rfl
          have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q378) rfl
          have q405 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q379
          have q406 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q403 q404 q405
          have q407 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q383 q406 (RankCircuits.Cash.L.negD _ _ _ q387 q402)
          have q408 := @RankCircuits.Cash.L.linkOne ℝ q7 RankCircuits.Cash.L.Rules.realLaw
          have q409 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q410 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q408 q200 q383 q53 q398 q409
          have q411 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          let q412 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q379) 1 RankCircuits.Cash.Proof.eps)
          have q413 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q411 (@RankCircuits.Cash.Proof.azr ℝ q7 q412)
          have q414 := @RankCircuits.Cash.L.topD ℝ q7 (RankCircuits.Cash.Proof.node q412 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
          have q416 := fun (q377 : RankCircuits.Cash.L.D q379 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q380 q410 q382 q413 _ _ _ _ q377 q385 q407 q414 (@Eq.refl Bool true)
          have q418 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q75
          have q419 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q381 (@RankCircuits.Cash.Proof.azl ℝ q7 q75)
          have q420 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q45 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
          have q421 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q80 q420 q33
          have q422 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q381 q46 q33
          have q423 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q75 _ _ q44 (RankCircuits.Cash.Proof.normNeg _ _ _ q392 q393) (@RankCircuits.Cash.Proof.ajs ℝ _ q75 _))
            (And.left (@h_rule p r))
          have q424 := RankCircuits.Cash.L.negD _ _ 5 q422 (RankCircuits.Cash.L.packD _ _ q423)
          have q425 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q45) rfl
          have q426 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q45)
          have q427 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q398 q425 q426
          have q428 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q53 q427 q424
          have q429 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q45) rfl
          have q430 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q75
          have q431 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q403 q429 q430
          have q432 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q383 q431 (RankCircuits.Cash.L.negD _ _ _ q421 q428)
          have q434 := fun (q417 : RankCircuits.Cash.L.D q75 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q418 q410 q419 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q411
            (@RankCircuits.Cash.Proof.azl ℝ _ _)) _ _ _ _ q417 q385 q432 (@RankCircuits.Cash.L.topD ℝ _ _) rfl
          have q436 := fun (q372 : RankCircuits.Cash.L.D q374 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q376 _ _ _ (RankCircuits.Cash.L.refute _ _ q416) (RankCircuits.Cash.L.refute _ _ q434) q372 rfl
          have q437 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q390 q44 q376
          have q438 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (zone r) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q439 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (zone r)) q438
          have q440 := @RankCircuits.Cash.Proof.ajs ℝ q7 q374 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (zone r) 1 RankCircuits.Cash.Proof.eps))
          have q441 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q437 q439 q440
          have q442 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q441 (@zone_eq p r)
          have q443 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (zone r) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q444 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q373 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q445 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q443 q444 q33
          have q446 := RankCircuits.Cash.L.negD _ _ 4 q445 (RankCircuits.Cash.L.packD _ _ q442)
          have q447 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q373 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q448 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q438 q447 q33
          have q449 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q374
          have q450 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (zone r) 1 RankCircuits.Cash.Proof.eps)) q374 q370 RankCircuits.Cash.Proof.z q374 q443
            (@RankCircuits.Cash.Proof.azl ℝ q7 q374)
          let q451 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q370) 1 RankCircuits.Cash.Proof.eps
          have q452 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q451 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          let q453 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q374) 1 RankCircuits.Cash.Proof.eps
          have q454 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q453)
          have q455 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q452 q454
          have q456 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q451 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q457 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q453 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q458 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q451) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q453) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q451) (RankCircuits.Cash.Proof.leaf
            ⟨1, 0, 0⟩ q453) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q456 q457 q33
          have q459 := @RankCircuits.Cash.L.topD ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q451) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q453))
          have q461 := fun (q369 : RankCircuits.Cash.L.D q370 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q449 q371 q450 q455 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q436) q369 (RankCircuits.Cash.L.negD _ _ 4 q448 q446)
            (RankCircuits.Cash.L.negD _ _ _ q458 q459) (@Eq.refl Bool true)
          let q463 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (zone r) 1 q367)
          have q464 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q463
          have q465 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q95
          have q466 := @RankCircuits.Cash.Proof.left1 ℝ _ q463 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13) q95 RankCircuits.Cash.Proof.z q463 q100 (@RankCircuits.Cash.Proof.azr ℝ q7 q463)
          have q467 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q468 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (row r)) q467
          have q469 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
          have q470 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q468 q469
          have q473 := @RankCircuits.Cash.Rules.div_rule ℝ q7 (zone r) q360
          have q474 := RankCircuits.Cash.Proof.preL (zone r) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q367)
          have q475 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q474 rfl
          have q476 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (zone r)) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q364) q475
          have q477 := @RankCircuits.Cash.Proof.aj ℝ q7 q463 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
          have q478 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q473 q476) q468 q477
          have q479 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q478 (@row_eq p r)
          let q480 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q95) 1 RankCircuits.Cash.Proof.eps
          have q481 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q480 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          let q482 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q463) 1 RankCircuits.Cash.Proof.eps)
          have q483 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q481 (@RankCircuits.Cash.Proof.azr ℝ q7 q482)
          have q484 := @RankCircuits.Cash.L.topD ℝ q7 (RankCircuits.Cash.Proof.node q482 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q480))
          have q490 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q7 q360)
          have q492 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q33
          have q493 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q364) q492 (@RankCircuits.Cash.Proof.azr ℝ q7 q368)
          have q498 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q361 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q499 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q360) q498
          have q500 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q361)
          have q501 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q499 q500
          have q503 := @RankCircuits.Cash.Rules.natNonneg ℝ q7 (Stage.K p)
          have q504 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q360 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q360) q492 (@RankCircuits.Cash.Proof.azr ℝ _ _)) q503
          have q505 := RankCircuits.Cash.L.negD _ _ 5 q498 (RankCircuits.Cash.L.packD _ _ q504)
          have q507 := fun (q497 : q360 < 0) => have q502 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q501 q497 :); have q506 := (RankCircuits.Cash.L.intersect _ 1 6
            (RankCircuits.Cash.L.packD _ _ q502) q505 :); (RankCircuits.Cash.L.botD _ q506 :)
          have q508 := fun (q489 : RankCircuits.Cash.L.D q368 2) => have q496 := (fun (q491 : 0 ≤ q364) => have q494 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q493 q491 :);
            have q495 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q494) q489 :); (RankCircuits.Cash.L.botD _ q495 :) :); (Or.elim q490 q496 q507 :)
          have q519 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q116 2 _ q150 _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q116 1 q150 _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q116 q150
            (@RankCircuits.Cash.Proof.normAtom ℝ q7 q116)) q147) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q116) q145) q143
          have q520 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q519 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q116) q141
          have q521 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q520 q139
          have q522 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q521 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q116) q137
          have q523 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q522 q135
          have q524 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q523 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q116) q132
          have q525 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q524 q130
          have q526 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q525 q127
          have q527 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q526 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q116) q124
          have q528 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q527 q121
          have q529 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q528 q118
          have q530 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q529 q499 (@RankCircuits.Cash.Proof.aj ℝ _ q357 _)
          have q531 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q530 (Stage.cast_K p)
          have q532 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Real.log q360)
          have q533 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q360) q532
          have q534 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q361 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q535 := @RankCircuits.Cash.Proof.left1 ℝ _ q357 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q361) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q361) RankCircuits.Cash.Proof.z q357 q534 (@RankCircuits.Cash.Proof.azr ℝ q7 q357)
          have q536 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (Real.log q360) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          let q537 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q357) 1 RankCircuits.Cash.Proof.eps)
          have q538 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q536 (@RankCircuits.Cash.Proof.azr ℝ q7 q537)
          have q539 := @RankCircuits.Cash.L.topD ℝ q7 (RankCircuits.Cash.Proof.node q537 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log q360) 1 RankCircuits.Cash.Proof.eps)))
          have q543 := fun (q115 : ¬0 < row r) => have q471 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q470 (RankCircuits.Cash.Proof.negLT _ _ _ q115) :); have q472 := (RankCircuits.Cash.L.negD _ _ 5 q100
            (RankCircuits.Cash.L.packD _ _ q471) :); have q486 := (fun (q462 : RankCircuits.Cash.L.D q463 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q464 q465 q466 q483 _ 6 4 _ q462 q472
            (RankCircuits.Cash.L.packD _ _ q479) q484 (@Eq.refl Bool true) :); have q488 := (fun (q366 : RankCircuits.Cash.L.D q368 1) => RankCircuits.Cash.L.Product.conflict _ _ _ q475 _ _ _ (RankCircuits.Cash.L.refute _ _ q461) q366
            (RankCircuits.Cash.L.refute _ _ q486) (@Eq.refl Bool true) :); have q509 := (RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q488) (RankCircuits.Cash.L.refute _ _ q508) :);
            have q510 := (@RankCircuits.Cash.L.weaken ℝ _ q368 4 6 rfl q509 :); have q512 := (fun (q363 : 0 < q364) => have q365 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _
            (@RankCircuits.Cash.Proof.normSub ℝ _ q364 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q364) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q33)
            (@RankCircuits.Cash.Proof.azr ℝ _ _)) q363 :); have q511 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q365) q510 :); (RankCircuits.Cash.L.botD _ q511 :) :); have q517 := (fun
            (q359 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q361) 1) => have q516 := (fun (q513 : q360 ≤ 0) => have q514 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q501 q513 :);
            have q515 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q514) (RankCircuits.Cash.L.negD _ _ _ q498 q359) :); (RankCircuits.Cash.L.botD _ q515 :) :); (Or.elim (And.left (And.right q362)) q512 q516 :) :);
            have q518 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q517) (RankCircuits.Cash.L.packD _ _ q504) :); have q541 := (fun (q356 : RankCircuits.Cash.L.D q357 3) =>
            RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q358 q533 q535 q538 _ _ 4 _ q356 q518 (RankCircuits.Cash.L.packD _ _ q531) q539 (@Eq.refl Bool true) :);
            (RankCircuits.Cash.L.Product.conflict _ _ _ q118 _ _ _ (RankCircuits.Cash.L.refute _ _ q355) (RankCircuits.Cash.L.refute _ _ q355) (RankCircuits.Cash.L.refute _ _ q541) rfl :)
          have q544 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q114 (Classical.byContradiction q543)
          have q545 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q13) rfl
          have q546 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q544 q53 q545
          have q547 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q13)
          have q548 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q50 q546 q547
          have q549 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q13 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q550 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q95
          have q551 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q549 q550
          let q552 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q95
          have q553 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q551 (@RankCircuits.Cash.Proof.aj ℝ q7 q552 q74)
          have q554 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q552 q74) q75
          have q555 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q553 q554
          have q556 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q548 q78 q555
          have q557 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q9) q32
          have q558 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q559 := @RankCircuits.Cash.Proof.normNeg ℝ _ (-q2) q35 q22 q557 q558
          have q560 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q54) q22
          have q561 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (|q2|)) q559 q560
          have q562 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q561 (And.left (And.right q51))
          have q563 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q562 q53 (@RankCircuits.Cash.Proof.mulL ℝ _ _ q22 _ _ q93 _ q55 q91 (@RankCircuits.Cash.Proof.aj ℝ _ _ q93))
          have q571 := fun (q1 : ¬q5 ≤ 1) => have q83 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q82 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
            have q88 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q83 q53 q87 :); have q111 := (fun (q43 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
            ⟨1, 0, 1⟩ q13) q24)) => have q98 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q88 (RankCircuits.Cash.Proof.heqMul _ _ _ q43 q97) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q95 _ _ q93 _
            (@RankCircuits.Cash.Proof.aj ℝ _ _ q95) (@RankCircuits.Cash.Proof.right0 ℝ _ q92 q93 _ _ q93 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q18 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q93))
            (@RankCircuits.Cash.Proof.aj ℝ _ _ q93)) :); have q107 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q79 q98 q106 :);
            have q110 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q49 q107 q109 :); (RankCircuits.Cash.Proof.hfalse q110 :) :); have q569 := (fun
            (q112 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q34 q37)) => have q564 := (RankCircuits.Cash.Proof.heqMul _ _ _ q112 (@RankCircuits.Cash.Proof.mulL ℝ _ q34 q37 _ _ _ _ q71
            (@RankCircuits.Cash.Proof.mulL ℝ _ q23 q35 _ q92 _ _ q90 q56 (@RankCircuits.Cash.Proof.aj ℝ _ q92 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
            have q565 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q563 q564 (@RankCircuits.Cash.Proof.both ℝ _ _ q93 _ _ _ q92 _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
            (@RankCircuits.Cash.Proof.right1 ℝ _ q92 _ q93 _ q92 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q21 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q92)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q92)) :);
            have q566 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q88 q565 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q92 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
            (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q18 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
            have q567 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q556 q566 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q75 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q552 q74 _ _ _ _ _
            (@RankCircuits.Cash.Proof.both ℝ _ _ q95 _ _ _ _ _ q99 q467 q101) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q54 _ _ (@Eq.refl Bool true)) q101) q103) :);
            have q568 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q49 q567 q109 :); (RankCircuits.Cash.Proof.hfalse q568 :) :); (Or.elim (Or.imp q29 q41 (And.right (And.right q42))) q111 q569 :)
          exact Classical.byContradiction q571), fun k => ⟨?_,?_⟩⟩
    · (set_option backward.isDefEq.respectTransparency false in
       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q4 := zmid r σ i m + row r / 2
       let q5 := zmid r σ i k - row r / 2
       let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q7 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (knot (zone r) k)
       have q8 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (knot (zone r) (max' M h))
       have q9 := @RankCircuits.Cash.Rules.div_rule ℝ q6 (zone r) (Nat.cast (Stage.K p))
       have q10 := @RankCircuits.Cash.Proof.normAtom ℝ q6 ((Nat.cast (Stage.K p))⁻¹)
       have q11 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre (Nat.cast (Stage.K p))⁻¹ 1 RankCircuits.Cash.Proof.eps)
       have q12 := @RankCircuits.Cash.Proof.preL _ q6 (zone r) _ _ _ 1 q11
       have q13 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
       have q14 := @RankCircuits.Cash.Proof.normMul _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 (zone r)) q10 q13
       let q15 := RankCircuits.Cash.Proof.pre (knot (zone r) (max' M h)) (nat_lit 1) RankCircuits.Cash.Proof.eps
       let q16 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q15
       let q17 := RankCircuits.Cash.Proof.pre (zone r) (nat_lit 1) (RankCircuits.Cash.Proof.pre (Nat.cast (Stage.K p))⁻¹ (nat_lit 1) RankCircuits.Cash.Proof.eps)
       let q18 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q17
       have q19 := @RankCircuits.Cash.Proof.normAdd _ q6 _ _ _ _ _ q8 (Eq.trans q9 q14) (@RankCircuits.Cash.Proof.aj ℝ q6 q16 q18)
       have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q22 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
       let q23 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q15
       have q24 := @RankCircuits.Cash.Proof.both ℝ q6 q16 q18 q23 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q20 q21 q22
       have q25 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ q19 q24
       let q26 := RankCircuits.Cash.Proof.pre (knot (zone r) k) (nat_lit 1) RankCircuits.Cash.Proof.eps
       let q27 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q26
       have q28 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q23 q27) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
       have q29 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q27 q23) q28
       have q30 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ q7 q25 q29
       let q32 := RankCircuits.Cash.Proof.pre (zone r) (nat_lit 1) RankCircuits.Cash.Proof.eps
       have q33 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32)
       let q35 := RankCircuits.Cash.Proof.pre (Rise.h r) (nat_lit 1) RankCircuits.Cash.Proof.eps
       let q36 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (RankCircuits.Cash.Proof.pre (Stage.band p) (nat_lit 1) q35)
       have q37 := @RankCircuits.Cash.Proof.preL _ q6 (Stage.band p) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q35)
       have q38 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
       let q40 := RankCircuits.Cash.Proof.pre (Stage.band p) (nat_lit 1) RankCircuits.Cash.Proof.eps
       let q41 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q40
       have q42 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q41
       have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
       have q44 := @RankCircuits.Cash.Proof.left0 _ q6 _ _ _ _ _ q43 (@RankCircuits.Cash.Proof.azl ℝ q6 q41)
       have q45 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl
       have q46 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
       have q47 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q46 rfl
       have q48 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl
       have q49 := @RankCircuits.Cash.L.posScaleD _ q6 _ _ _ 1 q45 q47 (@RankCircuits.Cash.L.packD _ q6 _ _ q48)
       have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q51 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q40 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q52 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q50 q51 q22
       have q53 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl
       have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q55 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q43 q54 q22
       have q56 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Stage.band p)
       have q57 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q46 rfl
       have q58 := @RankCircuits.Cash.Proof.invConst _ q6 _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 2) q57
       have q59 := @RankCircuits.Cash.Proof.normMul _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q58 q47
       have q60 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 1 2) q59
       have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       have q62 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ q60 q61
       have q63 := @RankCircuits.Cash.Proof.ajs ℝ q6 q41 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps)
       have q64 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ q56 q62 q63
       have q65 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ q64 (And.left (Stage.band_rule p))
       have q66 := @RankCircuits.Cash.L.negD _ q6 _ _ 5 q55 (@RankCircuits.Cash.L.packD _ q6 _ _ q65)
       have q67 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
       have q68 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q40) rfl
       have q69 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q40)
       have q70 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q67 q68 q69
       have q71 := @RankCircuits.Cash.L.posScaleD _ q6 _ _ _ 6 q53 q70 q66
       have q72 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q46 rfl
       have q73 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q40) rfl
       have q74 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q41
       have q75 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q72 q73 q74
       have q76 := @RankCircuits.Cash.L.posScaleD _ q6 _ _ _ 5 q45 q75 (@RankCircuits.Cash.L.negD _ q6 _ _ _ q52 q71)
       have q77 := @RankCircuits.Cash.L.linkOne ℝ q6 RankCircuits.Cash.L.Rules.realLaw
       have q78 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
       have q79 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q80 := @RankCircuits.Cash.L.ratio _ q6 _ _ _ _ _ _ _ q77 q78 q45 q53 q67 q79
       have q81 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q82 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q41) (nat_lit 1) RankCircuits.Cash.Proof.eps)
       have q83 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q81 (@RankCircuits.Cash.Proof.azr ℝ q6 q82)
       have q84 := @RankCircuits.Cash.L.topD ℝ q6 (RankCircuits.Cash.Proof.node q82 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
       have q86 := fun (q39 : RankCircuits.Cash.L.D q41 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q42 q80 q44 q83 _ _ _ _ q39 q49 q76 q84 (@Eq.refl Bool true)
       let q88 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q35
       have q89 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q88
       have q90 := @RankCircuits.Cash.Proof.left0 _ q6 _ _ _ _ _ q43 (@RankCircuits.Cash.Proof.azl ℝ q6 q88)
       have q91 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q35 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q92 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q50 q91 q22
       have q93 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q94 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q43 q93 q22
       have q95 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Rise.h r)
       have q96 := @RankCircuits.Cash.Proof.ajs ℝ q6 q88 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps)
       have q97 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ q95 q62 q96
       have q98 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ q97 (And.left (@h_rule p r))
       have q99 := @RankCircuits.Cash.L.negD _ q6 _ _ 5 q94 (@RankCircuits.Cash.L.packD _ q6 _ _ q98)
       have q100 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q35) rfl
       have q101 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q35)
       have q102 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q67 q100 q101
       have q103 := @RankCircuits.Cash.L.posScaleD _ q6 _ _ _ 6 q53 q102 q99
       have q104 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q35) rfl
       have q105 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q88
       have q106 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q72 q104 q105
       have q107 := @RankCircuits.Cash.L.posScaleD _ q6 _ _ _ 5 q45 q106 (@RankCircuits.Cash.L.negD _ q6 _ _ _ q92 q103)
       have q109 := fun (q87 : RankCircuits.Cash.L.D q88 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q89 q80 q90 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q81 (@RankCircuits.Cash.Proof.azr ℝ _ _)) _ _ _ _ q87 q49 q107
         (@RankCircuits.Cash.L.topD ℝ _ _) rfl
       have q111 := fun (q34 : RankCircuits.Cash.L.D q36 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q38 _ _ _ (@RankCircuits.Cash.L.refute _ q6 _ _ q86) (@RankCircuits.Cash.L.refute _ q6 _ _ q109) q34 rfl
       have q112 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q114 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 (zone r)) q113
       have q115 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32)
       have q116 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q114 q115
       have q119 := @RankCircuits.Cash.Proof.normMul _ q6 _ _ _ _ _ q56 q95 q38
       have q120 := @RankCircuits.Cash.Proof.aj ℝ q6 q36 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32)
       have q121 := @RankCircuits.Cash.Proof.normSub ℝ q6 (Stage.band p * Rise.h r) (zone r) q36 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32) (RankCircuits.Cash.Proof.node q36 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32)) q119 q114 q120
       have q122 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.eq _ _ _ q121 (@zone_eq p r)
       have q123 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q36
       have q124 := @RankCircuits.Cash.Proof.left1 ℝ q6 q36 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32) RankCircuits.Cash.Proof.z q36 q112 (@RankCircuits.Cash.Proof.azr ℝ q6 q36)
       let q125 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q32)) (nat_lit 1) RankCircuits.Cash.Proof.eps
       have q126 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q125 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q127 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q36) (nat_lit 1) RankCircuits.Cash.Proof.eps)
       have q128 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q126 (@RankCircuits.Cash.Proof.azr ℝ q6 q127)
       have q129 := @RankCircuits.Cash.L.topD ℝ q6 (RankCircuits.Cash.Proof.node q127 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q125))
       have q131 := fun (q31 : ¬0 < zone r) => have q117 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q116 (RankCircuits.Cash.Proof.negLT _ _ _ q31) :); have q118 := (RankCircuits.Cash.L.negD _ _ 5 q112
         (RankCircuits.Cash.L.packD _ _ q117) :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q123 q33 q124 q128 _ 6 4 _ (@RankCircuits.Cash.L.refute _ q6 _ _ q111) q118 (@RankCircuits.Cash.L.packD _ q6 _ _ q122) q129
                                                     (@Eq.refl Bool true) :)
       have q137 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q17) (@Eq.refl Bool true)
       let q138 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q17
       have q139 := @RankCircuits.Cash.Proof.normMul ℝ q6 (zone r / Nat.cast (Stage.K p)) ((2)⁻¹) q18 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) q138 (Eq.trans q9 q14) q58 q137
       have q140 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 (row r) 2) q139
       have q141 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (shift σ i)
       let q142 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (RankCircuits.Cash.Proof.pre (shift σ i) (nat_lit 1) RankCircuits.Cash.Proof.eps)
       have q143 := @RankCircuits.Cash.Proof.normAdd _ q6 _ _ _ _ _ q141 q8 (@RankCircuits.Cash.Proof.ajs ℝ q6 q142 q16)
       have q144 := @RankCircuits.Cash.Proof.aj ℝ q6 q16 (RankCircuits.Cash.Proof.node q138 q142)
       have q145 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q142 q138) q144
       have q146 := @RankCircuits.Cash.Proof.normAdd _ q6 _ _ _ _ _ q143 q140 q145
       have q147 := @RankCircuits.Cash.Proof.normAdd ℝ q6 (shift σ i) (knot (zone r) k) q142 q27 (RankCircuits.Cash.Proof.node q27 q142) q141 q7 (@RankCircuits.Cash.Proof.ajs ℝ q6 q142 q27)
       have q148 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q17 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       let q149 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q17
       have q150 := @RankCircuits.Cash.Proof.normNeg ℝ q6 (row r / 2) q138 q149 q140 q148
       have q151 := @RankCircuits.Cash.Proof.aj ℝ q6 q27 (RankCircuits.Cash.Proof.node q149 q142)
       have q152 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q142 q149) q151
       have q153 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ q147 q150 q152
       have q154 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q155 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q17 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
       have q156 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (shift σ i) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q157 := @RankCircuits.Cash.Proof.both ℝ q6 q149 q142 q138 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
         (shift σ i) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q155 q156 q22
       have q158 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q154 q157 q22
       have q159 := @RankCircuits.Cash.Proof.normNeg _ q6 q5 _ _ q153 q158
       let q160 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q26
       have q161 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q17 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
       have q162 := @RankCircuits.Cash.Proof.both ℝ q6 q138 q142 q138 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (shift σ i) 1 RankCircuits.Cash.Proof.eps)) q18 RankCircuits.Cash.Proof.z q18 q161 q156
         (@RankCircuits.Cash.Proof.azr ℝ q6 q18)
       have q163 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q16 q160) q18
       have q164 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q16 q160) q162 q163
       have q165 := @RankCircuits.Cash.Proof.normSub _ q6 q4 _ _ _ _ q146 q159 q164
       have q167 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q168 := @RankCircuits.Cash.Proof.both ℝ q6 q23 q27 q16 q160 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q167 q154 q22
       have q169 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q170 := @RankCircuits.Cash.Proof.both ℝ q6 (RankCircuits.Cash.Proof.node q23 q27) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
         (RankCircuits.Cash.Proof.node q16 q160) q18 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q168 q169 q22
       exact fun (q1 : t < send r i.val s k) => have q134 := (fun (q132 : k ≤ m) => have q133 := (LT.lt.trans_le q1 (@send_mono _ r i.val s _ _ q132) :); (hm q133 :) :); have q135 := (knot_gap (Classical.byContradiction q131)
         (lt_of_not_ge q134) :); have q136 := (@RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ q30 q135 :); have q172 := (fun (q2 : ¬q4 ≤ q5) =>
         have q166 := (@RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ q165 (RankCircuits.Cash.Proof.negLE _ _ _ q2) :); have q171 := (@RankCircuits.Cash.Proof.hadd _ q6 _ _ _ _ _ q136 q166 q170 :);
         (@RankCircuits.Cash.Proof.hfalse _ q6 q171 :) :); (Classical.byContradiction q172 :))
    · (set_option backward.isDefEq.respectTransparency false in
       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q4 := zmid r σ i k + row r / 2
       let q5 := zmid r σ i m + row r / 2
       let q7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       let q8 := RankCircuits.Cash.Proof.pre (zone r) (nat_lit 1) RankCircuits.Cash.Proof.eps
       have q9 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
       let q11 := RankCircuits.Cash.Proof.pre (Rise.h r) (nat_lit 1) RankCircuits.Cash.Proof.eps
       let q12 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (RankCircuits.Cash.Proof.pre (Stage.band p) (nat_lit 1) q11)
       have q13 := @RankCircuits.Cash.Proof.preL _ q7 (Stage.band p) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q11)
       have q14 := @RankCircuits.Cash.Proof.mLeaf _ q7 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
       let q16 := RankCircuits.Cash.Proof.pre (Stage.band p) (nat_lit 1) RankCircuits.Cash.Proof.eps
       let q17 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q16
       have q18 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q17
       have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
       have q20 := @RankCircuits.Cash.Proof.left0 _ q7 _ _ _ _ _ q19 (@RankCircuits.Cash.Proof.azl ℝ q7 q17)
       have q21 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl
       have q22 := @RankCircuits.Cash.Proof.epsL ℝ q7 RankCircuits.Cash.Proof.eps
       have q23 := @RankCircuits.Cash.Proof.mLeaf _ q7 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q22 rfl
       have q24 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl
       have q25 := @RankCircuits.Cash.L.posScaleD _ q7 _ _ _ 1 q21 q23 (@RankCircuits.Cash.L.packD _ q7 _ _ q24)
       have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q16 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q28 := @RankCircuits.Cash.Proof.azl ℝ q7 RankCircuits.Cash.Proof.z
       have q29 := @RankCircuits.Cash.Proof.both _ q7 _ _ _ _ _ _ _ q26 q27 q28
       have q30 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl
       have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q32 := @RankCircuits.Cash.Proof.both _ q7 _ _ _ _ _ _ _ q19 q31 q28
       have q33 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Stage.band p)
       have q34 := @RankCircuits.Cash.Proof.mLeaf _ q7 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q22 rfl
       have q35 := @RankCircuits.Cash.Proof.invConst _ q7 _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q7 2) q34
       have q36 := @RankCircuits.Cash.Proof.normMul _ q7 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q7) q35 q23
       have q37 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q7 1 2) q36
       have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       have q39 := @RankCircuits.Cash.Proof.normNeg _ q7 _ _ _ q37 q38
       have q40 := @RankCircuits.Cash.Proof.ajs ℝ q7 q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps)
       have q41 := @RankCircuits.Cash.Proof.normSub _ q7 _ _ _ _ _ q33 q39 q40
       have q42 := @RankCircuits.Cash.Proof.certify _ q7 RankCircuits.Cash.Proof.Kind.ge _ _ _ q41 (And.left (Stage.band_rule p))
       have q43 := @RankCircuits.Cash.L.negD _ q7 _ _ 5 q32 (@RankCircuits.Cash.L.packD _ q7 _ _ q42)
       have q44 := @RankCircuits.Cash.Proof.mLeaf _ q7 _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
       have q45 := @RankCircuits.Cash.Proof.mLeaf _ q7 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q16) rfl
       have q46 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q16)
       have q47 := @RankCircuits.Cash.Proof.mulL _ q7 _ _ _ _ _ _ q44 q45 q46
       have q48 := @RankCircuits.Cash.L.posScaleD _ q7 _ _ _ 6 q30 q47 q43
       have q49 := @RankCircuits.Cash.Proof.mLeaf _ q7 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q22 rfl
       have q50 := @RankCircuits.Cash.Proof.mLeaf _ q7 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q16) rfl
       have q51 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q17
       have q52 := @RankCircuits.Cash.Proof.mulL _ q7 _ _ _ _ _ _ q49 q50 q51
       have q53 := @RankCircuits.Cash.L.posScaleD _ q7 _ _ _ 5 q21 q52 (@RankCircuits.Cash.L.negD _ q7 _ _ _ q29 q48)
       have q54 := @RankCircuits.Cash.L.linkOne ℝ q7 RankCircuits.Cash.L.Rules.realLaw
       have q55 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
       have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q57 := @RankCircuits.Cash.L.ratio _ q7 _ _ _ _ _ _ _ q54 q55 q21 q30 q44 q56
       have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q59 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q17) (nat_lit 1) RankCircuits.Cash.Proof.eps)
       have q60 := @RankCircuits.Cash.Proof.left1 _ q7 _ _ _ _ _ q58 (@RankCircuits.Cash.Proof.azr ℝ q7 q59)
       have q61 := @RankCircuits.Cash.L.topD ℝ q7 (RankCircuits.Cash.Proof.node q59 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
       have q63 := fun (q15 : RankCircuits.Cash.L.D q17 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q18 q57 q20 q60 _ _ _ _ q15 q25 q53 q61 (@Eq.refl Bool true)
       let q65 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q11
       have q66 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q65
       have q67 := @RankCircuits.Cash.Proof.left0 _ q7 _ _ _ _ _ q19 (@RankCircuits.Cash.Proof.azl ℝ q7 q65)
       have q68 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q11 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q69 := @RankCircuits.Cash.Proof.both _ q7 _ _ _ _ _ _ _ q26 q68 q28
       have q70 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q71 := @RankCircuits.Cash.Proof.both _ q7 _ _ _ _ _ _ _ q19 q70 q28
       have q72 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Rise.h r)
       have q73 := @RankCircuits.Cash.Proof.ajs ℝ q7 q65 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps)
       have q74 := @RankCircuits.Cash.Proof.normSub _ q7 _ _ _ _ _ q72 q39 q73
       have q75 := @RankCircuits.Cash.Proof.certify _ q7 RankCircuits.Cash.Proof.Kind.ge _ _ _ q74 (And.left (@h_rule p r))
       have q76 := @RankCircuits.Cash.L.negD _ q7 _ _ 5 q71 (@RankCircuits.Cash.L.packD _ q7 _ _ q75)
       have q77 := @RankCircuits.Cash.Proof.mLeaf _ q7 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q11) rfl
       have q78 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q11)
       have q79 := @RankCircuits.Cash.Proof.mulL _ q7 _ _ _ _ _ _ q44 q77 q78
       have q80 := @RankCircuits.Cash.L.posScaleD _ q7 _ _ _ 6 q30 q79 q76
       have q81 := @RankCircuits.Cash.Proof.mLeaf _ q7 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q11) rfl
       have q82 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q65
       have q83 := @RankCircuits.Cash.Proof.mulL _ q7 _ _ _ _ _ _ q49 q81 q82
       have q84 := @RankCircuits.Cash.L.posScaleD _ q7 _ _ _ 5 q21 q83 (@RankCircuits.Cash.L.negD _ q7 _ _ _ q69 q80)
       have q86 := fun (q64 : RankCircuits.Cash.L.D q65 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q66 q57 q67 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q58 (@RankCircuits.Cash.Proof.azr ℝ _ _)) _ _ _ _ q64 q25 q84
         (@RankCircuits.Cash.L.topD ℝ _ _) rfl
       have q88 := fun (q10 : RankCircuits.Cash.L.D q12 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q14 _ _ _ (@RankCircuits.Cash.L.refute _ q7 _ _ q63) (@RankCircuits.Cash.L.refute _ q7 _ _ q86) q10 rfl
       have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q90 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q91 := @RankCircuits.Cash.Proof.normNeg _ q7 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (zone r)) q90
       have q92 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
       have q93 := @RankCircuits.Cash.Proof.normSub _ q7 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q91 q92
       have q96 := @RankCircuits.Cash.Proof.normMul _ q7 _ _ _ _ _ q33 q72 q14
       have q97 := @RankCircuits.Cash.Proof.aj ℝ q7 q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
       have q98 := @RankCircuits.Cash.Proof.normSub ℝ q7 (Stage.band p * Rise.h r) (zone r) q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8) (RankCircuits.Cash.Proof.node q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8)) q96 q91 q97
       have q99 := @RankCircuits.Cash.Proof.certify _ q7 RankCircuits.Cash.Proof.Kind.eq _ _ _ q98 (@zone_eq p r)
       have q100 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q12
       have q101 := @RankCircuits.Cash.Proof.left1 ℝ q7 q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8) RankCircuits.Cash.Proof.z q12 q89 (@RankCircuits.Cash.Proof.azr ℝ q7 q12)
       let q102 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q8)) (nat_lit 1) RankCircuits.Cash.Proof.eps
       have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q104 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q12) (nat_lit 1) RankCircuits.Cash.Proof.eps)
       have q105 := @RankCircuits.Cash.Proof.left1 _ q7 _ _ _ _ _ q103 (@RankCircuits.Cash.Proof.azr ℝ q7 q104)
       have q106 := @RankCircuits.Cash.L.topD ℝ q7 (RankCircuits.Cash.Proof.node q104 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q102))
       have q108 := fun (q6 : ¬0 < zone r) => have q94 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q93 (RankCircuits.Cash.Proof.negLT _ _ _ q6) :); have q95 := (RankCircuits.Cash.L.negD _ _ 5 q89
         (RankCircuits.Cash.L.packD _ _ q94) :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q100 q9 q101 q105 _ 6 4 _ (@RankCircuits.Cash.L.refute _ q7 _ _ q88) q95 (@RankCircuits.Cash.L.packD _ q7 _ _ q99) q106
                                                    (@Eq.refl Bool true) :)
       have q110 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (knot (zone r) (max' M h))
       have q111 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (knot (zone r) k)
       let q112 := RankCircuits.Cash.Proof.pre (knot (zone r) k) (nat_lit 1) RankCircuits.Cash.Proof.eps
       have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q114 := @RankCircuits.Cash.Proof.normNeg _ q7 _ _ _ q111 q113
       let q115 := RankCircuits.Cash.Proof.pre (knot (zone r) (max' M h)) (nat_lit 1) RankCircuits.Cash.Proof.eps
       let q116 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q115
       have q117 := @RankCircuits.Cash.Proof.aj ℝ q7 q116 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q112)
       have q118 := @RankCircuits.Cash.Proof.normSub _ q7 _ _ _ _ _ q110 q114 q117
       have q120 := @RankCircuits.Cash.Proof.epsR ℝ q7 (RankCircuits.Cash.Proof.pre (row r) 1 RankCircuits.Cash.Proof.eps)
       have q121 := @RankCircuits.Cash.Proof.mLeaf _ q7 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q120 rfl
       have q122 := @RankCircuits.Cash.Proof.normMul _ q7 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (row r)) q35 q121
       have q123 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q7 (row r) 2) q122
       have q124 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (shift σ i)
       let q125 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (RankCircuits.Cash.Proof.pre (shift σ i) (nat_lit 1) RankCircuits.Cash.Proof.eps)
       let q126 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q112
       have q127 := @RankCircuits.Cash.Proof.normAdd _ q7 _ _ _ _ _ q124 q111 (@RankCircuits.Cash.Proof.aj ℝ q7 q125 q126)
       let q128 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } (RankCircuits.Cash.Proof.pre (row r) (nat_lit 1) RankCircuits.Cash.Proof.eps)
       have q129 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.node q125 q126) q128
       have q130 := @RankCircuits.Cash.Proof.normAdd _ q7 _ _ _ _ _ q127 q123 q129
       have q131 := @RankCircuits.Cash.Proof.normAdd ℝ q7 (shift σ i) (knot (zone r) (max' M h)) q125 q116 (RankCircuits.Cash.Proof.node q116 q125) q124 q110 (@RankCircuits.Cash.Proof.ajs ℝ q7 q125 q116)
       have q132 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q128 q116) q125
       have q133 := @RankCircuits.Cash.Proof.left0 _ q7 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q116 q128) q132
       have q134 := @RankCircuits.Cash.Proof.normAdd _ q7 _ _ _ _ _ q131 q123 q133
       have q135 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (shift σ i) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q136 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (row r) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       have q137 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q115 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q138 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q115
       have q139 := @RankCircuits.Cash.Proof.both ℝ q7 q128 q116 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre
         (row r) 1 RankCircuits.Cash.Proof.eps)) q138 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q136 q137 q28
       have q140 := @RankCircuits.Cash.Proof.both _ q7 _ _ _ _ _ _ _ q139 q135 q28
       have q141 := @RankCircuits.Cash.Proof.normNeg _ q7 q5 _ _ q134 q140
       have q142 := @RankCircuits.Cash.Proof.right0 ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre (row r) 1 RankCircuits.Cash.Proof.eps)) q138 q128 RankCircuits.Cash.Proof.z q138 q136
         (@RankCircuits.Cash.Proof.azl ℝ q7 q138)
       have q143 := @RankCircuits.Cash.Proof.left0 ℝ q7 q125 q126 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (shift σ i) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q126 q135
         (@RankCircuits.Cash.Proof.azl ℝ q7 q126)
       have q144 := @RankCircuits.Cash.Proof.both _ q7 _ _ _ _ _ _ _ q142 q143 (@RankCircuits.Cash.Proof.aj ℝ q7 q138 q126)
       have q145 := @RankCircuits.Cash.Proof.normSub _ q7 q4 _ _ _ _ q130 q141 q144
       have q147 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q148 := @RankCircuits.Cash.Proof.both _ q7 _ _ _ _ _ _ _ q137 q147 q28
       exact fun (q1 : ¬t < send r i.val s k) => have q109 := (@knot_mono _ _ (Classical.byContradiction q108) _ _ (le_max' _ _ (Iff.mpr (mem k) q1)) :);
         have q119 := (@RankCircuits.Cash.Proof.certify _ q7 RankCircuits.Cash.Proof.Kind.ge _ _ _ q118 q109 :); have q150 := (fun (q2 : ¬q4 ≤ q5) =>
         have q146 := (@RankCircuits.Cash.Proof.certify _ q7 RankCircuits.Cash.Proof.Kind.gt _ _ _ q145 (RankCircuits.Cash.Proof.negLE _ _ _ q2) :); have q149 := (@RankCircuits.Cash.Proof.hadd _ q7 _ _ _ _ _ q119 q146 q148 :);
         (@RankCircuits.Cash.Proof.hfalse _ q7 q149 :) :); (Classical.byContradiction q150 :))
  · refine ⟨-1, by norm_num, fun k => ⟨fun _ => ?_, fun neg => ?_⟩⟩
    · (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q6 := @RankCircuits.Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (zmid r σ i k)
       have q9 := fun (q1 : ¬-1 ≤ zmid r σ i k - row r / 2) => have q3 : ((Rise.h r) : ℝ) ≤ 1 := ((And.right (@h_rule p r)) :); have q4 : ((zmid r σ i k - row r / 2) : ℝ) < (-1) := ((not_le.mp q1) :);
         have q5 : ((|zmid r σ i k| + row r / 2) : ℝ) ≤ (Rise.h r / 2) := ((bounds k) :); have q7 : ((-zmid r σ i k) : ℝ) ≤ (|zmid r σ i k|) := ((And.left (And.right (And.right q6))) :);
         (lt_irrefl _ (by linear_combination q3 + 2 * q4 + 2 * q5 + 2 * q7 : (0 : ℝ) < 0) :)
       exact Classical.byContradiction q9)
    · exact (h ⟨k,(mem k).mpr neg⟩).elim

def zsep (σ i s t) := (r.zsep_exists σ i s t).choose

def gap := p.e.margin*r.span/2

theorem gap_eq : r.gap = p.e.margin*r.span/2 := rfl

/-- Affine branch of positive-part about y separator. -/
def yTone (u t : Fin r.T) (y : ℝ) := yn (t < u) * (y - r.ysep t)

/-- Corresponding branch on z, with same slope for matched intervals. -/
def zTone (σ : Design p) (i : Fin p.e.d) (s : ℕ) (k : Fin p.K) (t : Fin r.T) (z : ℝ) :=
  yn (t < r.send i s k) * (z - r.zsep σ i s t)

def xTone (σ : Design p) (i : Fin p.e.d) (s : ℕ) (k : Fin p.K) (t : Fin r.T) (x : ℝ) :=
  yn (t < r.send i s k) * (x - (r.ysep t + r.zsep σ i s t))

theorem xTone_add (σ i s k t y z) :
    r.xTone σ i s k t (y+z) = r.yTone (r.send i s k) t y + r.zTone σ i s k t z := by
  unfold xTone yTone zTone; ring

variable {σ : Design p} {i : Fin p.e.d} {s : ℕ} {k l : Fin p.K}
  {u v t : Fin r.T} {y z : ℝ}

theorem zTone_dom (s k t) (h : |z - r.zmid σ i l| ≤ r.row/2) :
    r.zTone σ i s k t z ≤ r.zTone σ i s l t z := by
  obtain ⟨a,b⟩ := (r.zsep_exists σ i s t).choose_spec.2 l
  unfold zTone yn zsep
  split_ifs <;> first | exact le_rfl | (set_option backward.isDefEq.respectTransparency false in
                                        rename_i qi1
                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        have q3 := @zsep_exists p r σ i s t
                                        have q6 := @RankCircuits.Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (z - zmid r σ i l)
                                        have q9 := fun (q1 : ¬0 * (z - Exists.choose q3) ≤ 1 * (z - Exists.choose q3)) => have q4 : ((1 * (z - Exists.choose q3)) : ℝ) < (0 * (z - Exists.choose q3)) := ((not_le.mp q1) :);
                                          have q5 : ((Exists.choose q3) : ℝ) ≤ (zmid r σ i l - row r / 2) := ((a qi1) :); have q7 : ((-(z - zmid r σ i l)) : ℝ) ≤ (|z - zmid r σ i l|) := ((And.left (And.right (And.right q6))) :);
                                          (lt_irrefl _ (by linear_combination h + q4 + q5 + q7 : (0 : ℝ) < 0) :)
                                        exact Classical.byContradiction q9) | (set_option backward.isDefEq.respectTransparency false in
                                                                               rename_i qi1
                                                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                               have q3 := @zsep_exists p r σ i s t
                                                                               have q6 := @RankCircuits.Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (z - zmid r σ i l)
                                                                               have q9 := fun (q1 : ¬1 * (z - Exists.choose q3) ≤ 0 * (z - Exists.choose q3)) =>
                                                                                 have q4 : ((0 * (z - Exists.choose q3)) : ℝ) < (1 * (z - Exists.choose q3)) := ((not_le.mp q1) :);
                                                                                 have q5 : ((zmid r σ i l + row r / 2) : ℝ) ≤ (Exists.choose q3) := ((b qi1) :); have q7 : ((z - zmid r σ i l) : ℝ) ≤ (|z - zmid r σ i l|) := ((And.left
                                                                                 (And.right q6)) :); (lt_irrefl _ (by linear_combination h + q4 + q5 + q7 : (0 : ℝ) < 0) :)
                                                                               exact Classical.byContradiction q9)

theorem zTone_cost (s s' k t) (h : |z - r.zmid σ i l| ≤ r.row/2) :
    r.zTone σ i s k t z ≤ r.zTone σ i s' l t z + 2 := by
  have e : r.zTone σ i s k t z ≤ yn (t < r.send i s k) * (z-r.zsep σ i s' t) + 2 := by
    unfold zTone zsep yn
    split_ifs <;>
      (first
       | (set_option backward.isDefEq.respectTransparency false in
          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          have q3 := @zsep_exists p r σ i s t
          have q4 := @zsep_exists p r σ i s' t
          have q8 := @RankCircuits.Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (Exists.choose q3)
          have q10 := @RankCircuits.Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (Exists.choose q4)
          have q13 := fun (q1 : ¬1 * (z - Exists.choose q3) ≤ 1 * (z - Exists.choose q4) + 2) => have q5 : ((|Exists.choose q3|) : ℝ) ≤ 1 := ((And.left (@Exists.choose_spec ℝ _ q3)) :); have q6 : ((|Exists.choose q4|) : ℝ) ≤ 1 := ((And.left
            (@Exists.choose_spec ℝ _ q4)) :); have q7 : ((1 * (z - Exists.choose q4) + 2) : ℝ) < (1 * (z - Exists.choose q3)) := ((not_le.mp q1) :); have q9 : ((-Exists.choose q3) : ℝ) ≤ (|Exists.choose q3|) := ((And.left (And.right
            (And.right q8))) :); have q11 : ((Exists.choose q4) : ℝ) ≤ (|Exists.choose q4|) := ((And.left (And.right q10)) :); (lt_irrefl _ (by linear_combination q5 + q6 + q7 + q9 + q11 : (0 : ℝ) < 0) :)
          exact Classical.byContradiction q13)
       | (set_option backward.isDefEq.respectTransparency false in
          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          have q3 := @zsep_exists p r σ i s t
          have q4 := @zsep_exists p r σ i s' t
          have q7 := fun (q1 : ¬0 * (z - Exists.choose q3) ≤ 0 * (z - Exists.choose q4) + 2) => have q5 : ((0 * (z - Exists.choose q4) + 2) : ℝ) < (0 * (z - Exists.choose q3)) := ((not_le.mp q1) :);
            (lt_irrefl _ (by linear_combination q5 : (0 : ℝ) < 0) :)
          exact Classical.byContradiction q7))
  apply e.trans
  obtain ⟨a,b⟩ := (r.zsep_exists σ i s' t).choose_spec.2 l
  unfold zTone yn zsep
  split_ifs <;> first | exact le_rfl | (set_option backward.isDefEq.respectTransparency false in
                                        rename_i qi1
                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        have q3 := @zsep_exists p r σ i s' t
                                        have q6 := @RankCircuits.Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (z - zmid r σ i l)
                                        have q9 := fun (q1 : ¬0 * (z - Exists.choose q3) + 2 ≤ 1 * (z - Exists.choose q3) + 2) => have q4 : ((1 * (z - Exists.choose q3) + 2) : ℝ) < (0 * (z - Exists.choose q3) + 2) := ((not_le.mp q1) :);
                                          have q5 : ((Exists.choose q3) : ℝ) ≤ (zmid r σ i l - row r / 2) := ((a qi1) :); have q7 : ((-(z - zmid r σ i l)) : ℝ) ≤ (|z - zmid r σ i l|) := ((And.left (And.right (And.right q6))) :);
                                          (lt_irrefl _ (by linear_combination h + q4 + q5 + q7 : (0 : ℝ) < 0) :)
                                        exact Classical.byContradiction q9) | (set_option backward.isDefEq.respectTransparency false in
                                                                               rename_i qi1
                                                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                               have q3 := @zsep_exists p r σ i s' t
                                                                               have q6 := @RankCircuits.Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (z - zmid r σ i l)
                                                                               have q9 := fun (q1 : ¬1 * (z - Exists.choose q3) + 2 ≤ 0 * (z - Exists.choose q3) + 2) =>
                                                                                 have q4 : ((0 * (z - Exists.choose q3) + 2) : ℝ) < (1 * (z - Exists.choose q3) + 2) := ((not_le.mp q1) :);
                                                                                 have q5 : ((zmid r σ i l + row r / 2) : ℝ) ≤ (Exists.choose q3) := ((b qi1) :); have q7 : ((z - zmid r σ i l) : ℝ) ≤ (|z - zmid r σ i l|) := ((And.left
                                                                                 (And.right q6)) :); (lt_irrefl _ (by linear_combination h + q4 + q5 + q7 : (0 : ℝ) < 0) :)
                                                                               exact Classical.byContradiction q9)

set_option maxHeartbeats 4000000 in
theorem yTone_gap (h : |y-r.ymid v| ≤ (1-p.e.margin)*r.span/2)
    (ne : ¬ (t < u ↔ t < v)) :
    r.yTone u t y + r.gap ≤ r.yTone v t y := by
  unfold yTone yn ysep gap
  by_cases p : t < v
  · have : ¬ t < u := by tauto
    rw [if_pos p, if_neg this]
    have e : r.ymid t + r.span ≤ r.ymid v := by
      rw [← r.field_div]
      exact knot_gap (by (set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1
                          let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                          let q3 := RankCircuits.Cash.Proof.pre (target r) 1 RankCircuits.Cash.Proof.eps
                          let q4 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3
                          have q5 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q4
                          let q7 := Stage.band qi1
                          let q8 := RankCircuits.Cash.Proof.pre (span r)⁻¹ 1 RankCircuits.Cash.Proof.eps
                          let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 1 (RankCircuits.Cash.Proof.pre (Rise.u r) 1 q8))
                          have q10 := RankCircuits.Cash.Proof.preL (Rise.u r) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q8)
                          have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q7 _ _ _ 1 q10) (@Eq.refl Bool true)
                          let q13 := RankCircuits.Cash.Proof.pre (Rise.u r) 1 RankCircuits.Cash.Proof.eps
                          have q14 := RankCircuits.Cash.Proof.preL q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q13)
                          have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                          let q17 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
                          let q18 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                          have q19 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q18
                          have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                          have q21 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.azl ℝ q2 q18)
                          have q22 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl
                          have q23 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                          have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q23 rfl
                          have q25 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                          have q26 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q22 q24 (RankCircuits.Cash.L.packD _ _ q25)
                          have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q17 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q29 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                          have q30 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q27 q28 q29
                          have q31 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                          have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q33 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q20 q32 q29
                          have q34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q23 rfl
                          have q36 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q35
                          have q37 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q36 q24
                          have q38 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 1 2) q37
                          have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                          have q40 := @RankCircuits.Cash.Proof.ajs ℝ q2 q18 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps)
                          have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q7) (RankCircuits.Cash.Proof.normNeg _ _ _ q38 q39) q40
                          have q42 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q41 (And.left (Stage.band_rule qi1))
                          have q43 := RankCircuits.Cash.L.negD _ _ 5 q33 (RankCircuits.Cash.L.packD _ _ q42)
                          have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                          have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q17) rfl
                          have q46 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q17)
                          have q47 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q44 q45 q46
                          have q48 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q31 q47 q43
                          have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q23 rfl
                          have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q17) rfl
                          have q51 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q18
                          have q52 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q49 q50 q51
                          have q53 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q22 q52 (RankCircuits.Cash.L.negD _ _ _ q30 q48)
                          have q54 := @RankCircuits.Cash.L.linkOne ℝ q2 RankCircuits.Cash.L.Rules.realLaw
                          have q55 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                          have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                            (⟨1, 0, 0⟩) rfl
                          have q57 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q54 q55 q22 q31 q44 q56
                          have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                            (⟨0, 1, 0⟩) rfl
                          let q59 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q18) 1 RankCircuits.Cash.Proof.eps)
                          have q60 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q58 (@RankCircuits.Cash.Proof.azl ℝ q2 q59)
                          have q61 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q59)
                          have q63 := fun (q16 : RankCircuits.Cash.L.D q18 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q19 q57 q21 q60 _ _ _ _ q16 q26 q53 q61 (@Eq.refl Bool true)
                          let q65 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                          have q66 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q65
                          have q67 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                          let q68 : ℝ := Nat.cast (Stage.e qi1).d
                          let q69 := 100 * q68
                          let q70 := q69⁻¹
                          let q71 := RankCircuits.Cash.Proof.pre q68 1 RankCircuits.Cash.Proof.eps
                          have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q71) rfl
                          have q73 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 100) (@RankCircuits.Cash.Proof.normAtom ℝ q2 q68) q72
                          have q74 := RankCircuits.Cash.Proof.invOther _ _ _ _ q73 q73 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q70)
                          have q75 := RankCircuits.Cash.L.linkGiven _ _ _ q74 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                          let q77 := RankCircuits.Cash.Proof.pre q70 1 RankCircuits.Cash.Proof.eps
                          let q78 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q77
                          have q79 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q69)
                          have q81 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q29
                          have q82 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q70) q81 (@RankCircuits.Cash.Proof.azr ℝ q2 q78)
                          have q87 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q71 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
                          have q88 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ q71)
                          have q89 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q73 q87) q88
                          have q91 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨100, 0, 0⟩) rfl
                          have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q71) rfl
                          have q93 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 200 RankCircuits.Cash.Proof.eps)
                          have q96 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q95
                          have q98 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 100 100 q23
                          have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 rfl
                          have q101 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 50 50 q23
                          have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
                          have q104 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 25 25 q23
                          have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
                          have q107 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 24 1 q23
                          have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q107 rfl
                          have q110 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 12 12 q23
                          have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q110 rfl
                          have q113 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 6 6 q23
                          have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
                          have q116 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 3 3 q23
                          have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q116 rfl
                          have q119 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 2 1 q23
                          have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 rfl
                          have q122 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 1 1 q23
                          have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q122 rfl
                          let q125 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 1 RankCircuits.Cash.Proof.eps)
                          have q126 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q125
                          let q128 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast qi1.n) 1 RankCircuits.Cash.Proof.eps
                          let q129 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q128
                          have q130 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q129
                          have q131 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨16, 0, 0⟩) rfl
                          have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q23 rfl
                          have q133 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩)
                            (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                          have q134 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl
                          have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q23 rfl
                          have q136 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩)
                            (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                          have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q23 rfl
                          have q138 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                            (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q139 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q55 q55 q31 q31 q137 q138
                          have q140 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q139 q139 q134 q134 q135 q136
                          have q141 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q140 q55 q131 q31 q132 q133
                          have q142 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨32, 0, 0⟩) rfl
                          have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q23 rfl
                          have q144 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩)
                            (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                          have q145 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q141 q141 q142 q142 q143 q144
                          have q146 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1024, 0, 0⟩) rfl
                          have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q23 rfl
                          have q148 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                          have q149 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q145 q145 q146 q146 q147 q148
                          have q150 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1048576, 0, 0⟩) rfl
                          have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q23 rfl
                          have q152 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                          have q153 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q149 q149 q150 q150 q151 q152
                          have q154 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                          have q155 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q129 (RankCircuits.Cash.Proof.leaf
                            ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q129 q154 (@RankCircuits.Cash.Proof.azl ℝ q2 q129)
                          have q156 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1099511627776, 0, 0⟩) rfl
                          have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q23 rfl
                          have q158 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q156 q157 (RankCircuits.Cash.L.packD _ _ q25)
                          have q159 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1099511627775⟩) rfl
                          have q160 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast qi1.n)
                          have q161 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2)
                          have q162 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q161 q137
                          have q163 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q162 q135
                          have q164 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q163 (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q132
                          have q165 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q164 q143
                          have q166 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q165 q147
                          have q167 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q166 q151
                          have q168 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                          have q169 := @RankCircuits.Cash.Proof.ajs ℝ q2 q129 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                          have q170 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q160 (RankCircuits.Cash.Proof.normNeg _ _ _ q167 q168) q169
                          have q171 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q170 (Stage.lower qi1)
                          have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q173 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q154 q172 q29
                          have q174 := RankCircuits.Cash.L.negD _ _ 5 q173 (RankCircuits.Cash.L.packD _ _ q171)
                          have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q23 rfl
                          have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q128) rfl
                          have q177 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q175 q176 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q178 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q159 q177 q174
                          have q179 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q128 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                          have q180 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q27 q179 q29
                          have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q23 rfl
                          have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q128) rfl
                          have q183 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q129
                          have q184 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q181 q182 q183
                          have q185 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q156 q184 (RankCircuits.Cash.L.negD _ _ _ q180 q178)
                          have q186 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                          let q187 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q129) 1 RankCircuits.Cash.Proof.eps
                          let q188 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q187
                          have q189 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q186 (@RankCircuits.Cash.Proof.azr ℝ q2 q188)
                          have q190 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q188 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                          have q192 := fun (q127 : RankCircuits.Cash.L.D q129 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q130 q153 q155 q189 _ _ _ _ q127 q158 q185 q190 (@Eq.refl Bool true)
                          have q193 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Stage.N qi1)
                          have q194 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Stage.N qi1) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q195 := @RankCircuits.Cash.Proof.aj ℝ q2 q129 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 1 RankCircuits.Cash.Proof.eps))
                          have q196 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q160 (RankCircuits.Cash.Proof.normNeg _ _ _ q193 q194) q195
                          have q197 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q196 (Stage.cast_N qi1)
                          have q198 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Stage.N qi1) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q199 := @RankCircuits.Cash.Proof.left1 ℝ _ q129 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 1 RankCircuits.Cash.Proof.eps)) q125 RankCircuits.Cash.Proof.z q129 q198
                            (@RankCircuits.Cash.Proof.azr ℝ q2 q129)
                          let q200 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q125) 1 RankCircuits.Cash.Proof.eps
                          have q201 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q200 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q202 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q201 (@RankCircuits.Cash.Proof.azl ℝ q2 q188)
                          have q203 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q200 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q204 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q187 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q205 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q200) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q187) (RankCircuits.Cash.Proof.leaf
                            ⟨0, 1, 0⟩ q200) q188 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q203 q204 q29
                          have q206 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q200) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q187))
                          have q208 := fun (q124 : RankCircuits.Cash.L.D q125 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q130 q126 q199 q202 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q192) q124
                            (RankCircuits.Cash.L.packD _ _ q197) (RankCircuits.Cash.L.negD _ _ _ q205 q206) (@Eq.refl Bool true)
                          have q210 := fun (q121 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 2 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q123 _ _ _ (RankCircuits.Cash.L.refute _ _ q208) (RankCircuits.Cash.L.refute _ _ q208) q121 rfl
                          have q212 := fun (q118 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 3 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q120 _ _ _ (RankCircuits.Cash.L.refute _ _ q210) (RankCircuits.Cash.L.refute _ _ q208) q118 rfl
                          have q214 := fun (q115 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 6 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q117 _ _ _ (RankCircuits.Cash.L.refute _ _ q212) (RankCircuits.Cash.L.refute _ _ q212) q115 rfl
                          have q216 := fun (q112 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 12 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q114 _ _ _ (RankCircuits.Cash.L.refute _ _ q214) (RankCircuits.Cash.L.refute _ _ q214) q112 rfl
                          have q218 := fun (q109 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 24 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q111 _ _ _ (RankCircuits.Cash.L.refute _ _ q216) (RankCircuits.Cash.L.refute _ _ q216) q109 rfl
                          have q220 := fun (q106 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 25 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q108 _ _ _ (RankCircuits.Cash.L.refute _ _ q218) (RankCircuits.Cash.L.refute _ _ q208) q106 rfl
                          have q222 := fun (q103 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 50 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q105 _ _ _ (RankCircuits.Cash.L.refute _ _ q220) (RankCircuits.Cash.L.refute _ _ q220) q103 rfl
                          have q224 := fun (q100 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 100 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q102 _ _ _ (RankCircuits.Cash.L.refute _ _ q222) (RankCircuits.Cash.L.refute _ _ q222) q100 rfl
                          have q226 := fun (q97 : RankCircuits.Cash.L.D q95 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q99 _ _ _ (RankCircuits.Cash.L.refute _ _ q224) (RankCircuits.Cash.L.refute _ _ q224) q97 rfl
                          have q227 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q193) q123
                          have q228 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q227 q193 q120
                          have q229 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q228 q117
                          have q230 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q229 q114
                          have q231 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q230 q111
                          have q232 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q231 q193 q108
                          have q233 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q232 q105
                          have q234 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q233 q102
                          have q235 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q234 q99
                          have q236 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q235 (@RankCircuits.Cash.Proof.normNeg ℝ _ q68 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q68) q93) (@RankCircuits.Cash.Proof.aj ℝ _ q95 _)
                          have q237 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q236 (Stage.cast_d qi1)
                          have q238 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Real.log q68)
                          have q239 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q68) q238
                          have q240 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q241 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q240 (@RankCircuits.Cash.Proof.azr ℝ q2 q95)
                          let q242 := RankCircuits.Cash.Proof.pre (Real.log q68) 1 RankCircuits.Cash.Proof.eps
                          have q243 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q242 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q244 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q95) 1 RankCircuits.Cash.Proof.eps
                          have q245 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q244)
                          have q246 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q243 q245
                          have q247 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q242 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q248 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q244 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q249 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q242) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q244) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q242) (RankCircuits.Cash.Proof.leaf
                            ⟨1, 0, 0⟩ q244) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q247 q248 q29
                          have q250 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q242) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q244))
                          have q252 := fun (q94 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71) 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q96 q239 q241 q246 _ _ 4 7
                            (RankCircuits.Cash.L.refute _ _ q226) q94 (RankCircuits.Cash.L.packD _ _ q237) (RankCircuits.Cash.L.negD _ _ _ q249 q250) (@Eq.refl Bool true)
                          have q253 := RankCircuits.Cash.L.negD _ _ _ q93 (RankCircuits.Cash.L.refute _ _ q252)
                          have q254 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q91 q92 q253
                          have q256 := fun (q86 : q69 ≤ 0) => have q90 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q89 q86 :); have q255 := (RankCircuits.Cash.L.intersect _ 5 _
                            (RankCircuits.Cash.L.packD _ _ q90) q254 :); (RankCircuits.Cash.L.botD _ q255 :)
                          have q257 := fun (q76 : RankCircuits.Cash.L.D q78 6) => have q85 := (fun (q80 : 0 < q70) => have q83 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q82 q80 :);
                            have q84 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q83) q76 :); (RankCircuits.Cash.L.botD _ q84 :) :); (Or.elim (And.left (And.right q79)) q85 q256 :)
                          have q258 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Rise.u r)
                          have q259 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q77) (@Eq.refl Bool true)
                          have q260 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q70 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q78 q78 (@RankCircuits.Cash.Proof.normOne ℝ q2)
                            (@RankCircuits.Cash.Proof.normAtom ℝ q2 q70) q259
                          have q261 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 1 q69) q260
                          have q262 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q263 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q69) q78 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q77) q261 q262
                          have q264 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q258 q263 (@RankCircuits.Cash.Proof.ajs ℝ _ q65 _)
                          have q265 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q264 (And.left (@u_rule qi1 r))
                          have q266 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q267 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q268 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q77) q65 q78 (RankCircuits.Cash.Proof.leaf
                            ⟨0, 1, 0⟩ q13) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q266 q267 q29
                          have q269 := RankCircuits.Cash.L.negD _ _ 5 q268 (RankCircuits.Cash.L.packD _ _ q265)
                          have q270 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q271 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q262 q270 q29
                          have q272 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q266 (@RankCircuits.Cash.Proof.azl ℝ q2 q65)
                          let q273 := RankCircuits.Cash.Proof.pre (Real.log q69⁻¹) 1 RankCircuits.Cash.Proof.eps
                          have q274 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q273 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q275 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q65) 1 RankCircuits.Cash.Proof.eps)
                          have q276 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q274 (@RankCircuits.Cash.Proof.azr ℝ q2 q275)
                          have q277 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q275 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q273))
                          have q279 := fun (q64 : RankCircuits.Cash.L.D q65 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q66 q75 q272 q276 _ _ 5 _ q64 (RankCircuits.Cash.L.refute _ _ q257)
                            (RankCircuits.Cash.L.negD _ _ 6 q271 q269) q277 (@Eq.refl Bool true)
                          have q281 := fun (q12 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 1 q13)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q15 _ _ _
                            (RankCircuits.Cash.L.refute _ _ q63) (RankCircuits.Cash.L.refute _ _ q279) q12 rfl
                          have q283 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 (span r))
                          let q289 := RankCircuits.Cash.Proof.pre (span r) 1 RankCircuits.Cash.Proof.eps
                          have q290 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q289 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q291 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (span r)) q290
                          have q292 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q289)
                          have q293 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q291 q292
                          let q296 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q289
                          let q298 := RankCircuits.Cash.Proof.pre (side r) 1 RankCircuits.Cash.Proof.eps
                          let q299 := RankCircuits.Cash.Proof.pre (Rise.t r) 1 q298
                          let q300 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q299
                          have q301 := RankCircuits.Cash.Proof.preL (Rise.t r) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q298)
                          have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q301 rfl
                          let q304 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Rise.t r) 1 RankCircuits.Cash.Proof.eps)
                          have q305 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q304
                          have q306 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q304 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q263
                            (@RankCircuits.Cash.Proof.ajs ℝ _ q304 _)) (And.left (@t_rule qi1 r))
                          have q307 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Rise.t r) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q308 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q266 q307 q29
                          have q309 := RankCircuits.Cash.L.negD _ _ 5 q308 (RankCircuits.Cash.L.packD _ _ q306)
                          have q310 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Rise.t r) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q311 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q262 q310 q29
                          have q313 := fun (q303 : RankCircuits.Cash.L.D q304 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q305 q75 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q304 q78 _ q304 q266
                            (@RankCircuits.Cash.Proof.azl ℝ _ q304)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q274 (@RankCircuits.Cash.Proof.azr ℝ _ _)) _ _ 5 _ q303 (RankCircuits.Cash.L.refute _ _ q257)
                            (RankCircuits.Cash.L.negD _ _ 6 q311 q309) (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                          let q315 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q298
                          have q316 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q315
                          let q318 := 1 + Rise.t r
                          let q319 := q318⁻¹
                          let q320 := RankCircuits.Cash.Proof.pre q319 1 RankCircuits.Cash.Proof.eps
                          let q321 := RankCircuits.Cash.Proof.pre (row r) 1 q320
                          let q322 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q321
                          have q323 := @RankCircuits.Cash.Proof.preL ℝ _ (row r) RankCircuits.Cash.Proof.eps q320 q320 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q320)
                          have q324 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q323 (@Eq.refl Bool true)
                          let q326 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (row r) 1 RankCircuits.Cash.Proof.eps)
                          have q327 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q326
                          let q329 : ℝ := Nat.cast (Stage.K qi1)
                          let q330 := q329⁻¹
                          let q331 := RankCircuits.Cash.Proof.pre q330 1 RankCircuits.Cash.Proof.eps
                          let q332 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (zone r) 1 q331)
                          let q334 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (zone r) 1 RankCircuits.Cash.Proof.eps)
                          have q335 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q334
                          let q337 := RankCircuits.Cash.Proof.pre (Rise.h r) 1 RankCircuits.Cash.Proof.eps
                          let q338 := RankCircuits.Cash.Proof.pre q7 1 q337
                          let q339 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q338
                          have q340 := RankCircuits.Cash.Proof.preL q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q337)
                          have q341 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q340 rfl
                          let q343 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q337
                          have q344 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q343
                          have q345 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.azl ℝ q2 q343)
                          have q346 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q337 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q347 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q27 q346 q29
                          have q348 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q337 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q349 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q20 q348 q29
                          have q350 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q343 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                            (RankCircuits.Cash.Proof.normNeg _ _ _ q38 q39) (@RankCircuits.Cash.Proof.ajs ℝ _ q343 _)) (And.left (@h_rule qi1 r))
                          have q351 := RankCircuits.Cash.L.negD _ _ 5 q349 (RankCircuits.Cash.L.packD _ _ q350)
                          have q352 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q337) rfl
                          have q353 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q337)
                          have q354 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q44 q352 q353
                          have q355 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q31 q354 q351
                          have q356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q337) rfl
                          have q357 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q343
                          have q358 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q49 q356 q357
                          have q359 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q22 q358 (RankCircuits.Cash.L.negD _ _ _ q347 q355)
                          have q361 := fun (q342 : RankCircuits.Cash.L.D q343 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q344 q57 q345 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q58
                            (@RankCircuits.Cash.Proof.azr ℝ _ _)) _ _ _ _ q342 q26 q359 (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                          have q363 := fun (q336 : RankCircuits.Cash.L.D q339 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q341 _ _ _ (RankCircuits.Cash.L.refute _ _ q63) (RankCircuits.Cash.L.refute _ _ q361) q336 rfl
                          have q364 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Rise.h r)
                          have q365 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q7) q364 q341
                          have q366 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (zone r) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q367 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (zone r)) q366
                          have q368 := @RankCircuits.Cash.Proof.ajs ℝ q2 q339 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (zone r) 1 RankCircuits.Cash.Proof.eps))
                          have q369 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q365 q367 q368
                          have q370 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q369 (@zone_eq qi1 r)
                          have q371 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (zone r) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q372 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q338 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q373 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q371 q372 q29
                          have q374 := RankCircuits.Cash.L.negD _ _ 4 q373 (RankCircuits.Cash.L.packD _ _ q370)
                          have q375 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q338 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q376 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q366 q375 q29
                          have q377 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q339
                          have q378 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (zone r) 1 RankCircuits.Cash.Proof.eps)) q339 q334 RankCircuits.Cash.Proof.z q339 q371
                            (@RankCircuits.Cash.Proof.azl ℝ q2 q339)
                          let q379 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q334) 1 RankCircuits.Cash.Proof.eps
                          have q380 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q379 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q381 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q339) 1 RankCircuits.Cash.Proof.eps)
                          have q382 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q380 (@RankCircuits.Cash.Proof.azr ℝ q2 q381)
                          have q383 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q381 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q379))
                          have q385 := fun (q333 : RankCircuits.Cash.L.D q334 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q377 q335 q378 q382 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q363) q333
                            (RankCircuits.Cash.L.negD _ _ 4 q376 q374) q383 (@Eq.refl Bool true)
                          have q387 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q329)
                          let q393 := RankCircuits.Cash.Proof.pre q329 1 RankCircuits.Cash.Proof.eps
                          have q394 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q393 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q395 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q329) q394
                          have q396 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q393)
                          have q397 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q395 q396
                          let q401 : ℝ := Nat.cast (Stage.A qi1)
                          let q402 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 500 RankCircuits.Cash.Proof.eps)
                          have q403 := RankCircuits.Cash.Proof.preB q401 _ _ _ 250 250 q23
                          have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q403 rfl
                          have q406 := RankCircuits.Cash.Proof.preB q401 _ _ _ 125 125 q23
                          have q407 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q406 rfl
                          have q409 := RankCircuits.Cash.Proof.preB q401 _ _ _ 124 1 q23
                          have q410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q409 rfl
                          have q412 := RankCircuits.Cash.Proof.preB q401 _ _ _ 62 62 q23
                          have q413 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q412 rfl
                          have q415 := RankCircuits.Cash.Proof.preB q401 _ _ _ 31 31 q23
                          have q416 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q415 rfl
                          have q418 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q401 _ _ _ 30 1 q23) rfl
                          have q420 := RankCircuits.Cash.Proof.preB q401 _ _ _ 15 15 q23
                          have q421 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q420 rfl
                          have q423 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q401 _ _ _ 14 1 q23) rfl
                          have q425 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q401 _ _ _ 7 7 q23) rfl
                          have q427 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q401 _ _ _ 6 1 q23) rfl
                          have q429 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q401 _ _ _ 3 3 q23) rfl
                          have q431 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q401 _ _ _ 2 1 q23) rfl
                          have q433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q401 _ _ _ 1 1 q23) rfl
                          let q435 := RankCircuits.Cash.Proof.pre q401 1 RankCircuits.Cash.Proof.eps
                          let q436 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q435
                          let q437 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 500 RankCircuits.Cash.Proof.eps)
                          have q438 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q437
                          have q439 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q436
                          have q441 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 250 250 q23
                          have q442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q441 rfl
                          have q444 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 125 125 q23
                          have q445 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q444 rfl
                          have q447 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 124 1 q23
                          have q448 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q447 rfl
                          have q450 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 62 62 q23
                          have q451 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q450 rfl
                          have q453 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 31 31 q23
                          have q454 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q453 rfl
                          have q456 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 30 1 q23
                          have q457 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q456 rfl
                          have q459 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 15 15 q23
                          have q460 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q459 rfl
                          have q462 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 14 1 q23
                          have q463 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q462 rfl
                          have q465 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 7 7 q23
                          have q466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q465 rfl
                          have q468 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 6 1 q23
                          have q469 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q468 rfl
                          have q471 := fun (q467 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 7 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q469 _ _ _ (RankCircuits.Cash.L.refute _ _ q214) (RankCircuits.Cash.L.refute _ _ q208) q467 rfl
                          have q473 := fun (q464 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 14 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q466 _ _ _ (RankCircuits.Cash.L.refute _ _ q471) (RankCircuits.Cash.L.refute _ _ q471) q464 rfl
                          have q475 := fun (q461 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 15 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q463 _ _ _ (RankCircuits.Cash.L.refute _ _ q473) (RankCircuits.Cash.L.refute _ _ q208) q461 rfl
                          have q477 := fun (q458 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 30 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q460 _ _ _ (RankCircuits.Cash.L.refute _ _ q475) (RankCircuits.Cash.L.refute _ _ q475) q458 rfl
                          have q479 := fun (q455 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 31 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q457 _ _ _ (RankCircuits.Cash.L.refute _ _ q477) (RankCircuits.Cash.L.refute _ _ q208) q455 rfl
                          have q481 := fun (q452 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 62 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q454 _ _ _ (RankCircuits.Cash.L.refute _ _ q479) (RankCircuits.Cash.L.refute _ _ q479) q452 rfl
                          have q483 := fun (q449 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 124 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q451 _ _ _ (RankCircuits.Cash.L.refute _ _ q481) (RankCircuits.Cash.L.refute _ _ q481) q449 rfl
                          have q485 := fun (q446 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 125 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q448 _ _ _ (RankCircuits.Cash.L.refute _ _ q483) (RankCircuits.Cash.L.refute _ _ q208) q446 rfl
                          have q487 := fun (q443 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 250 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q445 _ _ _ (RankCircuits.Cash.L.refute _ _ q485) (RankCircuits.Cash.L.refute _ _ q485) q443 rfl
                          have q489 := fun (q440 : RankCircuits.Cash.L.D q437 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q442 _ _ _ (RankCircuits.Cash.L.refute _ _ q487) (RankCircuits.Cash.L.refute _ _ q487) q440 rfl
                          have q490 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q229 q193 q469
                          have q491 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q490 q466
                          have q492 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q491 q193 q463
                          have q493 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q492 q460
                          have q494 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q493 q193 q457
                          have q495 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q494 q454
                          have q496 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q495 q451
                          have q497 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q496 q193 q448
                          have q498 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q497 q445
                          have q499 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q498 q442
                          have q500 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q435 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q501 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q401) q500
                          have q502 := @RankCircuits.Cash.Proof.aj ℝ q2 q437 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q435)
                          have q503 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q499 q501 q502
                          have q504 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q503 (Stage.cast_A qi1)
                          have q505 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q435 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q506 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q505 (@RankCircuits.Cash.Proof.azr ℝ q2 q437)
                          let q507 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q436) 1 RankCircuits.Cash.Proof.eps
                          have q508 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q507 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q509 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q437) 1 RankCircuits.Cash.Proof.eps)
                          have q510 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q508 (@RankCircuits.Cash.Proof.azr ℝ q2 q509)
                          have q511 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q509 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q507))
                          have q513 := fun (q434 : RankCircuits.Cash.L.D q436 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q438 q439 q506 q510 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q489) q434
                            (RankCircuits.Cash.L.packD _ _ q504) q511 (@Eq.refl Bool true)
                          have q515 := fun (q432 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q433 _ _ _
                            (RankCircuits.Cash.L.refute _ _ q513) (RankCircuits.Cash.L.refute _ _ q513) q432 rfl
                          have q517 := fun (q430 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 3 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q431 _ _ _
                            (RankCircuits.Cash.L.refute _ _ q515) (RankCircuits.Cash.L.refute _ _ q513) q430 rfl
                          have q519 := fun (q428 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 6 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q429 _ _ _
                            (RankCircuits.Cash.L.refute _ _ q517) (RankCircuits.Cash.L.refute _ _ q517) q428 rfl
                          have q521 := fun (q426 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 7 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q427 _ _ _
                            (RankCircuits.Cash.L.refute _ _ q519) (RankCircuits.Cash.L.refute _ _ q513) q426 rfl
                          have q523 := fun (q424 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 14 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q425 _ _ _
                            (RankCircuits.Cash.L.refute _ _ q521) (RankCircuits.Cash.L.refute _ _ q521) q424 rfl
                          have q525 := fun (q422 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 15 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q423 _ _ _
                            (RankCircuits.Cash.L.refute _ _ q523) (RankCircuits.Cash.L.refute _ _ q513) q422 rfl
                          have q527 := fun (q419 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 30 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q421 _ _ _
                            (RankCircuits.Cash.L.refute _ _ q525) (RankCircuits.Cash.L.refute _ _ q525) q419 rfl
                          have q529 := fun (q417 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 31 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q418 _ _ _
                            (RankCircuits.Cash.L.refute _ _ q527) (RankCircuits.Cash.L.refute _ _ q513) q417 rfl
                          have q531 := fun (q414 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 62 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q416 _ _ _
                            (RankCircuits.Cash.L.refute _ _ q529) (RankCircuits.Cash.L.refute _ _ q529) q414 rfl
                          have q533 := fun (q411 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 124 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q413 _ _ _
                            (RankCircuits.Cash.L.refute _ _ q531) (RankCircuits.Cash.L.refute _ _ q531) q411 rfl
                          have q535 := fun (q408 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 125 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q410 _ _ _
                            (RankCircuits.Cash.L.refute _ _ q533) (RankCircuits.Cash.L.refute _ _ q513) q408 rfl
                          have q537 := fun (q405 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 250 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q407 _ _ _
                            (RankCircuits.Cash.L.refute _ _ q535) (RankCircuits.Cash.L.refute _ _ q535) q405 rfl
                          have q539 := fun (q400 : RankCircuits.Cash.L.D q402 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q404 _ _ _ (RankCircuits.Cash.L.refute _ _ q537) (RankCircuits.Cash.L.refute _ _ q537) q400 rfl
                          have q540 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q401 2 _ q436 _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q401 1 q436 _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q401 q436
                            (@RankCircuits.Cash.Proof.normAtom ℝ q2 q401)) q433) (@RankCircuits.Cash.Proof.normAtom ℝ q2 q401) q431) q429
                          have q541 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q540 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q401) q427
                          have q542 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q541 q425
                          have q543 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q542 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q401) q423
                          have q544 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q543 q421
                          have q545 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q544 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q401) q418
                          have q546 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q545 q416
                          have q547 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q546 q413
                          have q548 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q547 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q401) q410
                          have q549 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q548 q407
                          have q550 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q549 q404
                          have q551 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q550 q395 (@RankCircuits.Cash.Proof.aj ℝ _ q402 _)
                          have q552 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q551 (Stage.cast_K qi1)
                          have q553 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q402
                          have q554 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Real.log q329)
                          have q555 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q329) q554
                          have q556 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q393 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q557 := @RankCircuits.Cash.Proof.left1 ℝ _ q402 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q393) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q393) RankCircuits.Cash.Proof.z q402 q556
                            (@RankCircuits.Cash.Proof.azr ℝ q2 q402)
                          have q558 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log q329) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q559 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q402) 1 RankCircuits.Cash.Proof.eps)
                          have q560 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q558 (@RankCircuits.Cash.Proof.azr ℝ q2 q559)
                          have q561 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q559 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log q329) 1 RankCircuits.Cash.Proof.eps)))
                          have q563 := fun (q399 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q393) 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q553 q555 q557 q560 _ _ 4 _
                            (RankCircuits.Cash.L.refute _ _ q539) q399 (RankCircuits.Cash.L.packD _ _ q552) q561 (@Eq.refl Bool true)
                          have q564 := RankCircuits.Cash.L.negD _ _ _ q394 (RankCircuits.Cash.L.refute _ _ q563)
                          have q566 := fun (q392 : q329 ≤ 0) => have q398 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q397 q392 :); have q565 := (RankCircuits.Cash.L.intersect _ 5 2
                            (RankCircuits.Cash.L.packD _ _ q398) q564 :); (RankCircuits.Cash.L.botD _ q565 :)
                          have q567 := fun (q386 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q331) 6) => have q391 := (fun (q388 : 0 < q330) =>
                            have q389 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q330 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q330) q81
                            (@RankCircuits.Cash.Proof.azr ℝ _ _)) q388 :); have q390 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q389) q386 :); (RankCircuits.Cash.L.botD _ q390 :) :);
                            (Or.elim (And.left (And.right q387)) q391 q566 :)
                          have q568 := RankCircuits.Cash.Proof.preL (zone r) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q331)
                          have q569 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q568 rfl
                          have q571 := fun (q328 : RankCircuits.Cash.L.D q332 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q569 _ _ _ (RankCircuits.Cash.L.refute _ _ q385) (RankCircuits.Cash.L.refute _ _ q567) q328 (@Eq.refl Bool true)
                          have q572 := @RankCircuits.Cash.Rules.div_rule ℝ q2 (zone r) q329
                          have q573 := Eq.trans q572 (@RankCircuits.Cash.Proof.normMul ℝ _ _ q330 q334 _ q332 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (zone r)) (@RankCircuits.Cash.Proof.normAtom ℝ _ q330) q569)
                          have q574 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (row r) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q575 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (row r)) q574
                          have q576 := @RankCircuits.Cash.Proof.aj ℝ q2 q332 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (row r) 1 RankCircuits.Cash.Proof.eps))
                          have q577 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q573 q575 q576
                          have q578 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q577 (@row_eq qi1 r)
                          have q579 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q332
                          have q580 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (row r) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q581 := @RankCircuits.Cash.Proof.left1 ℝ _ q332 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (row r) 1 RankCircuits.Cash.Proof.eps)) q326 RankCircuits.Cash.Proof.z q332 q580
                            (@RankCircuits.Cash.Proof.azr ℝ q2 q332)
                          let q582 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q326) 1 RankCircuits.Cash.Proof.eps
                          have q583 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q582 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q584 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q332) 1 RankCircuits.Cash.Proof.eps)
                          have q585 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q583 (@RankCircuits.Cash.Proof.azr ℝ q2 q584)
                          have q586 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q584 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q582))
                          have q588 := fun (q325 : RankCircuits.Cash.L.D q326 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q579 q327 q581 q585 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q571) q325
                            (RankCircuits.Cash.L.packD _ _ q578) q586 (@Eq.refl Bool true)
                          have q590 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q318)
                          have q596 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ q318 _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ q304 _
                            (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q304)) (@RankCircuits.Cash.Proof.both ℝ _ _ q304 _ _ _ _ _ q27 q307 q29))
                            (@RankCircuits.Cash.Proof.azl ℝ _ _)
                          have q598 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q27 q307 q29
                          have q600 := @RankCircuits.Cash.Proof.ajs ℝ q2 q304 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                          have q603 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q69)
                          have q609 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 ((Stage.e qi1).d)
                          have q610 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q68 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q68) q81
                            (@RankCircuits.Cash.Proof.azr ℝ _ _)) q609
                          have q611 := RankCircuits.Cash.L.negD _ _ 5 q93 (RankCircuits.Cash.L.packD _ _ q610)
                          have q612 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q91 q92 q611
                          have q615 := fun (q608 : q69 < 0) => have q613 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q89 q608 :); have q614 := (RankCircuits.Cash.L.intersect _ 1 _
                            (RankCircuits.Cash.L.packD _ _ q613) q612 :); (RankCircuits.Cash.L.botD _ q614 :)
                          have q616 := fun (q602 : RankCircuits.Cash.L.D q78 2) => have q607 := (fun (q604 : 0 ≤ q70) => have q605 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q82 q604 :);
                            have q606 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q605) q602 :); (RankCircuits.Cash.L.botD _ q606 :) :); (Or.elim q603 q607 q615 :)
                          have q618 := fun (q601 : RankCircuits.Cash.L.D q304 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q305 q75 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q304 q78 _ q304 q266
                            (@RankCircuits.Cash.Proof.azl ℝ _ q304)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q274 (@RankCircuits.Cash.Proof.azr ℝ _ _)) _ _ 5 _ q601 (RankCircuits.Cash.L.refute _ _ q616)
                            (RankCircuits.Cash.L.negD _ _ 6 q311 q309) (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                          have q620 := fun (q599 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q304) 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _
                            (@RankCircuits.Cash.L.linkGiven ℝ _ _ q318 _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ q304 _ (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                            (@RankCircuits.Cash.Proof.aj ℝ _ _ q304)) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q54 q600 (@RankCircuits.Cash.Proof.azr ℝ _ _) _ 1 _ _ q599 (RankCircuits.Cash.L.packD _ _ q25)
                            (RankCircuits.Cash.L.refute _ _ q618) (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                          have q621 := RankCircuits.Cash.L.negD _ _ _ q598 (RankCircuits.Cash.L.refute _ _ q620)
                          have q623 := fun (q595 : q318 ≤ 0) => have q597 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q596 q595 :); have q622 := (RankCircuits.Cash.L.intersect _ 5 2
                            (RankCircuits.Cash.L.packD _ _ q597) q621 :); (RankCircuits.Cash.L.botD _ q622 :)
                          have q624 := fun (q589 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q320) 6) => have q594 := (fun (q591 : 0 < q319) =>
                            have q592 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q319 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q319) q81
                            (@RankCircuits.Cash.Proof.azr ℝ _ _)) q591 :); have q593 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q592) q589 :); (RankCircuits.Cash.L.botD _ q593 :) :);
                            (Or.elim (And.left (And.right q590)) q594 q623 :)
                          have q626 := fun (q317 : RankCircuits.Cash.L.D q322 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q324 _ _ _ (RankCircuits.Cash.L.refute _ _ q588) (RankCircuits.Cash.L.refute _ _ q624) q317 (@Eq.refl Bool true)
                          have q627 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q298 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q628 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (side r)) q627
                          have q629 := @RankCircuits.Cash.Proof.ajs ℝ q2 q322 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q298)
                          have q630 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ q322 (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q318) (@RankCircuits.Cash.Proof.normMul ℝ _ _ q319 q326 _ q322
                            (@RankCircuits.Cash.Proof.normAtom ℝ q2 (row r)) (@RankCircuits.Cash.Proof.normAtom ℝ _ q319) q324)) q628 q629
                          have q631 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q630 (@side_eq qi1 r)
                          have q632 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q298 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q633 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q321 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q634 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q298) q322 q315 (RankCircuits.Cash.Proof.leaf
                            ⟨0, 1, 0⟩ q321) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q632 q633 q29
                          have q635 := RankCircuits.Cash.L.negD _ _ 4 q634 (RankCircuits.Cash.L.packD _ _ q631)
                          have q636 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q321 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q637 := @RankCircuits.Cash.Proof.both ℝ _ q315 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q321) (RankCircuits.Cash.Proof.leaf
                            ⟨0, 1, 0⟩ q298) q322 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q627 q636 q29
                          have q638 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q322
                          have q639 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q298) q322 q315 RankCircuits.Cash.Proof.z q322 q632 (@RankCircuits.Cash.Proof.azl ℝ q2 q322)
                          let q640 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q315) 1 RankCircuits.Cash.Proof.eps
                          have q641 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q640 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q642 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q322) 1 RankCircuits.Cash.Proof.eps)
                          have q643 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q641 (@RankCircuits.Cash.Proof.azr ℝ q2 q642)
                          have q644 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q642 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q640))
                          have q646 := fun (q314 : RankCircuits.Cash.L.D q315 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q638 q316 q639 q643 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q626) q314
                            (RankCircuits.Cash.L.negD _ _ 4 q637 q635) q644 (@Eq.refl Bool true)
                          have q648 := fun (q297 : RankCircuits.Cash.L.D q300 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q302 _ _ _ (RankCircuits.Cash.L.refute _ _ q313) (RankCircuits.Cash.L.refute _ _ q646) q297 rfl
                          have q649 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q300 _ _ (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ q304 q315 q300
                            (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ q2 (side r)) q302) q291 (@RankCircuits.Cash.Proof.ajs ℝ _ q300 _)) (@span_eq qi1 r)
                          have q650 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q289 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q651 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q299 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q652 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q650 q651 q29
                          have q653 := RankCircuits.Cash.L.negD _ _ 4 q652 (RankCircuits.Cash.L.packD _ _ q649)
                          have q654 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q299 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q655 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q290 q654 q29
                          have q656 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q300
                          have q657 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Real.log (span r))
                          have q658 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (span r)) q657
                          have q659 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q289) q300 q296 RankCircuits.Cash.Proof.z q300 q650 (@RankCircuits.Cash.Proof.azl ℝ q2 q300)
                          have q660 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log (span r)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q661 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q300) 1 RankCircuits.Cash.Proof.eps)
                          have q662 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q660 (@RankCircuits.Cash.Proof.azr ℝ q2 q661)
                          have q663 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q661 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log (span r)) 1 RankCircuits.Cash.Proof.eps)))
                          have q665 := fun (q295 : RankCircuits.Cash.L.D q296 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q656 q658 q659 q662 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q648) q295
                            (RankCircuits.Cash.L.negD _ _ 4 q655 q653) q663 (@Eq.refl Bool true)
                          have q666 := RankCircuits.Cash.L.negD _ _ _ q290 (RankCircuits.Cash.L.refute _ _ q665)
                          have q668 := fun (q288 : span r ≤ 0) => have q294 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q293 q288 :); have q667 := (RankCircuits.Cash.L.intersect _ 5 2
                            (RankCircuits.Cash.L.packD _ _ q294) q666 :); (RankCircuits.Cash.L.botD _ q667 :)
                          have q669 := fun (q282 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8) 6) => have q287 := (fun (q284 : 0 < (span r)⁻¹) =>
                            have q285 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q81
                            (@RankCircuits.Cash.Proof.azr ℝ _ _)) q284 :); have q286 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q285) q282 :); (RankCircuits.Cash.L.botD _ q286 :) :);
                            (Or.elim (And.left (And.right q283)) q287 q668 :)
                          have q671 := fun (q6 : RankCircuits.Cash.L.D q9 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q11 _ _ _ (RankCircuits.Cash.L.refute _ _ q281) (RankCircuits.Cash.L.refute _ _ q669) q6 rfl
                          let q673 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q3
                          have q674 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q673
                          have q675 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q3) rfl
                          let q678 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (T r)) 1 RankCircuits.Cash.Proof.eps
                          let q679 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q678
                          let q681 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (T r)) 1 q289)
                          have q682 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (T r))
                          have q683 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q682 q81 (@RankCircuits.Cash.Proof.azr ℝ q2 q679)
                          have q684 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q683 (@RankCircuits.Cash.Rules.natNonneg ℝ q2 (T r))
                          have q685 := @RankCircuits.Cash.L.packD ℝ _ q679 RankCircuits.Cash.Proof.Kind.ge q684
                          have q688 := @RankCircuits.Cash.Proof.normAtom ℝ q2 ((span r)⁻¹)
                          have q689 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q690 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                          have q691 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q688 q689) q690
                          have q695 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q9
                          have q696 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q697 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q696 (@RankCircuits.Cash.Proof.azr ℝ q2 q9)
                          have q699 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q679
                          have q700 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (target r)
                          have q701 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q678 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q702 := @RankCircuits.Cash.Proof.ajs ℝ q2 q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q678)
                          have q703 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q700 (RankCircuits.Cash.Proof.normNeg _ _ _ q682 q701) q702
                          have q704 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q703 (And.right (@T_rule qi1 r))
                          have q705 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q678 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q706 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q707 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q705 q706 q29
                          have q708 := RankCircuits.Cash.L.negD _ _ 5 q707 (RankCircuits.Cash.L.packD _ _ q704)
                          have q709 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q701 q696 q29
                          have q710 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q705 (@RankCircuits.Cash.Proof.azl ℝ q2 q4)
                          let q711 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q679) 1 RankCircuits.Cash.Proof.eps
                          have q712 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q711 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q713 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4) 1 RankCircuits.Cash.Proof.eps
                          have q714 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q713)
                          have q715 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q712 q714
                          have q716 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q711 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q717 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q713 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q718 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q711
                          let q719 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q713
                          have q720 := @RankCircuits.Cash.Proof.both ℝ _ q718 q719 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q711) (RankCircuits.Cash.Proof.leaf
                            ⟨1, 0, 0⟩ q713) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q716 q717 q29
                          have q721 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q718 q719)
                          have q723 := fun (q698 : RankCircuits.Cash.L.D q4 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q5 q699 q710 q715 _ 5 5 7 q698 q685 (RankCircuits.Cash.L.negD _ _ 6 q709 q708)
                            (RankCircuits.Cash.L.negD _ _ _ q720 q721) (@Eq.refl Bool true)
                          have q724 := @RankCircuits.Cash.Proof.aj ℝ q2 q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                          have q725 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ q9 (@RankCircuits.Cash.Rules.div_rule ℝ _ _ _) (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ _ _ q9
                            (@RankCircuits.Cash.Proof.normMul ℝ _ q7 _ q18 q65 _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q7) q258 q15) q688 q11)) (RankCircuits.Cash.Proof.normNeg _ _ _ q700 q706) q724
                          have q726 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q725 (@target_eq qi1 r)
                          let q727 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q9) 1 RankCircuits.Cash.Proof.eps)
                          have q728 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q717 (@RankCircuits.Cash.Proof.azr ℝ q2 q727)
                          have q729 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q727 q719)
                          have q731 := fun (q694 : RankCircuits.Cash.L.D q9 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q695 q5 q697 q728 _ _ 4 _ q694 (RankCircuits.Cash.L.refute _ _ q723)
                            (RankCircuits.Cash.L.packD _ _ q726) q729 (@Eq.refl Bool true)
                          have q733 := fun (q693 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8) 2) => RankCircuits.Cash.L.Product.conflict _ _ _ q11 _ _ _ (RankCircuits.Cash.L.refute _ _ q281) q693
                            (RankCircuits.Cash.L.refute _ _ q731) rfl
                          have q734 := RankCircuits.Cash.L.negD _ _ _ q689 (RankCircuits.Cash.L.refute _ _ q733)
                          have q736 := fun (q687 : (span r)⁻¹ < 0) => have q692 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q691 q687 :); have q735 := (RankCircuits.Cash.L.intersect _ 1 6
                            (RankCircuits.Cash.L.packD _ _ q692) q734 :); (RankCircuits.Cash.L.botD _ q735 :)
                          have q738 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (span r)) q81 (@RankCircuits.Cash.Proof.azr ℝ q2 q296)
                          have q743 := fun (q686 : RankCircuits.Cash.L.D q296 2) => have q741 := (fun (q737 : 0 ≤ span r) => have q739 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q738 q737 :);
                            have q740 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q739) q686 :); (RankCircuits.Cash.L.botD _ q740 :) :); (Or.elim (And.left (And.right (And.right q283))) q736 q741 :)
                          have q744 := RankCircuits.Cash.Proof.preL (Nat.cast (T r)) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q289)
                          have q745 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q744 rfl
                          have q747 := fun (q680 : RankCircuits.Cash.L.D q681 2) => RankCircuits.Cash.L.Product.conflict _ _ _ q745 5 _ _ q685 (RankCircuits.Cash.L.refute _ _ q743) q680 (@Eq.refl Bool true)
                          have q749 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q681
                          let q750 := RankCircuits.Cash.Proof.pre (field r) 1 RankCircuits.Cash.Proof.eps
                          have q751 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q750)
                          have q752 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q750 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q753 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q752 (@RankCircuits.Cash.Proof.azr ℝ q2 q681)
                          have q754 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q750 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q755 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (field r)) q754
                          have q756 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q750)
                          have q757 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q755 q756
                          have q760 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q681 _ _ (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ q679 q296 q681 q682
                            (@RankCircuits.Cash.Proof.normAtom ℝ q2 (span r)) q745) q755 (@RankCircuits.Cash.Proof.aj ℝ _ q681 _)) (@field_eq qi1 r)
                          let q761 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q750)) 1 RankCircuits.Cash.Proof.eps
                          have q762 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q761 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q763 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q681) 1 RankCircuits.Cash.Proof.eps
                          have q764 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q763)
                          have q765 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q762 q764
                          have q766 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q761 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q767 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q763 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q768 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q761) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q763) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q761) (RankCircuits.Cash.Proof.leaf
                            ⟨1, 0, 0⟩ q763) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q766 q767 q29
                          have q769 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q761) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q763))
                          have q775 := @RankCircuits.Cash.Rules.div_rule ℝ q2 (target r) 2
                          have q776 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q700 q36 q675
                          have q777 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                          have q778 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q775 q776) q777
                          have q779 := @RankCircuits.Cash.Proof.aj ℝ q2 q679 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q3)
                          have q780 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q682 q778 q779
                          have q781 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q780 (And.left (@T_rule qi1 r))
                          have q782 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                          have q783 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q701 q782 q29
                          have q784 := RankCircuits.Cash.L.negD _ _ 5 q783 (RankCircuits.Cash.L.packD _ _ q781)
                          have q785 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q705 (@RankCircuits.Cash.Proof.azl ℝ q2 q673)
                          let q786 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q673) 1 RankCircuits.Cash.Proof.eps
                          have q787 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q786)
                          have q788 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q712 q787
                          have q789 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q786 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q790 := @RankCircuits.Cash.Proof.both ℝ _ q718 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q786) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q711) (RankCircuits.Cash.Proof.leaf
                            ⟨1, 0, 0⟩ q786) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q716 q789 q29
                          have q791 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q718 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q786))
                          have q796 := fun (q1 : ¬0 < field r) => have q758 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q757 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                            have q759 := (RankCircuits.Cash.L.negD _ _ 5 q752 (RankCircuits.Cash.L.packD _ _ q758) :); have q771 := (fun (q748 : RankCircuits.Cash.L.D q681 1) =>
                            RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q749 q751 q753 q765 _ 6 4 7 q748 q759 (RankCircuits.Cash.L.packD _ _ q760) (RankCircuits.Cash.L.negD _ _ _ q768 q769) (@Eq.refl Bool true) :);
                            have q772 := (RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q747) (RankCircuits.Cash.L.refute _ _ q771) :); have q774 := (fun (q677 : RankCircuits.Cash.L.D q679 (nat_lit 3)) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q745 _ _ _ q677 (RankCircuits.Cash.L.refute _ _ q665) q772 (@Eq.refl Bool true) :); have q793 := (fun (q672 : RankCircuits.Cash.L.D q4 1) =>
                            have q676 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q22 q675 q672 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q674 q699 q785 q788 _ _ 6 7 q676 (RankCircuits.Cash.L.refute _ _ q774) q784
                            (RankCircuits.Cash.L.negD _ _ _ q790 q791) (@Eq.refl Bool true) :) :); have q794 := (RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q793) (RankCircuits.Cash.L.refute _ _ q723) :);
                            (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) q5 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q4 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q3 _ _ rfl)
                               (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _)) _ _ 4 _
                               (RankCircuits.Cash.L.refute _ _ q671) q794 (RankCircuits.Cash.L.packD _ _ q726) q729 rfl :)
                          exact Classical.byContradiction q796)) p
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := y - (ymid r t + span r / 2)
     have q5 := @RankCircuits.Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (y - ymid r v)
     have q8 := fun (q1 : ¬0 * q3 + Housing.Env.margin (Stage.e qi1) * span r / 2 ≤ 1 * q3) => have q4 : ((1 * q3) : ℝ) < (0 * q3 + Housing.Env.margin (Stage.e qi1) * span r / 2) := ((not_le.mp q1) :);
       have q6 : ((-(y - ymid r v)) : ℝ) ≤ (|y - ymid r v|) := ((And.left (And.right (And.right q5))) :); (lt_irrefl _ (by linear_combination h + q4 + e + q6 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q8)
  · have : t < u := by tauto
    rw [if_neg p, if_pos this]
    have e : r.ymid v ≤ r.ymid t := knot_mono (by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1
                                                   let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                   let q3 := RankCircuits.Cash.Proof.pre (target r) 1 RankCircuits.Cash.Proof.eps
                                                   let q4 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3
                                                   have q5 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q4
                                                   let q7 := Stage.band qi1
                                                   let q8 := RankCircuits.Cash.Proof.pre (span r)⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                   let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 1 (RankCircuits.Cash.Proof.pre (Rise.u r) 1 q8))
                                                   have q10 := RankCircuits.Cash.Proof.preL (Rise.u r) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q8)
                                                   have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q7 _ _ _ 1 q10) (@Eq.refl Bool true)
                                                   let q13 := RankCircuits.Cash.Proof.pre (Rise.u r) 1 RankCircuits.Cash.Proof.eps
                                                   have q14 := RankCircuits.Cash.Proof.preL q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q13)
                                                   have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                                   let q17 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
                                                   let q18 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                                                   have q19 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q18
                                                   have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                   have q21 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.azl ℝ q2 q18)
                                                   have q22 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl
                                                   have q23 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                                   have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q23 rfl
                                                   have q25 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                                   have q26 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q22 q24 (RankCircuits.Cash.L.packD _ _ q25)
                                                   have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q17 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q29 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                   have q30 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q27 q28 q29
                                                   have q31 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                                                   have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q33 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q20 q32 q29
                                                   have q34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q23 rfl
                                                   have q36 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q35
                                                   have q37 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q36 q24
                                                   have q38 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 1 2) q37
                                                   have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                   have q40 := @RankCircuits.Cash.Proof.ajs ℝ q2 q18 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps)
                                                   have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q7) (RankCircuits.Cash.Proof.normNeg _ _ _ q38 q39) q40
                                                   have q42 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q41 (And.left (Stage.band_rule qi1))
                                                   have q43 := RankCircuits.Cash.L.negD _ _ 5 q33 (RankCircuits.Cash.L.packD _ _ q42)
                                                   have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                                                   have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q17) rfl
                                                   have q46 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q17)
                                                   have q47 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q44 q45 q46
                                                   have q48 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q31 q47 q43
                                                   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q23 rfl
                                                   have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q17) rfl
                                                   have q51 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q18
                                                   have q52 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q49 q50 q51
                                                   have q53 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q22 q52 (RankCircuits.Cash.L.negD _ _ _ q30 q48)
                                                   have q54 := @RankCircuits.Cash.L.linkOne ℝ q2 RankCircuits.Cash.L.Rules.realLaw
                                                   have q55 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                   have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q57 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q54 q55 q22 q31 q44 q56
                                                   have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   let q59 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q18) 1 RankCircuits.Cash.Proof.eps)
                                                   have q60 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q58 (@RankCircuits.Cash.Proof.azl ℝ q2 q59)
                                                   have q61 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q59)
                                                   have q63 := fun (q16 : RankCircuits.Cash.L.D q18 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q19 q57 q21 q60 _ _ _ _ q16 q26 q53 q61 (@Eq.refl Bool true)
                                                   let q65 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                                                   have q66 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q65
                                                   have q67 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                                   let q68 : ℝ := Nat.cast (Stage.e qi1).d
                                                   let q69 := 100 * q68
                                                   let q70 := q69⁻¹
                                                   let q71 := RankCircuits.Cash.Proof.pre q68 1 RankCircuits.Cash.Proof.eps
                                                   have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q71) rfl
                                                   have q73 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 100) (@RankCircuits.Cash.Proof.normAtom ℝ q2 q68) q72
                                                   have q74 := RankCircuits.Cash.Proof.invOther _ _ _ _ q73 q73 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q70)
                                                   have q75 := RankCircuits.Cash.L.linkGiven _ _ _ q74 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                                   let q77 := RankCircuits.Cash.Proof.pre q70 1 RankCircuits.Cash.Proof.eps
                                                   let q78 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q77
                                                   have q79 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q69)
                                                   have q81 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q29
                                                   have q82 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q70) q81 (@RankCircuits.Cash.Proof.azr ℝ q2 q78)
                                                   have q87 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q71 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
                                                   have q88 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ q71)
                                                   have q89 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q73 q87) q88
                                                   have q91 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨100, 0, 0⟩) rfl
                                                   have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q71) rfl
                                                   have q93 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 200 RankCircuits.Cash.Proof.eps)
                                                   have q96 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q95
                                                   have q98 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 100 100 q23
                                                   have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 rfl
                                                   have q101 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 50 50 q23
                                                   have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
                                                   have q104 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 25 25 q23
                                                   have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
                                                   have q107 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 24 1 q23
                                                   have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q107 rfl
                                                   have q110 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 12 12 q23
                                                   have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q110 rfl
                                                   have q113 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 6 6 q23
                                                   have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
                                                   have q116 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 3 3 q23
                                                   have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q116 rfl
                                                   have q119 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 2 1 q23
                                                   have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 rfl
                                                   have q122 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 1 1 q23
                                                   have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q122 rfl
                                                   let q125 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 1 RankCircuits.Cash.Proof.eps)
                                                   have q126 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q125
                                                   let q128 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast qi1.n) 1 RankCircuits.Cash.Proof.eps
                                                   let q129 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q128
                                                   have q130 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q129
                                                   have q131 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨16, 0, 0⟩) rfl
                                                   have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q23 rfl
                                                   have q133 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                                   have q134 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl
                                                   have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q23 rfl
                                                   have q136 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                   have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q23 rfl
                                                   have q138 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q139 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q55 q55 q31 q31 q137 q138
                                                   have q140 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q139 q139 q134 q134 q135 q136
                                                   have q141 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q140 q55 q131 q31 q132 q133
                                                   have q142 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨32, 0, 0⟩) rfl
                                                   have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q23 rfl
                                                   have q144 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                                   have q145 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q141 q141 q142 q142 q143 q144
                                                   have q146 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1024, 0, 0⟩) rfl
                                                   have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q23 rfl
                                                   have q148 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                                   have q149 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q145 q145 q146 q146 q147 q148
                                                   have q150 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1048576, 0, 0⟩) rfl
                                                   have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q23 rfl
                                                   have q152 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                                   have q153 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q149 q149 q150 q150 q151 q152
                                                   have q154 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                                   have q155 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q129 (RankCircuits.Cash.Proof.leaf
                                                     ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q129 q154 (@RankCircuits.Cash.Proof.azl ℝ q2 q129)
                                                   have q156 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1099511627776, 0, 0⟩) rfl
                                                   have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q23 rfl
                                                   have q158 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q156 q157 (RankCircuits.Cash.L.packD _ _ q25)
                                                   have q159 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1099511627775⟩) rfl
                                                   have q160 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast qi1.n)
                                                   have q161 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2)
                                                   have q162 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q161 q137
                                                   have q163 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q162 q135
                                                   have q164 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q163 (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q132
                                                   have q165 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q164 q143
                                                   have q166 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q165 q147
                                                   have q167 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q166 q151
                                                   have q168 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                                   have q169 := @RankCircuits.Cash.Proof.ajs ℝ q2 q129 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                                                   have q170 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q160 (RankCircuits.Cash.Proof.normNeg _ _ _ q167 q168) q169
                                                   have q171 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q170 (Stage.lower qi1)
                                                   have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q173 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q154 q172 q29
                                                   have q174 := RankCircuits.Cash.L.negD _ _ 5 q173 (RankCircuits.Cash.L.packD _ _ q171)
                                                   have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q23 rfl
                                                   have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q128) rfl
                                                   have q177 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q175 q176 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                   have q178 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q159 q177 q174
                                                   have q179 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q128 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                                   have q180 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q27 q179 q29
                                                   have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q23 rfl
                                                   have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q128) rfl
                                                   have q183 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q129
                                                   have q184 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q181 q182 q183
                                                   have q185 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q156 q184 (RankCircuits.Cash.L.negD _ _ _ q180 q178)
                                                   have q186 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                                   let q187 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q129) 1 RankCircuits.Cash.Proof.eps
                                                   let q188 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q187
                                                   have q189 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q186 (@RankCircuits.Cash.Proof.azr ℝ q2 q188)
                                                   have q190 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q188 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                                   have q192 := fun (q127 : RankCircuits.Cash.L.D q129 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q130 q153 q155 q189 _ _ _ _ q127 q158 q185 q190 (@Eq.refl Bool true)
                                                   have q193 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Stage.N qi1)
                                                   have q194 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Stage.N qi1) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q195 := @RankCircuits.Cash.Proof.aj ℝ q2 q129 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 1 RankCircuits.Cash.Proof.eps))
                                                   have q196 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q160 (RankCircuits.Cash.Proof.normNeg _ _ _ q193 q194) q195
                                                   have q197 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q196 (Stage.cast_N qi1)
                                                   have q198 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Stage.N qi1) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q199 := @RankCircuits.Cash.Proof.left1 ℝ _ q129 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                                     (Stage.N qi1) 1 RankCircuits.Cash.Proof.eps)) q125 RankCircuits.Cash.Proof.z q129 q198 (@RankCircuits.Cash.Proof.azr ℝ q2 q129)
                                                   let q200 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q125) 1 RankCircuits.Cash.Proof.eps
                                                   have q201 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q200 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q202 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q201 (@RankCircuits.Cash.Proof.azl ℝ q2 q188)
                                                   have q203 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q200 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q204 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q187 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q205 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q200) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q187) (RankCircuits.Cash.Proof.leaf
                                                     ⟨0, 1, 0⟩ q200) q188 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q203 q204 q29
                                                   have q206 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q200) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q187))
                                                   have q208 := fun (q124 : RankCircuits.Cash.L.D q125 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q130 q126 q199 q202 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q192) q124
                                                     (RankCircuits.Cash.L.packD _ _ q197) (RankCircuits.Cash.L.negD _ _ _ q205 q206) (@Eq.refl Bool true)
                                                   have q210 := fun (q121 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q123 _ _ _ (RankCircuits.Cash.L.refute _ _ q208) (RankCircuits.Cash.L.refute _ _ q208) q121 rfl
                                                   have q212 := fun (q118 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q120 _ _ _ (RankCircuits.Cash.L.refute _ _ q210) (RankCircuits.Cash.L.refute _ _ q208) q118 rfl
                                                   have q214 := fun (q115 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q117 _ _ _ (RankCircuits.Cash.L.refute _ _ q212) (RankCircuits.Cash.L.refute _ _ q212) q115 rfl
                                                   have q216 := fun (q112 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 12 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q114 _ _ _ (RankCircuits.Cash.L.refute _ _ q214) (RankCircuits.Cash.L.refute _ _ q214) q112 rfl
                                                   have q218 := fun (q109 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 24 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q111 _ _ _ (RankCircuits.Cash.L.refute _ _ q216) (RankCircuits.Cash.L.refute _ _ q216) q109 rfl
                                                   have q220 := fun (q106 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 25 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q108 _ _ _ (RankCircuits.Cash.L.refute _ _ q218) (RankCircuits.Cash.L.refute _ _ q208) q106 rfl
                                                   have q222 := fun (q103 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 50 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q105 _ _ _ (RankCircuits.Cash.L.refute _ _ q220) (RankCircuits.Cash.L.refute _ _ q220) q103 rfl
                                                   have q224 := fun (q100 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 100 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q102 _ _ _ (RankCircuits.Cash.L.refute _ _ q222) (RankCircuits.Cash.L.refute _ _ q222) q100 rfl
                                                   have q226 := fun (q97 : RankCircuits.Cash.L.D q95 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q99 _ _ _ (RankCircuits.Cash.L.refute _ _ q224)
                                                     (RankCircuits.Cash.L.refute _ _ q224) q97 rfl
                                                   have q227 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q193) q123
                                                   have q228 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q227 q193 q120
                                                   have q229 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q228 q117
                                                   have q230 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q229 q114
                                                   have q231 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q230 q111
                                                   have q232 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q231 q193 q108
                                                   have q233 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q232 q105
                                                   have q234 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q233 q102
                                                   have q235 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q234 q99
                                                   have q236 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q235 (@RankCircuits.Cash.Proof.normNeg ℝ _ q68 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q68) q93)
                                                     (@RankCircuits.Cash.Proof.aj ℝ _ q95 _)
                                                   have q237 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q236 (Stage.cast_d qi1)
                                                   have q238 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Real.log q68)
                                                   have q239 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q68) q238
                                                   have q240 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q241 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q240 (@RankCircuits.Cash.Proof.azr ℝ q2 q95)
                                                   let q242 := RankCircuits.Cash.Proof.pre (Real.log q68) 1 RankCircuits.Cash.Proof.eps
                                                   have q243 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q242 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q244 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q95) 1 RankCircuits.Cash.Proof.eps
                                                   have q245 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q244)
                                                   have q246 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q243 q245
                                                   have q247 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q242 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q248 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q244 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q249 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q242) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q244) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q242)
                                                     (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q244) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q247 q248 q29
                                                   have q250 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q242) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q244))
                                                   have q252 := fun (q94 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71) 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q96 q239 q241 q246 _ _ 4 7
                                                     (RankCircuits.Cash.L.refute _ _ q226) q94 (RankCircuits.Cash.L.packD _ _ q237) (RankCircuits.Cash.L.negD _ _ _ q249 q250) (@Eq.refl Bool true)
                                                   have q253 := RankCircuits.Cash.L.negD _ _ _ q93 (RankCircuits.Cash.L.refute _ _ q252)
                                                   have q254 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q91 q92 q253
                                                   have q256 := fun (q86 : q69 ≤ 0) => have q90 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q89 q86 :); have q255 := (RankCircuits.Cash.L.intersect _ 5 _
                                                     (RankCircuits.Cash.L.packD _ _ q90) q254 :); (RankCircuits.Cash.L.botD _ q255 :)
                                                   have q257 := fun (q76 : RankCircuits.Cash.L.D q78 6) => have q85 := (fun (q80 : 0 < q70) => have q83 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q82 q80 :);
                                                     have q84 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q83) q76 :); (RankCircuits.Cash.L.botD _ q84 :) :); (Or.elim (And.left (And.right q79)) q85 q256 :)
                                                   have q258 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Rise.u r)
                                                   have q259 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q77) (@Eq.refl Bool true)
                                                   have q260 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q70 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q78 q78 (@RankCircuits.Cash.Proof.normOne ℝ q2)
                                                     (@RankCircuits.Cash.Proof.normAtom ℝ q2 q70) q259
                                                   have q261 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 1 q69) q260
                                                   have q262 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q263 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q69) q78 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q77) q261 q262
                                                   have q264 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q258 q263 (@RankCircuits.Cash.Proof.ajs ℝ _ q65 _)
                                                   have q265 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q264 (And.left (@u_rule qi1 r))
                                                   have q266 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q267 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q268 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q77) q65 q78 (RankCircuits.Cash.Proof.leaf
                                                     ⟨0, 1, 0⟩ q13) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q266 q267 q29
                                                   have q269 := RankCircuits.Cash.L.negD _ _ 5 q268 (RankCircuits.Cash.L.packD _ _ q265)
                                                   have q270 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q271 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q262 q270 q29
                                                   have q272 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q266 (@RankCircuits.Cash.Proof.azl ℝ q2 q65)
                                                   let q273 := RankCircuits.Cash.Proof.pre (Real.log q69⁻¹) 1 RankCircuits.Cash.Proof.eps
                                                   have q274 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q273 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q275 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q65) 1 RankCircuits.Cash.Proof.eps)
                                                   have q276 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q274 (@RankCircuits.Cash.Proof.azr ℝ q2 q275)
                                                   have q277 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q275 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q273))
                                                   have q279 := fun (q64 : RankCircuits.Cash.L.D q65 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q66 q75 q272 q276 _ _ 5 _ q64 (RankCircuits.Cash.L.refute _ _ q257)
                                                     (RankCircuits.Cash.L.negD _ _ 6 q271 q269) q277 (@Eq.refl Bool true)
                                                   have q281 := fun (q12 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 1 q13)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q15 _ _ _
                                                     (RankCircuits.Cash.L.refute _ _ q63) (RankCircuits.Cash.L.refute _ _ q279) q12 rfl
                                                   have q283 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 (span r))
                                                   let q289 := RankCircuits.Cash.Proof.pre (span r) 1 RankCircuits.Cash.Proof.eps
                                                   have q290 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q289 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q291 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (span r)) q290
                                                   have q292 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q289)
                                                   have q293 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q291 q292
                                                   let q296 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q289
                                                   let q298 := RankCircuits.Cash.Proof.pre (side r) 1 RankCircuits.Cash.Proof.eps
                                                   let q299 := RankCircuits.Cash.Proof.pre (Rise.t r) 1 q298
                                                   let q300 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q299
                                                   have q301 := RankCircuits.Cash.Proof.preL (Rise.t r) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q298)
                                                   have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q301 rfl
                                                   let q304 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Rise.t r) 1 RankCircuits.Cash.Proof.eps)
                                                   have q305 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q304
                                                   have q306 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q304 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q263
                                                     (@RankCircuits.Cash.Proof.ajs ℝ _ q304 _)) (And.left (@t_rule qi1 r))
                                                   have q307 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Rise.t r) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q308 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q266 q307 q29
                                                   have q309 := RankCircuits.Cash.L.negD _ _ 5 q308 (RankCircuits.Cash.L.packD _ _ q306)
                                                   have q310 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Rise.t r) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q311 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q262 q310 q29
                                                   have q313 := fun (q303 : RankCircuits.Cash.L.D q304 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q305 q75 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q304 q78 _ q304 q266
                                                     (@RankCircuits.Cash.Proof.azl ℝ _ q304)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q274 (@RankCircuits.Cash.Proof.azr ℝ _ _)) _ _ 5 _ q303 (RankCircuits.Cash.L.refute _ _ q257)
                                                     (RankCircuits.Cash.L.negD _ _ 6 q311 q309) (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                                                   let q315 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q298
                                                   have q316 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q315
                                                   let q318 := 1 + Rise.t r
                                                   let q319 := q318⁻¹
                                                   let q320 := RankCircuits.Cash.Proof.pre q319 1 RankCircuits.Cash.Proof.eps
                                                   let q321 := RankCircuits.Cash.Proof.pre (row r) 1 q320
                                                   let q322 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q321
                                                   have q323 := @RankCircuits.Cash.Proof.preL ℝ _ (row r) RankCircuits.Cash.Proof.eps q320 q320 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q320)
                                                   have q324 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q323 (@Eq.refl Bool true)
                                                   let q326 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (row r) 1 RankCircuits.Cash.Proof.eps)
                                                   have q327 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q326
                                                   let q329 : ℝ := Nat.cast (Stage.K qi1)
                                                   let q330 := q329⁻¹
                                                   let q331 := RankCircuits.Cash.Proof.pre q330 1 RankCircuits.Cash.Proof.eps
                                                   let q332 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (zone r) 1 q331)
                                                   let q334 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (zone r) 1 RankCircuits.Cash.Proof.eps)
                                                   have q335 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q334
                                                   let q337 := RankCircuits.Cash.Proof.pre (Rise.h r) 1 RankCircuits.Cash.Proof.eps
                                                   let q338 := RankCircuits.Cash.Proof.pre q7 1 q337
                                                   let q339 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q338
                                                   have q340 := RankCircuits.Cash.Proof.preL q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q337)
                                                   have q341 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q340 rfl
                                                   let q343 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q337
                                                   have q344 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q343
                                                   have q345 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.azl ℝ q2 q343)
                                                   have q346 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q337 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q347 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q27 q346 q29
                                                   have q348 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q337 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q349 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q20 q348 q29
                                                   have q350 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q343 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                                     (RankCircuits.Cash.Proof.normNeg _ _ _ q38 q39) (@RankCircuits.Cash.Proof.ajs ℝ _ q343 _)) (And.left (@h_rule qi1 r))
                                                   have q351 := RankCircuits.Cash.L.negD _ _ 5 q349 (RankCircuits.Cash.L.packD _ _ q350)
                                                   have q352 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q337) rfl
                                                   have q353 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q337)
                                                   have q354 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q44 q352 q353
                                                   have q355 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q31 q354 q351
                                                   have q356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q337) rfl
                                                   have q357 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q343
                                                   have q358 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q49 q356 q357
                                                   have q359 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q22 q358 (RankCircuits.Cash.L.negD _ _ _ q347 q355)
                                                   have q361 := fun (q342 : RankCircuits.Cash.L.D q343 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q344 q57 q345 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q58
                                                     (@RankCircuits.Cash.Proof.azr ℝ _ _)) _ _ _ _ q342 q26 q359 (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                                                   have q363 := fun (q336 : RankCircuits.Cash.L.D q339 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q341 _ _ _ (RankCircuits.Cash.L.refute _ _ q63)
                                                     (RankCircuits.Cash.L.refute _ _ q361) q336 rfl
                                                   have q364 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Rise.h r)
                                                   have q365 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q7) q364 q341
                                                   have q366 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (zone r) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q367 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (zone r)) q366
                                                   have q368 := @RankCircuits.Cash.Proof.ajs ℝ q2 q339 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (zone r) 1 RankCircuits.Cash.Proof.eps))
                                                   have q369 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q365 q367 q368
                                                   have q370 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q369 (@zone_eq qi1 r)
                                                   have q371 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (zone r) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q372 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q338 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q373 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q371 q372 q29
                                                   have q374 := RankCircuits.Cash.L.negD _ _ 4 q373 (RankCircuits.Cash.L.packD _ _ q370)
                                                   have q375 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q338 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q376 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q366 q375 q29
                                                   have q377 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q339
                                                   have q378 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                                     (zone r) 1 RankCircuits.Cash.Proof.eps)) q339 q334 RankCircuits.Cash.Proof.z q339 q371 (@RankCircuits.Cash.Proof.azl ℝ q2 q339)
                                                   let q379 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q334) 1 RankCircuits.Cash.Proof.eps
                                                   have q380 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q379 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q381 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q339) 1 RankCircuits.Cash.Proof.eps)
                                                   have q382 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q380 (@RankCircuits.Cash.Proof.azr ℝ q2 q381)
                                                   have q383 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q381 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q379))
                                                   have q385 := fun (q333 : RankCircuits.Cash.L.D q334 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q377 q335 q378 q382 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q363) q333
                                                     (RankCircuits.Cash.L.negD _ _ 4 q376 q374) q383 (@Eq.refl Bool true)
                                                   have q387 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q329)
                                                   let q393 := RankCircuits.Cash.Proof.pre q329 1 RankCircuits.Cash.Proof.eps
                                                   have q394 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q393 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q395 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q329) q394
                                                   have q396 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q393)
                                                   have q397 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q395 q396
                                                   let q401 : ℝ := Nat.cast (Stage.A qi1)
                                                   let q402 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 500 RankCircuits.Cash.Proof.eps)
                                                   have q403 := RankCircuits.Cash.Proof.preB q401 _ _ _ 250 250 q23
                                                   have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q403 rfl
                                                   have q406 := RankCircuits.Cash.Proof.preB q401 _ _ _ 125 125 q23
                                                   have q407 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q406 rfl
                                                   have q409 := RankCircuits.Cash.Proof.preB q401 _ _ _ 124 1 q23
                                                   have q410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q409 rfl
                                                   have q412 := RankCircuits.Cash.Proof.preB q401 _ _ _ 62 62 q23
                                                   have q413 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q412 rfl
                                                   have q415 := RankCircuits.Cash.Proof.preB q401 _ _ _ 31 31 q23
                                                   have q416 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q415 rfl
                                                   have q418 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q401 _ _ _ 30 1 q23) rfl
                                                   have q420 := RankCircuits.Cash.Proof.preB q401 _ _ _ 15 15 q23
                                                   have q421 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q420 rfl
                                                   have q423 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q401 _ _ _ 14 1 q23) rfl
                                                   have q425 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q401 _ _ _ 7 7 q23) rfl
                                                   have q427 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q401 _ _ _ 6 1 q23) rfl
                                                   have q429 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q401 _ _ _ 3 3 q23) rfl
                                                   have q431 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q401 _ _ _ 2 1 q23) rfl
                                                   have q433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q401 _ _ _ 1 1 q23) rfl
                                                   let q435 := RankCircuits.Cash.Proof.pre q401 1 RankCircuits.Cash.Proof.eps
                                                   let q436 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q435
                                                   let q437 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 500 RankCircuits.Cash.Proof.eps)
                                                   have q438 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q437
                                                   have q439 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q436
                                                   have q441 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 250 250 q23
                                                   have q442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q441 rfl
                                                   have q444 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 125 125 q23
                                                   have q445 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q444 rfl
                                                   have q447 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 124 1 q23
                                                   have q448 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q447 rfl
                                                   have q450 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 62 62 q23
                                                   have q451 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q450 rfl
                                                   have q453 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 31 31 q23
                                                   have q454 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q453 rfl
                                                   have q456 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 30 1 q23
                                                   have q457 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q456 rfl
                                                   have q459 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 15 15 q23
                                                   have q460 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q459 rfl
                                                   have q462 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 14 1 q23
                                                   have q463 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q462 rfl
                                                   have q465 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 7 7 q23
                                                   have q466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q465 rfl
                                                   have q468 := RankCircuits.Cash.Proof.preB (Stage.N qi1) _ _ _ 6 1 q23
                                                   have q469 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q468 rfl
                                                   have q471 := fun (q467 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 7 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q469 _ _ _ (RankCircuits.Cash.L.refute _ _ q214) (RankCircuits.Cash.L.refute _ _ q208) q467 rfl
                                                   have q473 := fun (q464 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 14 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q466 _ _ _ (RankCircuits.Cash.L.refute _ _ q471) (RankCircuits.Cash.L.refute _ _ q471) q464 rfl
                                                   have q475 := fun (q461 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 15 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q463 _ _ _ (RankCircuits.Cash.L.refute _ _ q473) (RankCircuits.Cash.L.refute _ _ q208) q461 rfl
                                                   have q477 := fun (q458 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 30 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q460 _ _ _ (RankCircuits.Cash.L.refute _ _ q475) (RankCircuits.Cash.L.refute _ _ q475) q458 rfl
                                                   have q479 := fun (q455 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 31 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q457 _ _ _ (RankCircuits.Cash.L.refute _ _ q477) (RankCircuits.Cash.L.refute _ _ q208) q455 rfl
                                                   have q481 := fun (q452 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 62 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q454 _ _ _ (RankCircuits.Cash.L.refute _ _ q479) (RankCircuits.Cash.L.refute _ _ q479) q452 rfl
                                                   have q483 := fun (q449 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 124 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q451 _ _ _ (RankCircuits.Cash.L.refute _ _ q481) (RankCircuits.Cash.L.refute _ _ q481) q449 rfl
                                                   have q485 := fun (q446 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 125 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q448 _ _ _ (RankCircuits.Cash.L.refute _ _ q483) (RankCircuits.Cash.L.refute _ _ q208) q446 rfl
                                                   have q487 := fun (q443 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N qi1) 250 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q445 _ _ _ (RankCircuits.Cash.L.refute _ _ q485) (RankCircuits.Cash.L.refute _ _ q485) q443 rfl
                                                   have q489 := fun (q440 : RankCircuits.Cash.L.D q437 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q442 _ _ _ (RankCircuits.Cash.L.refute _ _ q487)
                                                     (RankCircuits.Cash.L.refute _ _ q487) q440 rfl
                                                   have q490 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q229 q193 q469
                                                   have q491 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q490 q466
                                                   have q492 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q491 q193 q463
                                                   have q493 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q492 q460
                                                   have q494 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q493 q193 q457
                                                   have q495 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q494 q454
                                                   have q496 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q495 q451
                                                   have q497 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q496 q193 q448
                                                   have q498 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q497 q445
                                                   have q499 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q498 q442
                                                   have q500 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q435 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q501 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q401) q500
                                                   have q502 := @RankCircuits.Cash.Proof.aj ℝ q2 q437 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q435)
                                                   have q503 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q499 q501 q502
                                                   have q504 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q503 (Stage.cast_A qi1)
                                                   have q505 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q435 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q506 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q505 (@RankCircuits.Cash.Proof.azr ℝ q2 q437)
                                                   let q507 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q436) 1 RankCircuits.Cash.Proof.eps
                                                   have q508 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q507 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q509 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q437) 1 RankCircuits.Cash.Proof.eps)
                                                   have q510 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q508 (@RankCircuits.Cash.Proof.azr ℝ q2 q509)
                                                   have q511 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q509 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q507))
                                                   have q513 := fun (q434 : RankCircuits.Cash.L.D q436 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q438 q439 q506 q510 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q489) q434
                                                     (RankCircuits.Cash.L.packD _ _ q504) q511 (@Eq.refl Bool true)
                                                   have q515 := fun (q432 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q433 _ _ _ (RankCircuits.Cash.L.refute _ _ q513) (RankCircuits.Cash.L.refute _ _ q513) q432 rfl
                                                   have q517 := fun (q430 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q431 _ _ _ (RankCircuits.Cash.L.refute _ _ q515) (RankCircuits.Cash.L.refute _ _ q513) q430 rfl
                                                   have q519 := fun (q428 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q429 _ _ _ (RankCircuits.Cash.L.refute _ _ q517) (RankCircuits.Cash.L.refute _ _ q517) q428 rfl
                                                   have q521 := fun (q426 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 7 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q427 _ _ _ (RankCircuits.Cash.L.refute _ _ q519) (RankCircuits.Cash.L.refute _ _ q513) q426 rfl
                                                   have q523 := fun (q424 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 14 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q425 _ _ _ (RankCircuits.Cash.L.refute _ _ q521) (RankCircuits.Cash.L.refute _ _ q521) q424 rfl
                                                   have q525 := fun (q422 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 15 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q423 _ _ _ (RankCircuits.Cash.L.refute _ _ q523) (RankCircuits.Cash.L.refute _ _ q513) q422 rfl
                                                   have q527 := fun (q419 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 30 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q421 _ _ _ (RankCircuits.Cash.L.refute _ _ q525) (RankCircuits.Cash.L.refute _ _ q525) q419 rfl
                                                   have q529 := fun (q417 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 31 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q418 _ _ _ (RankCircuits.Cash.L.refute _ _ q527) (RankCircuits.Cash.L.refute _ _ q513) q417 rfl
                                                   have q531 := fun (q414 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 62 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q416 _ _ _ (RankCircuits.Cash.L.refute _ _ q529) (RankCircuits.Cash.L.refute _ _ q529) q414 rfl
                                                   have q533 := fun (q411 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 124 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q413 _ _ _ (RankCircuits.Cash.L.refute _ _ q531) (RankCircuits.Cash.L.refute _ _ q531) q411 rfl
                                                   have q535 := fun (q408 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 125 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q410 _ _ _ (RankCircuits.Cash.L.refute _ _ q533) (RankCircuits.Cash.L.refute _ _ q513) q408 rfl
                                                   have q537 := fun (q405 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q401 250 RankCircuits.Cash.Proof.eps)) 6) =>
                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q407 _ _ _ (RankCircuits.Cash.L.refute _ _ q535) (RankCircuits.Cash.L.refute _ _ q535) q405 rfl
                                                   have q539 := fun (q400 : RankCircuits.Cash.L.D q402 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q404 _ _ _ (RankCircuits.Cash.L.refute _ _ q537)
                                                     (RankCircuits.Cash.L.refute _ _ q537) q400 rfl
                                                   have q540 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q401 2 _ q436 _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q401 1 q436 _
                                                     (@RankCircuits.Cash.Proof.normPowOne ℝ _ q401 q436 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q401)) q433) (@RankCircuits.Cash.Proof.normAtom ℝ q2 q401) q431) q429
                                                   have q541 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q540 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q401) q427
                                                   have q542 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q541 q425
                                                   have q543 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q542 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q401) q423
                                                   have q544 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q543 q421
                                                   have q545 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q544 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q401) q418
                                                   have q546 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q545 q416
                                                   have q547 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q546 q413
                                                   have q548 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q547 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q401) q410
                                                   have q549 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q548 q407
                                                   have q550 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q549 q404
                                                   have q551 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q550 q395 (@RankCircuits.Cash.Proof.aj ℝ _ q402 _)
                                                   have q552 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q551 (Stage.cast_K qi1)
                                                   have q553 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q402
                                                   have q554 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Real.log q329)
                                                   have q555 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q329) q554
                                                   have q556 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q393 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q557 := @RankCircuits.Cash.Proof.left1 ℝ _ q402 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q393) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q393) RankCircuits.Cash.Proof.z q402 q556
                                                     (@RankCircuits.Cash.Proof.azr ℝ q2 q402)
                                                   have q558 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log q329) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q559 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q402) 1 RankCircuits.Cash.Proof.eps)
                                                   have q560 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q558 (@RankCircuits.Cash.Proof.azr ℝ q2 q559)
                                                   have q561 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q559 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                                     (Real.log q329) 1 RankCircuits.Cash.Proof.eps)))
                                                   have q563 := fun (q399 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q393) 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q553 q555 q557 q560 _ _ 4 _
                                                     (RankCircuits.Cash.L.refute _ _ q539) q399 (RankCircuits.Cash.L.packD _ _ q552) q561 (@Eq.refl Bool true)
                                                   have q564 := RankCircuits.Cash.L.negD _ _ _ q394 (RankCircuits.Cash.L.refute _ _ q563)
                                                   have q566 := fun (q392 : q329 ≤ 0) => have q398 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q397 q392 :); have q565 := (RankCircuits.Cash.L.intersect _ 5 2
                                                     (RankCircuits.Cash.L.packD _ _ q398) q564 :); (RankCircuits.Cash.L.botD _ q565 :)
                                                   have q567 := fun (q386 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q331) 6) => have q391 := (fun (q388 : 0 < q330) =>
                                                     have q389 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q330 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q330) q81
                                                     (@RankCircuits.Cash.Proof.azr ℝ _ _)) q388 :); have q390 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q389) q386 :); (RankCircuits.Cash.L.botD _ q390 :) :);
                                                     (Or.elim (And.left (And.right q387)) q391 q566 :)
                                                   have q568 := RankCircuits.Cash.Proof.preL (zone r) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q331)
                                                   have q569 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q568 rfl
                                                   have q571 := fun (q328 : RankCircuits.Cash.L.D q332 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q569 _ _ _ (RankCircuits.Cash.L.refute _ _ q385)
                                                     (RankCircuits.Cash.L.refute _ _ q567) q328 (@Eq.refl Bool true)
                                                   have q572 := @RankCircuits.Cash.Rules.div_rule ℝ q2 (zone r) q329
                                                   have q573 := Eq.trans q572 (@RankCircuits.Cash.Proof.normMul ℝ _ _ q330 q334 _ q332 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (zone r)) (@RankCircuits.Cash.Proof.normAtom ℝ _ q330) q569)
                                                   have q574 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (row r) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q575 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (row r)) q574
                                                   have q576 := @RankCircuits.Cash.Proof.aj ℝ q2 q332 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (row r) 1 RankCircuits.Cash.Proof.eps))
                                                   have q577 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q573 q575 q576
                                                   have q578 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q577 (@row_eq qi1 r)
                                                   have q579 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q332
                                                   have q580 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (row r) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q581 := @RankCircuits.Cash.Proof.left1 ℝ _ q332 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                                     (row r) 1 RankCircuits.Cash.Proof.eps)) q326 RankCircuits.Cash.Proof.z q332 q580 (@RankCircuits.Cash.Proof.azr ℝ q2 q332)
                                                   let q582 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q326) 1 RankCircuits.Cash.Proof.eps
                                                   have q583 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q582 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q584 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q332) 1 RankCircuits.Cash.Proof.eps)
                                                   have q585 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q583 (@RankCircuits.Cash.Proof.azr ℝ q2 q584)
                                                   have q586 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q584 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q582))
                                                   have q588 := fun (q325 : RankCircuits.Cash.L.D q326 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q579 q327 q581 q585 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q571) q325
                                                     (RankCircuits.Cash.L.packD _ _ q578) q586 (@Eq.refl Bool true)
                                                   have q590 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q318)
                                                   have q596 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ q318 _ _
                                                     (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ q304 _ (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q304))
                                                     (@RankCircuits.Cash.Proof.both ℝ _ _ q304 _ _ _ _ _ q27 q307 q29)) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                                   have q598 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q27 q307 q29
                                                   have q600 := @RankCircuits.Cash.Proof.ajs ℝ q2 q304 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                   have q603 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q69)
                                                   have q609 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 ((Stage.e qi1).d)
                                                   have q610 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q68 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q68) q81
                                                     (@RankCircuits.Cash.Proof.azr ℝ _ _)) q609
                                                   have q611 := RankCircuits.Cash.L.negD _ _ 5 q93 (RankCircuits.Cash.L.packD _ _ q610)
                                                   have q612 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q91 q92 q611
                                                   have q615 := fun (q608 : q69 < 0) => have q613 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q89 q608 :); have q614 := (RankCircuits.Cash.L.intersect _ 1 _
                                                     (RankCircuits.Cash.L.packD _ _ q613) q612 :); (RankCircuits.Cash.L.botD _ q614 :)
                                                   have q616 := fun (q602 : RankCircuits.Cash.L.D q78 2) => have q607 := (fun (q604 : 0 ≤ q70) =>
                                                     have q605 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q82 q604 :); have q606 := (RankCircuits.Cash.L.intersect _ 5 _
                                                     (RankCircuits.Cash.L.packD _ _ q605) q602 :); (RankCircuits.Cash.L.botD _ q606 :) :); (Or.elim q603 q607 q615 :)
                                                   have q618 := fun (q601 : RankCircuits.Cash.L.D q304 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q305 q75 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q304 q78 _ q304 q266
                                                     (@RankCircuits.Cash.Proof.azl ℝ _ q304)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q274 (@RankCircuits.Cash.Proof.azr ℝ _ _)) _ _ 5 _ q601 (RankCircuits.Cash.L.refute _ _ q616)
                                                     (RankCircuits.Cash.L.negD _ _ 6 q311 q309) (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                                                   have q620 := fun (q599 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q304) 6) =>
                                                     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ (@RankCircuits.Cash.L.linkGiven ℝ _ _ q318 _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ q304 _ (@RankCircuits.Cash.Proof.normOne ℝ q2)
                                                     (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q304)) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q54 q600 (@RankCircuits.Cash.Proof.azr ℝ _ _) _ 1 _ _ q599
                                                     (RankCircuits.Cash.L.packD _ _ q25) (RankCircuits.Cash.L.refute _ _ q618) (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                                                   have q621 := RankCircuits.Cash.L.negD _ _ _ q598 (RankCircuits.Cash.L.refute _ _ q620)
                                                   have q623 := fun (q595 : q318 ≤ 0) => have q597 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q596 q595 :); have q622 := (RankCircuits.Cash.L.intersect _ 5 2
                                                     (RankCircuits.Cash.L.packD _ _ q597) q621 :); (RankCircuits.Cash.L.botD _ q622 :)
                                                   have q624 := fun (q589 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q320) 6) => have q594 := (fun (q591 : 0 < q319) =>
                                                     have q592 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q319 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q319) q81
                                                     (@RankCircuits.Cash.Proof.azr ℝ _ _)) q591 :); have q593 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q592) q589 :); (RankCircuits.Cash.L.botD _ q593 :) :);
                                                     (Or.elim (And.left (And.right q590)) q594 q623 :)
                                                   have q626 := fun (q317 : RankCircuits.Cash.L.D q322 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q324 _ _ _ (RankCircuits.Cash.L.refute _ _ q588)
                                                     (RankCircuits.Cash.L.refute _ _ q624) q317 (@Eq.refl Bool true)
                                                   have q627 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q298 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q628 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (side r)) q627
                                                   have q629 := @RankCircuits.Cash.Proof.ajs ℝ q2 q322 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q298)
                                                   have q630 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ q322 (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q318) (@RankCircuits.Cash.Proof.normMul ℝ _ _ q319 q326 _ q322
                                                     (@RankCircuits.Cash.Proof.normAtom ℝ q2 (row r)) (@RankCircuits.Cash.Proof.normAtom ℝ _ q319) q324)) q628 q629
                                                   have q631 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q630 (@side_eq qi1 r)
                                                   have q632 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q298 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q633 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q321 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q634 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q298) q322 q315 (RankCircuits.Cash.Proof.leaf
                                                     ⟨0, 1, 0⟩ q321) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q632 q633 q29
                                                   have q635 := RankCircuits.Cash.L.negD _ _ 4 q634 (RankCircuits.Cash.L.packD _ _ q631)
                                                   have q636 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q321 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q637 := @RankCircuits.Cash.Proof.both ℝ _ q315 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q321) (RankCircuits.Cash.Proof.leaf
                                                     ⟨0, 1, 0⟩ q298) q322 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q627 q636 q29
                                                   have q638 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q322
                                                   have q639 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q298) q322 q315 RankCircuits.Cash.Proof.z q322 q632 (@RankCircuits.Cash.Proof.azl ℝ q2 q322)
                                                   let q640 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q315) 1 RankCircuits.Cash.Proof.eps
                                                   have q641 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q640 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q642 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q322) 1 RankCircuits.Cash.Proof.eps)
                                                   have q643 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q641 (@RankCircuits.Cash.Proof.azr ℝ q2 q642)
                                                   have q644 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q642 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q640))
                                                   have q646 := fun (q314 : RankCircuits.Cash.L.D q315 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q638 q316 q639 q643 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q626) q314
                                                     (RankCircuits.Cash.L.negD _ _ 4 q637 q635) q644 (@Eq.refl Bool true)
                                                   have q648 := fun (q297 : RankCircuits.Cash.L.D q300 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q302 _ _ _ (RankCircuits.Cash.L.refute _ _ q313)
                                                     (RankCircuits.Cash.L.refute _ _ q646) q297 rfl
                                                   have q649 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q300 _ _
                                                     (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ q304 q315 q300 (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ q2 (side r)) q302) q291
                                                     (@RankCircuits.Cash.Proof.ajs ℝ _ q300 _)) (@span_eq qi1 r)
                                                   have q650 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q289 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q651 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q299 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q652 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q650 q651 q29
                                                   have q653 := RankCircuits.Cash.L.negD _ _ 4 q652 (RankCircuits.Cash.L.packD _ _ q649)
                                                   have q654 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q299 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q655 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q290 q654 q29
                                                   have q656 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q300
                                                   have q657 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Real.log (span r))
                                                   have q658 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (span r)) q657
                                                   have q659 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q289) q300 q296 RankCircuits.Cash.Proof.z q300 q650 (@RankCircuits.Cash.Proof.azl ℝ q2 q300)
                                                   have q660 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log (span r)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q661 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q300) 1 RankCircuits.Cash.Proof.eps)
                                                   have q662 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q660 (@RankCircuits.Cash.Proof.azr ℝ q2 q661)
                                                   have q663 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q661 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log
                                                     (span r)) 1 RankCircuits.Cash.Proof.eps)))
                                                   have q665 := fun (q295 : RankCircuits.Cash.L.D q296 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q656 q658 q659 q662 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q648) q295
                                                     (RankCircuits.Cash.L.negD _ _ 4 q655 q653) q663 (@Eq.refl Bool true)
                                                   have q666 := RankCircuits.Cash.L.negD _ _ _ q290 (RankCircuits.Cash.L.refute _ _ q665)
                                                   have q668 := fun (q288 : span r ≤ 0) => have q294 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q293 q288 :); have q667 := (RankCircuits.Cash.L.intersect _ 5 2
                                                     (RankCircuits.Cash.L.packD _ _ q294) q666 :); (RankCircuits.Cash.L.botD _ q667 :)
                                                   have q669 := fun (q282 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8) 6) => have q287 := (fun (q284 : 0 < (span r)⁻¹) =>
                                                     have q285 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q81
                                                     (@RankCircuits.Cash.Proof.azr ℝ _ _)) q284 :); have q286 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q285) q282 :); (RankCircuits.Cash.L.botD _ q286 :) :);
                                                     (Or.elim (And.left (And.right q283)) q287 q668 :)
                                                   have q671 := fun (q6 : RankCircuits.Cash.L.D q9 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q11 _ _ _ (RankCircuits.Cash.L.refute _ _ q281) (RankCircuits.Cash.L.refute _ _ q669) q6 rfl
                                                   let q673 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q3
                                                   have q674 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q673
                                                   have q675 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q3) rfl
                                                   let q678 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (T r)) 1 RankCircuits.Cash.Proof.eps
                                                   let q679 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q678
                                                   let q681 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (T r)) 1 q289)
                                                   have q682 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (T r))
                                                   have q683 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q682 q81 (@RankCircuits.Cash.Proof.azr ℝ q2 q679)
                                                   have q684 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q683 (@RankCircuits.Cash.Rules.natNonneg ℝ q2 (T r))
                                                   have q685 := @RankCircuits.Cash.L.packD ℝ _ q679 RankCircuits.Cash.Proof.Kind.ge q684
                                                   have q688 := @RankCircuits.Cash.Proof.normAtom ℝ q2 ((span r)⁻¹)
                                                   have q689 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q690 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                                   have q691 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q688 q689) q690
                                                   have q695 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q9
                                                   have q696 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q697 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q696 (@RankCircuits.Cash.Proof.azr ℝ q2 q9)
                                                   have q699 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q679
                                                   have q700 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (target r)
                                                   have q701 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q678 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q702 := @RankCircuits.Cash.Proof.ajs ℝ q2 q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q678)
                                                   have q703 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q700 (RankCircuits.Cash.Proof.normNeg _ _ _ q682 q701) q702
                                                   have q704 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q703 (And.right (@T_rule qi1 r))
                                                   have q705 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q678 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q706 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q707 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q705 q706 q29
                                                   have q708 := RankCircuits.Cash.L.negD _ _ 5 q707 (RankCircuits.Cash.L.packD _ _ q704)
                                                   have q709 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q701 q696 q29
                                                   have q710 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q705 (@RankCircuits.Cash.Proof.azl ℝ q2 q4)
                                                   let q711 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q679) 1 RankCircuits.Cash.Proof.eps
                                                   have q712 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q711 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q713 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4) 1 RankCircuits.Cash.Proof.eps
                                                   have q714 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q713)
                                                   have q715 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q712 q714
                                                   have q716 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q711 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q717 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q713 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q718 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q711
                                                   let q719 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q713
                                                   have q720 := @RankCircuits.Cash.Proof.both ℝ _ q718 q719 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q711) (RankCircuits.Cash.Proof.leaf
                                                     ⟨1, 0, 0⟩ q713) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q716 q717 q29
                                                   have q721 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q718 q719)
                                                   have q723 := fun (q698 : RankCircuits.Cash.L.D q4 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q5 q699 q710 q715 _ 5 5 7 q698 q685 (RankCircuits.Cash.L.negD _ _ 6 q709 q708)
                                                     (RankCircuits.Cash.L.negD _ _ _ q720 q721) (@Eq.refl Bool true)
                                                   have q724 := @RankCircuits.Cash.Proof.aj ℝ q2 q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                                   have q725 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ q9 (@RankCircuits.Cash.Rules.div_rule ℝ _ _ _) (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ _ _ q9
                                                     (@RankCircuits.Cash.Proof.normMul ℝ _ q7 _ q18 q65 _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q7) q258 q15) q688 q11)) (RankCircuits.Cash.Proof.normNeg _ _ _ q700 q706) q724
                                                   have q726 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q725 (@target_eq qi1 r)
                                                   let q727 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q9) 1 RankCircuits.Cash.Proof.eps)
                                                   have q728 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q717 (@RankCircuits.Cash.Proof.azr ℝ q2 q727)
                                                   have q729 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q727 q719)
                                                   have q731 := fun (q694 : RankCircuits.Cash.L.D q9 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q695 q5 q697 q728 _ _ 4 _ q694 (RankCircuits.Cash.L.refute _ _ q723)
                                                     (RankCircuits.Cash.L.packD _ _ q726) q729 (@Eq.refl Bool true)
                                                   have q733 := fun (q693 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8) 2) => RankCircuits.Cash.L.Product.conflict _ _ _ q11 _ _ _
                                                     (RankCircuits.Cash.L.refute _ _ q281) q693 (RankCircuits.Cash.L.refute _ _ q731) rfl
                                                   have q734 := RankCircuits.Cash.L.negD _ _ _ q689 (RankCircuits.Cash.L.refute _ _ q733)
                                                   have q736 := fun (q687 : (span r)⁻¹ < 0) => have q692 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q691 q687 :);
                                                     have q735 := (RankCircuits.Cash.L.intersect _ 1 6 (RankCircuits.Cash.L.packD _ _ q692) q734 :); (RankCircuits.Cash.L.botD _ q735 :)
                                                   have q738 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (span r)) q81 (@RankCircuits.Cash.Proof.azr ℝ q2 q296)
                                                   have q743 := fun (q686 : RankCircuits.Cash.L.D q296 2) => have q741 := (fun (q737 : 0 ≤ span r) =>
                                                     have q739 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q738 q737 :); have q740 := (RankCircuits.Cash.L.intersect _ 5 _
                                                     (RankCircuits.Cash.L.packD _ _ q739) q686 :); (RankCircuits.Cash.L.botD _ q740 :) :); (Or.elim (And.left (And.right (And.right q283))) q736 q741 :)
                                                   have q744 := RankCircuits.Cash.Proof.preL (Nat.cast (T r)) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q289)
                                                   have q745 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q744 rfl
                                                   have q747 := fun (q680 : RankCircuits.Cash.L.D q681 2) => RankCircuits.Cash.L.Product.conflict _ _ _ q745 5 _ _ q685 (RankCircuits.Cash.L.refute _ _ q743) q680 (@Eq.refl Bool true)
                                                   have q749 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q681
                                                   let q750 := RankCircuits.Cash.Proof.pre (field r) 1 RankCircuits.Cash.Proof.eps
                                                   have q751 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q750)
                                                   have q752 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q750 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q753 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q752 (@RankCircuits.Cash.Proof.azr ℝ q2 q681)
                                                   have q754 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q750 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q755 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (field r)) q754
                                                   have q756 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q750)
                                                   have q757 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q755 q756
                                                   have q760 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q681 _ _
                                                     (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ q679 q296 q681 q682 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (span r)) q745) q755 (@RankCircuits.Cash.Proof.aj ℝ _ q681 _)) (@field_eq qi1 r)
                                                   let q761 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q750)) 1 RankCircuits.Cash.Proof.eps
                                                   have q762 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q761 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q763 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q681) 1 RankCircuits.Cash.Proof.eps
                                                   have q764 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q763)
                                                   have q765 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q762 q764
                                                   have q766 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q761 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q767 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q763 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q768 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q761) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q763) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q761)
                                                     (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q763) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q766 q767 q29
                                                   have q769 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q761) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q763))
                                                   have q775 := @RankCircuits.Cash.Rules.div_rule ℝ q2 (target r) 2
                                                   have q776 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q700 q36 q675
                                                   have q777 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                   have q778 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q775 q776) q777
                                                   have q779 := @RankCircuits.Cash.Proof.aj ℝ q2 q679 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q3)
                                                   have q780 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q682 q778 q779
                                                   have q781 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q780 (And.left (@T_rule qi1 r))
                                                   have q782 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                   have q783 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q701 q782 q29
                                                   have q784 := RankCircuits.Cash.L.negD _ _ 5 q783 (RankCircuits.Cash.L.packD _ _ q781)
                                                   have q785 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q705 (@RankCircuits.Cash.Proof.azl ℝ q2 q673)
                                                   let q786 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q673) 1 RankCircuits.Cash.Proof.eps
                                                   have q787 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q786)
                                                   have q788 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q712 q787
                                                   have q789 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q786 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q790 := @RankCircuits.Cash.Proof.both ℝ _ q718 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q786) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q711) (RankCircuits.Cash.Proof.leaf
                                                     ⟨1, 0, 0⟩ q786) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q716 q789 q29
                                                   have q791 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q718 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q786))
                                                   have q796 := fun (q1 : ¬0 < field r) => have q758 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q757 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                                     have q759 := (RankCircuits.Cash.L.negD _ _ 5 q752 (RankCircuits.Cash.L.packD _ _ q758) :); have q771 := (fun (q748 : RankCircuits.Cash.L.D q681 1) =>
                                                     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q749 q751 q753 q765 _ 6 4 7 q748 q759 (RankCircuits.Cash.L.packD _ _ q760) (RankCircuits.Cash.L.negD _ _ _ q768 q769)
                                                     (@Eq.refl Bool true) :); have q772 := (RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q747) (RankCircuits.Cash.L.refute _ _ q771) :); have q774 := (fun
                                                     (q677 : RankCircuits.Cash.L.D q679 (nat_lit 3)) => RankCircuits.Cash.L.Product.conflict _ _ _ q745 _ _ _ q677 (RankCircuits.Cash.L.refute _ _ q665) q772 (@Eq.refl Bool true) :);
                                                     have q793 := (fun (q672 : RankCircuits.Cash.L.D q4 1) => have q676 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q22 q675 q672 :);
                                                     (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q674 q699 q785 q788 _ _ 6 7 q676 (RankCircuits.Cash.L.refute _ _ q774) q784 (RankCircuits.Cash.L.negD _ _ _ q790 q791)
                                                     (@Eq.refl Bool true) :) :); have q794 := (RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q793) (RankCircuits.Cash.L.refute _ _ q723) :);
                                                     (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) q5 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q4 _ _
                                                        (@RankCircuits.Cash.Proof.cLeaf ℝ _ q3 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                        (@RankCircuits.Cash.Proof.azr ℝ _ _)) _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q671) q794 (RankCircuits.Cash.L.packD _ _ q726) q729 rfl :)
                                                   exact Classical.byContradiction q796)) (not_lt.mp p)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := y - (ymid r t + span r / 2)
     have q5 := @RankCircuits.Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (y - ymid r v)
     have q8 := fun (q1 : ¬1 * q3 + Housing.Env.margin (Stage.e qi1) * span r / 2 ≤ 0 * q3) => have q4 : ((0 * q3) : ℝ) < (1 * q3 + Housing.Env.margin (Stage.e qi1) * span r / 2) := ((not_le.mp q1) :);
       have q6 : ((y - ymid r v) : ℝ) ≤ (|y - ymid r v|) := ((And.left (And.right q5)) :); (lt_irrefl _ (by linear_combination h + q4 + e + q6 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q8)

theorem yTone_dom (u t) (h : |y-r.ymid v| ≤ (1-p.e.margin)*r.span/2) :
    r.yTone u t y ≤ r.yTone v t y := by
  by_cases ne : t < u ↔ t < v
  · unfold yTone
    rw [ne]
  · exact (le_add_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                       let q3 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (zone r) 1 RankCircuits.Cash.Proof.eps)
                                       have q4 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q3
                                       let q6 := RankCircuits.Cash.Proof.pre (Rise.h r) 1 RankCircuits.Cash.Proof.eps
                                       let q7 := RankCircuits.Cash.Proof.pre (Stage.band p) 1 q6
                                       let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                       have q9 := RankCircuits.Cash.Proof.preL (Stage.band p) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q6)
                                       have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
                                       let q12 := RankCircuits.Cash.Proof.pre (Stage.band p) 1 RankCircuits.Cash.Proof.eps
                                       let q13 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                       have q14 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q13
                                       have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                       have q16 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.azl ℝ q2 q13)
                                       have q17 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl
                                       have q18 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                       have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q18 rfl
                                       have q20 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                       have q21 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q17 q19 (RankCircuits.Cash.L.packD _ _ q20)
                                       have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q12 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q24 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                       have q25 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q22 q23 q24
                                       have q26 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                                       have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q28 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q15 q27 q24
                                       have q29 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Stage.band p)
                                       have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q18 rfl
                                       have q32 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q31
                                       have q33 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q32 q19
                                       have q34 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 1 2) q33
                                       have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                       have q36 := @RankCircuits.Cash.Proof.ajs ℝ q2 q13 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps)
                                       have q37 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q29 (RankCircuits.Cash.Proof.normNeg _ _ _ q34 q35) q36
                                       have q38 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q37 (And.left (Stage.band_rule p))
                                       have q39 := RankCircuits.Cash.L.negD _ _ 5 q28 (RankCircuits.Cash.L.packD _ _ q38)
                                       have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                                       have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q12) rfl
                                       have q42 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q12)
                                       have q43 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q40 q41 q42
                                       have q44 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q26 q43 q39
                                       have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q18 rfl
                                       have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q12) rfl
                                       have q47 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q13
                                       have q48 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q45 q46 q47
                                       have q49 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q17 q48 (RankCircuits.Cash.L.negD _ _ _ q25 q44)
                                       have q50 := @RankCircuits.Cash.L.linkOne ℝ q2 RankCircuits.Cash.L.Rules.realLaw
                                       have q51 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                       have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q53 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q50 q51 q17 q26 q40 q52
                                       have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       let q55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q13) 1 RankCircuits.Cash.Proof.eps)
                                       have q56 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q54 (@RankCircuits.Cash.Proof.azl ℝ q2 q55)
                                       have q57 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q55)
                                       have q59 := fun (q11 : RankCircuits.Cash.L.D q13 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q14 q53 q16 q56 _ _ _ _ q11 q21 q49 q57 (@Eq.refl Bool true)
                                       let q61 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                       have q62 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q61
                                       have q63 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.azl ℝ q2 q61)
                                       have q64 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q6 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q65 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q22 q64 q24
                                       have q66 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q67 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q15 q66 q24
                                       have q68 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q61 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                         (RankCircuits.Cash.Proof.normNeg _ _ _ q34 q35) (@RankCircuits.Cash.Proof.ajs ℝ _ q61 _)) (And.left (@h_rule p r))
                                       have q69 := RankCircuits.Cash.L.negD _ _ 5 q67 (RankCircuits.Cash.L.packD _ _ q68)
                                       have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q6) rfl
                                       have q71 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q6)
                                       have q72 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q40 q70 q71
                                       have q73 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q26 q72 q69
                                       have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q6) rfl
                                       have q75 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q61
                                       have q76 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q45 q74 q75
                                       have q77 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q17 q76 (RankCircuits.Cash.L.negD _ _ _ q65 q73)
                                       have q79 := fun (q60 : RankCircuits.Cash.L.D q61 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q62 q53 q63 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q54
                                         (@RankCircuits.Cash.Proof.azl ℝ _ _)) _ _ _ _ q60 q21 q77 (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                                       have q81 := fun (q5 : RankCircuits.Cash.L.D q8 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q10 _ _ _ (RankCircuits.Cash.L.refute _ _ q59) (RankCircuits.Cash.L.refute _ _ q79) q5 rfl
                                       let q84 : ℝ := Nat.cast (Stage.K p)
                                       let q85 := q84⁻¹
                                       let q86 := RankCircuits.Cash.Proof.pre q85 1 RankCircuits.Cash.Proof.eps
                                       have q87 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q84)
                                       have q93 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre q84 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q94 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q84) q93
                                       have q95 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q84 1 RankCircuits.Cash.Proof.eps))
                                       have q96 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q94 q95
                                       have q98 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (Stage.K p)
                                       have q99 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q84 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q84)
                                         (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q24) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q98
                                       have q100 := RankCircuits.Cash.L.negD _ _ 5 q93 (RankCircuits.Cash.L.packD _ _ q99)
                                       have q102 := fun (q92 : q84 < 0) => have q97 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q96 q92 :); have q101 := (RankCircuits.Cash.L.intersect _ 1 6
                                         (RankCircuits.Cash.L.packD _ _ q97) q100 :); (RankCircuits.Cash.L.botD _ q101 :)
                                       have q103 := fun (q83 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q86) 2) => have q91 := (fun (q88 : 0 ≤ q85) =>
                                         have q89 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q85 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q85)
                                         (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q24) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q88 :); have q90 := (RankCircuits.Cash.L.intersect _ 5 _
                                         (RankCircuits.Cash.L.packD _ _ q89) q83 :); (RankCircuits.Cash.L.botD _ q90 :) :); (Or.elim q87 q91 q102 :)
                                       let q105 := RankCircuits.Cash.Proof.pre (zone r) 1 q86
                                       let q106 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q105
                                       have q107 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q106
                                       let q108 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (row r) 1 RankCircuits.Cash.Proof.eps)
                                       have q109 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q108
                                       have q110 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (row r) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q111 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                         (row r) 1 RankCircuits.Cash.Proof.eps)) q106 q108 RankCircuits.Cash.Proof.z q106 q110 (@RankCircuits.Cash.Proof.azl ℝ q2 q106)
                                       let q114 := 1 + Rise.t r
                                       let q115 := q114⁻¹
                                       let q116 := RankCircuits.Cash.Proof.pre q115 1 RankCircuits.Cash.Proof.eps
                                       have q117 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q114)
                                       let q123 := RankCircuits.Cash.Proof.pre (Rise.t r) 1 RankCircuits.Cash.Proof.eps
                                       have q124 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q123 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q125 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q22 q124 q24
                                       have q126 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q125
                                       have q127 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q123))
                                       have q128 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q126 q127
                                       let q131 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q123
                                       have q132 := @RankCircuits.Cash.Proof.ajs ℝ q2 q131 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                       have q134 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q131
                                       have q135 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                       let q136 : ℝ := 100 * Nat.cast (Stage.e p).d
                                       let q137 := q136⁻¹
                                       have q138 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Stage.e p).d)
                                       let q139 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Stage.e p).d) 1 RankCircuits.Cash.Proof.eps
                                       have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q139) rfl
                                       have q141 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 100) q138 q140
                                       have q142 := RankCircuits.Cash.Proof.invOther _ _ _ _ q141 q141 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q137)
                                       have q143 := RankCircuits.Cash.L.linkGiven _ _ _ q142 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                       let q145 := RankCircuits.Cash.Proof.pre q137 1 RankCircuits.Cash.Proof.eps
                                       have q146 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q136)
                                       have q152 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q139 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
                                       have q153 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ q139)
                                       have q154 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q141 q152) q153
                                       have q156 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨100, 0, 0⟩) rfl
                                       have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q139) rfl
                                       have q158 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q139 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q159 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 ((Stage.e p).d)
                                       have q160 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ q138 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                                         (@RankCircuits.Cash.Proof.normZero ℝ q2) q24) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q159
                                       have q161 := RankCircuits.Cash.L.negD _ _ 5 q158 (RankCircuits.Cash.L.packD _ _ q160)
                                       have q162 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q156 q157 q161
                                       have q164 := fun (q151 : q136 < 0) => have q155 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q154 q151 :); have q163 := (RankCircuits.Cash.L.intersect _ 1 _
                                         (RankCircuits.Cash.L.packD _ _ q155) q162 :); (RankCircuits.Cash.L.botD _ q163 :)
                                       have q165 := fun (q144 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q145) 2) => have q150 := (fun (q147 : 0 ≤ q137) =>
                                         have q148 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q137 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q137)
                                         (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q24) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q147 :); have q149 := (RankCircuits.Cash.L.intersect _ 5 _
                                         (RankCircuits.Cash.L.packD _ _ q148) q144 :); (RankCircuits.Cash.L.botD _ q149 :) :); (Or.elim q146 q150 q164 :)
                                       have q166 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Rise.t r)
                                       have q167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q145) (@Eq.refl Bool true)
                                       have q168 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q137 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q145) (RankCircuits.Cash.Proof.leaf
                                         ⟨1, 0, 0⟩ q145) (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.normAtom ℝ q2 q137) q167
                                       have q169 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 1 q136) q168
                                       have q170 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q145 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q171 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q136) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q145) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q145) q169 q170
                                       have q172 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q166 q171 (@RankCircuits.Cash.Proof.ajs ℝ _ q131 _)
                                       have q173 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q172 (And.left (@t_rule p r))
                                       have q174 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q145 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q175 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q145) q131 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q145) (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ q123) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q174 q124 q24
                                       have q176 := RankCircuits.Cash.L.negD _ _ 5 q175 (RankCircuits.Cash.L.packD _ _ q173)
                                       have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q123 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q178 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q170 q177 q24
                                       have q179 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q174 (@RankCircuits.Cash.Proof.azl ℝ q2 q131)
                                       let q180 := RankCircuits.Cash.Proof.pre (Real.log q136⁻¹) 1 RankCircuits.Cash.Proof.eps
                                       have q181 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q180 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q182 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q131) 1 RankCircuits.Cash.Proof.eps)
                                       have q183 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q181 (@RankCircuits.Cash.Proof.azr ℝ q2 q182)
                                       have q184 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q182 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q180))
                                       have q186 := fun (q133 : RankCircuits.Cash.L.D q131 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q134 q143 q179 q183 _ _ 5 _ q133 (RankCircuits.Cash.L.refute _ _ q165)
                                         (RankCircuits.Cash.L.negD _ _ 6 q178 q176) q184 (@Eq.refl Bool true)
                                       have q188 := fun (q130 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q131) 6) =>
                                         RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ (@RankCircuits.Cash.L.linkGiven ℝ _ _ q114 _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ q131 _ (@RankCircuits.Cash.Proof.normOne ℝ q2)
                                         (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q131)) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q50 q132 (@RankCircuits.Cash.Proof.azr ℝ _ _) _ 1 _ _ q130
                                         (RankCircuits.Cash.L.packD _ _ q20) (RankCircuits.Cash.L.refute _ _ q186) (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                                       have q189 := RankCircuits.Cash.L.negD _ _ _ q125 (RankCircuits.Cash.L.refute _ _ q188)
                                       have q191 := fun (q122 : q114 ≤ 0) => have q129 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q128 q122 :); have q190 := (RankCircuits.Cash.L.intersect _ 5 2
                                         (RankCircuits.Cash.L.packD _ _ q129) q189 :); (RankCircuits.Cash.L.botD _ q190 :)
                                       have q192 := fun (q113 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q116) 6) => have q121 := (fun (q118 : 0 < q115) =>
                                         have q119 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q115 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q115)
                                         (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q24) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q118 :); have q120 := (RankCircuits.Cash.L.intersect _ 1 _
                                         (RankCircuits.Cash.L.packD _ _ q119) q113 :); (RankCircuits.Cash.L.botD _ q120 :) :); (Or.elim (And.left (And.right q117)) q121 q191 :)
                                       let q194 := RankCircuits.Cash.Proof.pre (row r) 1 q116
                                       let q195 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q194
                                       have q196 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q195
                                       let q197 := RankCircuits.Cash.Proof.pre (side r) 1 RankCircuits.Cash.Proof.eps
                                       let q198 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q197
                                       have q199 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q198
                                       have q200 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q197 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q201 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q197) q195 q198 RankCircuits.Cash.Proof.z q195 q200 (@RankCircuits.Cash.Proof.azl ℝ q2 q195)
                                       have q203 := RankCircuits.Cash.Proof.preL (Rise.t r) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q197)
                                       have q204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q203 rfl
                                       let q207 := RankCircuits.Cash.Proof.pre (Rise.t r) 1 q197
                                       let q208 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q207
                                       have q209 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q208
                                       let q210 := RankCircuits.Cash.Proof.pre (span r) 1 RankCircuits.Cash.Proof.eps
                                       let q211 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q210
                                       have q212 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q211
                                       have q213 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q210 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q214 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q210) q208 q211 RankCircuits.Cash.Proof.z q208 q213 (@RankCircuits.Cash.Proof.azl ℝ q2 q208)
                                       let q217 := Housing.Env.margin (Stage.e p)
                                       let q218 := RankCircuits.Cash.Proof.pre q217 1 RankCircuits.Cash.Proof.eps
                                       let q219 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q218
                                       have q220 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q219
                                       let q222 := (Stage.e p).s
                                       let q223 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q222 100 RankCircuits.Cash.Proof.eps)
                                       have q224 := RankCircuits.Cash.Proof.preB q222 _ _ _ 50 50 q18
                                       have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q224 rfl
                                       have q227 := RankCircuits.Cash.Proof.preB q222 _ _ _ 25 25 q18
                                       have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q227 rfl
                                       have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q222 _ _ _ 24 1 q18) rfl
                                       have q232 := RankCircuits.Cash.Proof.preB q222 _ _ _ 12 12 q18
                                       have q233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q232 rfl
                                       have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q222 _ _ _ 6 6 q18) rfl
                                       have q237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q222 _ _ _ 3 3 q18) rfl
                                       have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q222 _ _ _ 2 1 q18) rfl
                                       have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q222 _ _ _ 1 1 q18) rfl
                                       have q242 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q222 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q222)
                                         (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q24) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (Stage.s_rule p))
                                       have q244 := fun (q240 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q222 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q241 1 1 _ (RankCircuits.Cash.L.packD _ _ q242) (RankCircuits.Cash.L.packD _ _ q242) q240 rfl
                                       have q246 := fun (q238 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q222 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q239 _ 1 _ (RankCircuits.Cash.L.refute _ _ q244) (RankCircuits.Cash.L.packD _ _ q242) q238 rfl
                                       have q248 := fun (q236 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q222 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q237 _ _ _ (RankCircuits.Cash.L.refute _ _ q246) (RankCircuits.Cash.L.refute _ _ q246) q236 rfl
                                       have q250 := fun (q234 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q222 12 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q235 _ _ _ (RankCircuits.Cash.L.refute _ _ q248) (RankCircuits.Cash.L.refute _ _ q248) q234 rfl
                                       have q252 := fun (q231 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q222 24 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q233 _ _ _ (RankCircuits.Cash.L.refute _ _ q250) (RankCircuits.Cash.L.refute _ _ q250) q231 rfl
                                       have q254 := fun (q229 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q222 25 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q230 _ 1 _ (RankCircuits.Cash.L.refute _ _ q252) (RankCircuits.Cash.L.packD _ _ q242) q229 rfl
                                       have q256 := fun (q226 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q222 50 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q228 _ _ _ (RankCircuits.Cash.L.refute _ _ q254) (RankCircuits.Cash.L.refute _ _ q254) q226 rfl
                                       have q258 := fun (q221 : RankCircuits.Cash.L.D q223 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q225 _ _ _ (RankCircuits.Cash.L.refute _ _ q256) (RankCircuits.Cash.L.refute _ _ q256) q221 rfl
                                       have q259 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q222 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q222 _
                                         (@RankCircuits.Cash.Proof.normAtom ℝ _ q222)) q241) (@RankCircuits.Cash.Proof.normAtom ℝ q2 q222) q239
                                       have q260 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q259 q237
                                       have q261 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q260 q235
                                       have q262 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q261 q233
                                       have q263 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q262 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q222) q230
                                       have q264 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q263 q228
                                       have q265 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q264 q225
                                       have q266 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q218 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q267 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q217) q266
                                       have q268 := @RankCircuits.Cash.Proof.aj ℝ q2 q223 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q218)
                                       have q269 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q265 q267 q268
                                       have q270 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q269 (Stage.margin_rule p)
                                       have q271 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q223
                                       have q272 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q218 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q273 := @RankCircuits.Cash.Proof.left1 ℝ _ q223 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q218) q219 RankCircuits.Cash.Proof.z q223 q272 (@RankCircuits.Cash.Proof.azr ℝ q2 q223)
                                       let q274 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q219) 1 RankCircuits.Cash.Proof.eps
                                       have q275 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q274 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q276 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q223) 1 RankCircuits.Cash.Proof.eps
                                       have q277 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q276)
                                       have q278 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q275 q277
                                       have q279 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q274 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q280 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q276 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q281 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q274) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q276) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q274)
                                         (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q276) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q279 q280 q24
                                       have q282 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q274) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q276))
                                       have q284 := fun (q216 : RankCircuits.Cash.L.D q219 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q271 q220 q273 q278 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q258) q216
                                         (RankCircuits.Cash.L.packD _ _ q270) (RankCircuits.Cash.L.negD _ _ _ q281 q282) (@Eq.refl Bool true)
                                       let q286 := RankCircuits.Cash.Proof.pre q217 1 q210
                                       let q287 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q286
                                       let q288 := RankCircuits.Cash.Proof.pre (gap r) 1 RankCircuits.Cash.Proof.eps
                                       have q289 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q288)
                                       have q290 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q288 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q291 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q288 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q292 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (gap r)) q291
                                       have q293 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q288)
                                       have q294 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q292 q293
                                       have q297 := @RankCircuits.Cash.Rules.div_rule ℝ q2 (q217 * span r) 2
                                       have q298 := RankCircuits.Cash.Proof.preL q217 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q210)
                                       have q299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q298 rfl
                                       have q300 := @RankCircuits.Cash.Proof.normMul ℝ _ q217 (span r) q219 q211 q287 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q217) (@RankCircuits.Cash.Proof.normAtom ℝ q2 (span r)) q299
                                       have q301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q286) (@Eq.refl Bool true)
                                       let q302 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q286
                                       have q303 := @RankCircuits.Cash.Proof.normMul ℝ _ (q217 * span r) ((2)⁻¹) q287 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) q302 q300 q32 q301
                                       have q304 := @RankCircuits.Cash.Proof.aj ℝ q2 q302 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q288)
                                       have q305 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q297 q303) q292 q304
                                       have q306 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q305 (@gap_eq p r)
                                       have q307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q286) rfl
                                       have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q288) rfl
                                       have q309 := @RankCircuits.Cash.Proof.aj ℝ q2 q287 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q288)
                                       have q310 := @RankCircuits.Cash.Proof.mulL ℝ _ q302 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q288) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q287 (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 2, 0⟩ q288) (RankCircuits.Cash.Proof.node q287 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q288)) q307 q308 q309
                                       have q311 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q26 q310 (RankCircuits.Cash.L.packD _ _ q306)
                                       have q312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q288) rfl
                                       have q313 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q301 q312 q304
                                       have q314 := RankCircuits.Cash.L.posScaleD _ _ _ _ q17 q313 q311
                                       have q315 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q302
                                       have q316 := @RankCircuits.Cash.Proof.left1 ℝ _ q302 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q288) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q288) RankCircuits.Cash.Proof.z q302 q290
                                         (@RankCircuits.Cash.Proof.azr ℝ q2 q302)
                                       let q317 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q288)) 1 RankCircuits.Cash.Proof.eps
                                       have q318 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q317 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q319 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q302) 1 RankCircuits.Cash.Proof.eps
                                       have q320 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q319)
                                       have q321 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q318 q320
                                       have q323 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q317 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q324 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q319 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q325 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q317) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q319) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q317)
                                         (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q319) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q323 q324 q24
                                       have q326 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q317) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q319))
                                       have q331 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q166 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (side r)) q204
                                       have q332 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q210 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q333 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (span r)) q332
                                       have q334 := @RankCircuits.Cash.Proof.ajs ℝ q2 q208 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q210)
                                       have q335 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q331 q333 q334
                                       have q336 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q335 (@span_eq p r)
                                       have q337 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q207 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q338 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q213 q337 q24
                                       have q339 := RankCircuits.Cash.L.negD _ _ 4 q338 (RankCircuits.Cash.L.packD _ _ q336)
                                       have q340 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q207 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q341 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q332 q340 q24
                                       let q342 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q211) 1 RankCircuits.Cash.Proof.eps
                                       have q343 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q342 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q344 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q208) 1 RankCircuits.Cash.Proof.eps)
                                       have q345 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q343 (@RankCircuits.Cash.Proof.azr ℝ q2 q344)
                                       have q346 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q344 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q342))
                                       have q354 := @RankCircuits.Cash.Rules.div_rule ℝ q2 (row r) q114
                                       have q355 := @RankCircuits.Cash.Proof.preL ℝ _ (row r) RankCircuits.Cash.Proof.eps q116 q116 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q116)
                                       have q356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q355 (@Eq.refl Bool true)
                                       have q357 := @RankCircuits.Cash.Proof.normMul ℝ _ (row r) q115 q108 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q116) q195 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (row r))
                                         (@RankCircuits.Cash.Proof.normAtom ℝ q2 q115) q356
                                       have q358 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q197 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q359 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (side r)) q358
                                       have q360 := @RankCircuits.Cash.Proof.ajs ℝ q2 q195 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q197)
                                       have q361 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q354 q357) q359 q360
                                       have q362 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q361 (@side_eq p r)
                                       have q363 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q194 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q364 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q197) q195 q198 (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ q194) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q200 q363 q24
                                       have q365 := RankCircuits.Cash.L.negD _ _ 4 q364 (RankCircuits.Cash.L.packD _ _ q362)
                                       have q366 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q194 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q367 := @RankCircuits.Cash.Proof.both ℝ _ q198 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q194) (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ q197) q195 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q358 q366 q24
                                       let q368 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q198) 1 RankCircuits.Cash.Proof.eps
                                       have q369 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q368 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q370 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q195) 1 RankCircuits.Cash.Proof.eps)
                                       have q371 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q369 (@RankCircuits.Cash.Proof.azr ℝ q2 q370)
                                       have q372 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q370 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q368))
                                       have q377 := @RankCircuits.Cash.Rules.div_rule ℝ q2 (zone r) q84
                                       have q378 := RankCircuits.Cash.Proof.preL (zone r) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q86)
                                       have q379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q378 rfl
                                       have q380 := @RankCircuits.Cash.Proof.normMul ℝ _ (zone r) q85 q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q86) q106 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (zone r))
                                         (@RankCircuits.Cash.Proof.normAtom ℝ q2 q85) q379
                                       have q381 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (row r) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q382 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (row r)) q381
                                       have q383 := @RankCircuits.Cash.Proof.ajs ℝ q2 q106 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (row r) 1 RankCircuits.Cash.Proof.eps))
                                       have q384 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q377 q380) q382 q383
                                       have q385 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q384 (@row_eq p r)
                                       have q386 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q387 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (row r) 1 RankCircuits.Cash.Proof.eps)) q106 q108 (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ q105) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q110 q386 q24
                                       have q388 := RankCircuits.Cash.L.negD _ _ 4 q387 (RankCircuits.Cash.L.packD _ _ q385)
                                       have q389 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q390 := @RankCircuits.Cash.Proof.both ℝ _ q108 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q105) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                         (row r) 1 RankCircuits.Cash.Proof.eps)) q106 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q381 q389 q24
                                       let q391 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q108) 1 RankCircuits.Cash.Proof.eps
                                       have q392 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q391 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q393 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q106) 1 RankCircuits.Cash.Proof.eps)
                                       have q394 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q392 (@RankCircuits.Cash.Proof.azr ℝ q2 q393)
                                       have q395 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q393 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q391))
                                       have q400 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Rise.h r)
                                       have q401 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q29 q400 q10
                                       have q402 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (zone r) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q403 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (zone r)) q402
                                       have q404 := @RankCircuits.Cash.Proof.ajs ℝ q2 q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (zone r) 1 RankCircuits.Cash.Proof.eps))
                                       have q405 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q401 q403 q404
                                       have q406 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q405 (@zone_eq p r)
                                       have q407 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (zone r) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q408 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q409 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q407 q408 q24
                                       have q410 := RankCircuits.Cash.L.negD _ _ 4 q409 (RankCircuits.Cash.L.packD _ _ q406)
                                       have q411 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q412 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q402 q411 q24
                                       have q413 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q8
                                       have q414 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (zone r) 1 RankCircuits.Cash.Proof.eps)) q8 q3 RankCircuits.Cash.Proof.z q8 q407
                                         (@RankCircuits.Cash.Proof.azl ℝ q2 q8)
                                       let q415 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q3) 1 RankCircuits.Cash.Proof.eps
                                       have q416 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q415 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q417 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q8) 1 RankCircuits.Cash.Proof.eps
                                       have q418 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q417)
                                       have q419 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q416 q418
                                       have q420 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q415 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q421 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q417 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q422 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q415) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q417) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q415)
                                         (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q417) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q420 q421 q24
                                       have q423 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q415) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q417))
                                       have q425 := fun (q1 : ¬0 ≤ gap r) => have q295 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q294 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                         have q296 := (RankCircuits.Cash.L.negD _ _ 1 q290 (RankCircuits.Cash.L.packD _ _ q295) :); have q328 := (fun (q285 : RankCircuits.Cash.L.D q287 5) =>
                                         have q322 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q17 q301 q285 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q315 q289 q316 q321 _ 2 _ 7 q322 q296 q314
                                         (RankCircuits.Cash.L.negD _ _ _ q325 q326) (@Eq.refl Bool true) :) :); have q330 := (fun (q215 : RankCircuits.Cash.L.D q211 5) => RankCircuits.Cash.L.Product.conflict _ _ _ q299 _ _ _
                                         (RankCircuits.Cash.L.refute _ _ q284) q215 (RankCircuits.Cash.L.refute _ _ q328) (@Eq.refl Bool true) :); have q348 := (fun (q206 : RankCircuits.Cash.L.D q208 5) =>
                                         RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q209 q212 q214 q345 _ _ 4 _ q206 (RankCircuits.Cash.L.refute _ _ q330) (RankCircuits.Cash.L.negD _ _ 4 q341 q339) q346 (@Eq.refl Bool true) :);
                                         have q350 := (fun (q205 : RankCircuits.Cash.L.D q131 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q204 _ _ _ q205 (@RankCircuits.Cash.L.topD ℝ q2 q198)
                                         (RankCircuits.Cash.L.refute _ _ q348) rfl :); have q351 := (RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q350) (RankCircuits.Cash.L.refute _ _ q186) :); have q353 := (fun
                                         (q202 : RankCircuits.Cash.L.D q198 5) => RankCircuits.Cash.L.Product.conflict _ _ _ q204 _ _ _ q351 q202 (RankCircuits.Cash.L.refute _ _ q348) rfl :); have q374 := (fun
                                         (q193 : RankCircuits.Cash.L.D q195 5) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q196 q199 q201 q371 _ _ 4 _ q193 (RankCircuits.Cash.L.refute _ _ q353)
                                         (RankCircuits.Cash.L.negD _ _ 4 q367 q365) q372 (@Eq.refl Bool true) :); have q376 := (fun (q112 : RankCircuits.Cash.L.D q108 5) => RankCircuits.Cash.L.Product.conflict _ _ _ q356 _ _ _ q112
                                         (RankCircuits.Cash.L.refute _ _ q192) (RankCircuits.Cash.L.refute _ _ q374) (@Eq.refl Bool true) :); have q397 := (fun (q104 : RankCircuits.Cash.L.D q106 5) =>
                                         RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q107 q109 q111 q394 _ _ 4 _ q104 (RankCircuits.Cash.L.refute _ _ q376) (RankCircuits.Cash.L.negD _ _ 4 q390 q388) q395 (@Eq.refl Bool true) :);
                                         have q399 := (fun (q82 : RankCircuits.Cash.L.D q3 5) => RankCircuits.Cash.L.Product.conflict _ _ _ q379 _ _ _ q82 (RankCircuits.Cash.L.refute _ _ q103) (RankCircuits.Cash.L.refute _ _ q397)
                                         (@Eq.refl Bool true) :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q413 q4 q414 q419 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q81) (RankCircuits.Cash.L.refute _ _ q399)
                                                                     (RankCircuits.Cash.L.negD _ _ 4 q412 q410) (RankCircuits.Cash.L.negD _ _ _ q422 q423) (@Eq.refl Bool true) :)
                                       exact Classical.byContradiction q425))).trans (r.yTone_gap h ne)

end Rise
end OAI.NumberTheory.EllipticRank.Geo
