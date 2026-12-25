-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Housing.Cell

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

open OAI.NumberTheory.EllipticRank.Wind Set Filter

/-- Uniformly forward cone, defined by a box in a tilted frame. -/
theorem tilted {ι : Type} [Fintype ι] (f : Face ι) (c w : Mom ι)
    (hc : f c = 1) (hw : ∀ i, 0 < w i) (h : w none < c none) :
    ∃ K : Sector ι, ∀ p, p ∈ K.cone ↔
      0 ≤ f p ∧ ∀ i, |p i - f p * c i| ≤ f p * w i := by
  let P (p : Mom ι) := 0 ≤ f p ∧ ∀ i, |p i - f p * c i| ≤ f p * w i
  let S := {s | P (dir s)}
  have pol : Poly S := by
    have heq : S = side (-f) ∩ ⋂ i,
        side ((c i - w i) • f - coord i) ∩ side (coord i - (c i + w i) • f) := by
      ext s
      simp [S, P, side, abs_le]
      exact fun _ => forall_congr' fun i => by
        constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    rw [heq]
    exact .inter (.side _) (.iInter fun _ => .inter (.side _) (.side _))
  have cmp : IsCompact S := by
    let R : Slope ι := fun i =>
      (|c (some i)| + w (some i)) / (c none - w none)
    apply (isCompact_Icc (a := -R) (b := R)).of_isClosed_subset pol.isClosed
    intro s hs
    have hb (i) : |s i| ≤ R i := by
      have hi := hs.2 (some i)
      have hn := hs.2 none
      rw [dir_some] at hi
      rw [dir_none] at hn
      dsimp [R]
      have : f (dir s) ≤ (c none - w none)⁻¹ := by (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1
                                                    let q2 := DFunLike.coe f (dir s)
                                                    let q3 := c none
                                                    let q4 := w none
                                                    let q5 := q3 - q4
                                                    let q6 := q5⁻¹
                                                    let q7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                    let q8 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                                    have q9 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q8)
                                                    have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
                                                    have q11 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q10
                                                    let q12 := RankCircuits.Cash.Proof.pre q3 1 q8
                                                    have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q7) (RankCircuits.Cash.Proof.normNeg _ _ _ q11 q13) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                    have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q17 := @RankCircuits.Cash.Proof.azl ℝ q7 RankCircuits.Cash.Proof.z
                                                    let q18 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                                    let q19 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                                    have q20 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q18 (RankCircuits.Cash.Proof.leaf
                                                      ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q19 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q15 q16 q17
                                                    have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q22 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q21 q13 q17
                                                    let q23 := 1 - q2 * q3
                                                    let q24 := -q23
                                                    let q25 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q19
                                                    have q26 := @RankCircuits.Cash.Proof.normNeg ℝ _ q24 q25 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q18)
                                                      (RankCircuits.Cash.Proof.normNeg _ _ _ q14 q20) q22
                                                    let q27 := |q23|
                                                    let q28 := RankCircuits.Cash.Proof.pre q27 1 RankCircuits.Cash.Proof.eps
                                                    let q29 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                                                    have q30 := @RankCircuits.Cash.Proof.ajs ℝ q7 q29 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q18)
                                                    have q31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q27) q26 q30
                                                    let q32 := |q23|
                                                    have q33 := @And.right (0 ≤ q32) (q23 ≤ q32 ∧ q24 ≤ q32 ∧ (q32 = q23 ∨ q32 = q24)) (@RankCircuits.Cash.Rules.abs_rule ℝ q7 q23)
                                                    have q34 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q31 (And.left (And.right q33))
                                                    let q35 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                                                    have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q37 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q4) q36
                                                    let q38 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                                    have q39 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q38) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
                                                    have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q37 q39
                                                    have q41 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q40 h
                                                    let q42 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
                                                    have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q44 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q6) q43
                                                    let q45 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                                    have q46 := @RankCircuits.Cash.Proof.ajs ℝ q7 q45 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q42)
                                                    have q47 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) q44 q46
                                                    have q49 := @RankCircuits.Cash.Proof.preL ℝ _ q4 RankCircuits.Cash.Proof.eps q42 q42 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q42)
                                                    have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q49 (@Eq.refl Bool true)
                                                    have q51 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q8)
                                                    have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q51 rfl
                                                    let q53 := RankCircuits.Cash.Proof.pre q4 1 q42
                                                    let q54 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53
                                                    let q55 := RankCircuits.Cash.Proof.pre q4 1 q8
                                                    let q56 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q55
                                                    have q57 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q50 q52 (@RankCircuits.Cash.Proof.aj ℝ q7 q54 q56)
                                                    have q58 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q8)
                                                    have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
                                                    have q60 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q42)
                                                    have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q60 (@Eq.refl Bool true)
                                                    let q62 := RankCircuits.Cash.Proof.pre q3 1 q42
                                                    let q63 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q62
                                                    have q64 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q61 q59 (@RankCircuits.Cash.Proof.ajs ℝ q7 q63 q19)
                                                    let q65 := RankCircuits.Cash.Proof.node q54 q19
                                                    have q66 := @RankCircuits.Cash.Proof.aj ℝ q7 q65 (RankCircuits.Cash.Proof.node q56 q63)
                                                    have q67 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q54 q19) (@RankCircuits.Cash.Proof.aj ℝ q7 q56 q63) q66
                                                    have q68 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q57 q64 q67
                                                    have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q72 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q73 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q71 q72 q17
                                                    let q74 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q38)
                                                    have q75 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) (RankCircuits.Cash.Proof.normNeg _ _ _ q40 q73) (@RankCircuits.Cash.Proof.azl ℝ q7 q74)
                                                    have q77 := fun (q70 : q5 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q75 q70
                                                    have q79 := RankCircuits.Cash.Proof.invOther _ _ _ _ q40 q40 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q6)
                                                    have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q49 rfl
                                                    have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                                                    let q82 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53
                                                    let q83 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q62
                                                    have q84 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q80 q81 (@RankCircuits.Cash.Proof.aj ℝ q7 q82 q83)
                                                    have q85 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q40 q79 q84
                                                    have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q87 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q88 := @RankCircuits.Cash.Proof.both ℝ _ q82 q83 q54 q63 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q86 q87 q17
                                                    have q89 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q7) (RankCircuits.Cash.Proof.normNeg _ _ _ q85 q88)
                                                      (@RankCircuits.Cash.Proof.right0 ℝ _ q54 q63 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q54) (@RankCircuits.Cash.Proof.aj ℝ _ _ q63))
                                                    have q91 := fun (q78 : q5 * q5⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q89 q78
                                                    have q92 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q7 q5)
                                                    have q93 := Or.imp q77 q91 (And.right (And.right (And.right q92)))
                                                    have q96 := fun (q94 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q74) => RankCircuits.Cash.Proof.hfalse (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ q74 _ _ q94 q41
                                                      (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q36 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q38 _ _ (@Eq.refl Bool true)) q17))
                                                    have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q62) (@Eq.refl Bool true)
                                                    have q98 := @RankCircuits.Cash.Proof.epsL ℝ q7 RankCircuits.Cash.Proof.eps
                                                    have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q98 rfl
                                                    have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q53) (@Eq.refl Bool true)
                                                    have q101 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q82
                                                    let q102 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q82
                                                    have q103 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q54 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                      (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q82 q102 q99 q100 q101
                                                    have q104 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q97 (@RankCircuits.Cash.Proof.aj ℝ q7 q102 q83)
                                                    have q105 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q93 q96) q104
                                                    have q106 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q8)
                                                    have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 rfl
                                                    let q108 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q55
                                                    have q109 := @RankCircuits.Cash.Proof.normMul ℝ _ q2 q4 q45 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35) q108 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2)
                                                      (@RankCircuits.Cash.Proof.normAtom ℝ q7 q4) q107
                                                    have q110 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    let q111 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q28
                                                    have q112 := @RankCircuits.Cash.Proof.normNeg ℝ _ q27 q29 q111 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q27) q110
                                                    have q113 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q109 q112 (@RankCircuits.Cash.Proof.aj ℝ q7 q108 q111)
                                                    have q114 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q113 hn
                                                    have q115 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q105 q114 (@RankCircuits.Cash.Proof.left1 ℝ _ q102 q83 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q108 q111 q83 _ _
                                                      (@RankCircuits.Cash.Proof.aj ℝ _ q83 q111) (@RankCircuits.Cash.Proof.aj ℝ _ q108 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q102 _))
                                                    have q116 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q117 := @RankCircuits.Cash.Proof.left0 ℝ _ q54 q19 q82 RankCircuits.Cash.Proof.z q19 q116 (@RankCircuits.Cash.Proof.azl ℝ q7 q19)
                                                    have q118 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q19
                                                    have q119 := @RankCircuits.Cash.Proof.right1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q82 q65 q19 q25 q117 q118
                                                    have q120 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q121 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q122 := @RankCircuits.Cash.Proof.right0 ℝ _ q83 q111 q63 RankCircuits.Cash.Proof.z q111 q121 (@RankCircuits.Cash.Proof.azl ℝ q7 q111)
                                                    have q123 := @RankCircuits.Cash.Proof.both ℝ _ q56 q63 q108 (RankCircuits.Cash.Proof.node q83 q111) RankCircuits.Cash.Proof.z q111 q111 q120 q122 (@RankCircuits.Cash.Proof.azl ℝ q7 q111)
                                                    have q124 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q119 q123 (@RankCircuits.Cash.Proof.aj ℝ q7 q25 q111)
                                                    have q127 := fun (q1 : ¬q2 ≤ q6) => have q48 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q47 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                      have q69 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q41 q48 q68 :);
                                                      have q125 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q69 q115 q124 :);
                                                      have q126 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q34 q125 (@RankCircuits.Cash.Proof.both ℝ _ _ q29 q25 q111 _ _ _ q20 q110 q17) :);
                                                      (RankCircuits.Cash.Proof.hfalse q126 :)
                                                    exact Classical.byContradiction q127)
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       let q2 := some i
       let q3 := c q2
       let q4 := |q3|
       let q5 := w q2
       let q6 := c none - w none
       let q7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q8 := @RankCircuits.Cash.Proof.certify _ q7 RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
         (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (hw q2)
       have q9 := And.left (@RankCircuits.Cash.Rules.abs_rule ℝ q7 q3)
       have q10 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
         (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q9
       have q11 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q8 q10 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (w none) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q13 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (w none)) q12
       have q14 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (c none) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
         (w none) 1 RankCircuits.Cash.Proof.eps))
       have q15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (c none)) q13 q14
       have q16 := RankCircuits.Cash.Proof.invOther _ _ _ _ q15 q15 (@RankCircuits.Cash.Proof.normAtom ℝ q7 (q6⁻¹))
       let q17 := DFunLike.coe f (dir s)
       let q18 := RankCircuits.Cash.Proof.pre q17 1 RankCircuits.Cash.Proof.eps
       have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q20 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q17) q19
       let q21 := RankCircuits.Cash.Proof.pre q6⁻¹ 1 RankCircuits.Cash.Proof.eps
       have q22 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
       have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q16 q20 q22
       have q24 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q23 this
       have q25 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q18)
       have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q25 rfl
       have q27 := @RankCircuits.Cash.Proof.preL ℝ _ q5 RankCircuits.Cash.Proof.eps q21 q21 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q21)
       have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 (@Eq.refl Bool true)
       let q29 := RankCircuits.Cash.Proof.pre q5 1 q18
       let q30 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q29
       let q31 := RankCircuits.Cash.Proof.pre q5 1 q21
       let q32 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q31
       have q33 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q26 q28 (@RankCircuits.Cash.Proof.aj ℝ q7 q30 q32)
       have q34 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q18)
       have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q34 rfl
       have q36 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q21)
       have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 (@Eq.refl Bool true)
       let q38 := RankCircuits.Cash.Proof.pre q4 1 q18
       let q39 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q38
       let q40 := RankCircuits.Cash.Proof.pre q4 1 q21
       let q41 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q40
       have q42 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q35 q37 (@RankCircuits.Cash.Proof.aj ℝ q7 q39 q41)
       let q43 := RankCircuits.Cash.Proof.node q30 q32
       let q44 := RankCircuits.Cash.Proof.node q39 q41
       have q45 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q33 q42 (@RankCircuits.Cash.Proof.ajs ℝ q7 q43 q44)
       have q46 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q11 q24 q45
       let q48 := RankCircuits.Cash.Proof.pre |s i| 1 RankCircuits.Cash.Proof.eps
       have q49 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q50 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (|s i|)) q49
       let q51 := RankCircuits.Cash.Proof.pre (s i) 1 RankCircuits.Cash.Proof.eps
       let q52 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51
       let q53 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q48
       have q54 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (s i)) q50 (@RankCircuits.Cash.Proof.ajs ℝ q7 q52 q53)
       have q56 := fun (q47 : |s i| = s i) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q54 q47
       have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q59 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (s i)) q58
       let q60 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51
       have q61 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q59 q50 (@RankCircuits.Cash.Proof.ajs ℝ q7 q60 q53)
       have q63 := fun (q57 : |s i| = -s i) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q61 q57
       have q64 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q7 (s i))
       have q66 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q17 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q17) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
         (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@And.left _ _ hs)
       have q67 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q7 q3)
       let q68 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
       have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q70 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q69
       have q71 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q68)
       have q72 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q4) q70 q71
       have q73 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q72 (And.left q67)
       have q74 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q18)
       have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
       have q76 := RankCircuits.Cash.Proof.preL q17 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q68)
       have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q76 rfl
       let q78 := RankCircuits.Cash.Proof.pre q17 1 q68
       let q79 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q78
       let q80 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q38
       have q81 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q77 q75 (@RankCircuits.Cash.Proof.aj ℝ q7 q79 q80)
       have q82 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q66 q73 q81
       have q83 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q84 := @RankCircuits.Cash.Proof.right0 ℝ _ q39 q41 q80 RankCircuits.Cash.Proof.z q41 q83 (@RankCircuits.Cash.Proof.azl ℝ q7 q41)
       let q85 := RankCircuits.Cash.Proof.node q79 q41
       have q86 := @RankCircuits.Cash.Proof.left1 ℝ _ q79 q80 q44 q41 q85 q84 (@RankCircuits.Cash.Proof.aj ℝ q7 q79 q41)
       have q87 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q86 (@RankCircuits.Cash.Proof.aj ℝ q7 q85 q43)
       have q88 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q82 q46 q87
       have q89 := @RankCircuits.Cash.Rules.div_rule ℝ q7 (q4 + q5) q6
       have q90 := Eq.trans q89 (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ q4 q5 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q4) (@RankCircuits.Cash.Proof.normAtom ℝ _ q5)
         (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) (@RankCircuits.Cash.Proof.normAtom ℝ q7 (q6⁻¹)) (@RankCircuits.Cash.Proof.mulL ℝ _ _ _ _ q32 q41 _ q28 q37 (@RankCircuits.Cash.Proof.ajs ℝ _ q32 q41)))
       have q91 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q93 := @RankCircuits.Cash.Proof.azl ℝ q7 RankCircuits.Cash.Proof.z
       let q94 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q40
       let q95 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31
       have q96 := @RankCircuits.Cash.Proof.both ℝ _ q41 q32 q94 q95 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q91 q92 q93
       have q97 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (|s i|)) (RankCircuits.Cash.Proof.normNeg _ _ _ q90 q96) (@RankCircuits.Cash.Proof.right0 ℝ _ q94 q95 _ _ _
         (@RankCircuits.Cash.Proof.aj ℝ _ _ q94) (@RankCircuits.Cash.Proof.aj ℝ _ _ q95))
       have q99 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
       let q101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18
       let q102 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q78
       have q103 := @RankCircuits.Cash.Proof.normMul ℝ _ q17 q3 q101 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68) q102 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q17) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q100
       have q104 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (s i)) (RankCircuits.Cash.Proof.normNeg _ _ _ q103 q99) (@RankCircuits.Cash.Proof.ajs ℝ q7 q52 q79)
       have q105 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q106 := @RankCircuits.Cash.Proof.both ℝ _ q79 q52 q102 q60 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q105 q58 q93
       let q107 := s i - q17 * q3
       let q108 := RankCircuits.Cash.Proof.node q79 q52
       let q109 := RankCircuits.Cash.Proof.node q102 q60
       have q110 := @RankCircuits.Cash.Proof.normNeg ℝ _ q107 q108 q109 q104 q106
       let q111 := |q107|
       let q112 := RankCircuits.Cash.Proof.pre q111 1 RankCircuits.Cash.Proof.eps
       let q113 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q112
       have q114 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q111) q110 (@RankCircuits.Cash.Proof.ajs ℝ q7 q113 q109)
       let q115 := |q107|
       let q116 := -q107
       have q117 := @And.right (0 ≤ q115) (q107 ≤ q115 ∧ q116 ≤ q115 ∧ (q115 = q107 ∨ q115 = q116)) (@RankCircuits.Cash.Rules.abs_rule ℝ q7 q107)
       have q118 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q114 (And.left q117)
       let q119 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q48
       let q120 := RankCircuits.Cash.Proof.node q94 q60
       have q121 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q94 q60) (@RankCircuits.Cash.Proof.aj ℝ q7 q119 q120)
       let q122 := RankCircuits.Cash.Proof.node q119 q120
       have q123 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q121 (@RankCircuits.Cash.Proof.aj ℝ q7 q102 q122)
       let q124 := RankCircuits.Cash.Proof.node q95 q113
       have q125 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q102 q122) q124
       have q126 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q123 (@RankCircuits.Cash.Proof.aj ℝ q7 q95 q113) q125
       have q128 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q91 (@RankCircuits.Cash.Proof.azl ℝ q7 q60)
       have q129 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q128 (@RankCircuits.Cash.Proof.aj ℝ q7 q119 q60)
       let q130 := RankCircuits.Cash.Proof.node q119 q60
       have q131 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q105 q129 (@RankCircuits.Cash.Proof.azl ℝ q7 q130)
       have q132 := @RankCircuits.Cash.Proof.right0 ℝ _ q95 q113 q32 RankCircuits.Cash.Proof.z q113 q92 (@RankCircuits.Cash.Proof.azl ℝ q7 q113)
       let q133 := RankCircuits.Cash.Proof.node q30 q113
       have q134 := @RankCircuits.Cash.Proof.left1 ℝ _ q30 q32 q124 q113 q133 q132 (@RankCircuits.Cash.Proof.aj ℝ q7 q30 q113)
       have q135 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q131 q134 (@RankCircuits.Cash.Proof.aj ℝ q7 q130 q133)
       have q137 := RankCircuits.Cash.Proof.preR q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q18)
       have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q137 rfl
       let q139 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q29
       have q140 := @RankCircuits.Cash.Proof.normMul ℝ _ q17 q5 q101 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps)) q139 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q17)
         (@RankCircuits.Cash.Proof.normAtom ℝ q7 q5) q138
       have q141 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q142 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q112
       have q143 := @RankCircuits.Cash.Proof.normNeg ℝ _ q111 q113 q142 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q111) q141
       have q144 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q140 q143 (@RankCircuits.Cash.Proof.aj ℝ q7 q139 q142)
       have q145 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q144 hi
       have q147 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q148 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q147 q58 q93
       have q152 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q153 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68)
       have q154 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q70 q152) q153
       have q155 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q154 (And.left (And.right q67))
       have q156 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q66 q155 (@RankCircuits.Cash.Proof.mulR ℝ _ _ _ q101 q102 q80 _ q100 q75 (@RankCircuits.Cash.Proof.aj ℝ _ q102 q80))
       have q158 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q159 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q99 q158 q93
       have q160 := @RankCircuits.Cash.Proof.normNeg ℝ _ q116 q109 q108 q110 q159
       have q161 := @RankCircuits.Cash.Proof.normSub ℝ _ q111 q116 q113 q108 (RankCircuits.Cash.Proof.node q108 q113) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q111) q160 (@RankCircuits.Cash.Proof.ajs ℝ q7 q113 q108)
       have q162 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q161 (And.left (And.right q117))
       let q163 := RankCircuits.Cash.Proof.node q94 q52
       have q164 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q94 q52) (@RankCircuits.Cash.Proof.aj ℝ q7 q119 q163)
       let q165 := RankCircuits.Cash.Proof.node q119 q163
       have q166 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q164 (@RankCircuits.Cash.Proof.aj ℝ q7 q79 q165)
       let q167 := RankCircuits.Cash.Proof.node q79 q165
       have q168 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q166 (@RankCircuits.Cash.Proof.aj ℝ q7 q95 q113) (@RankCircuits.Cash.Proof.aj ℝ q7 q167 q124)
       have q170 := @RankCircuits.Cash.Proof.left0 ℝ _ q53 q80 q119 RankCircuits.Cash.Proof.z q80 q147 (@RankCircuits.Cash.Proof.azl ℝ q7 q80)
       have q171 := @RankCircuits.Cash.Proof.right1 ℝ _ q94 q52 q60 RankCircuits.Cash.Proof.z q94 q158 (@RankCircuits.Cash.Proof.azr ℝ q7 q94)
       let q172 := RankCircuits.Cash.Proof.node q53 q80
       let q173 := RankCircuits.Cash.Proof.node q80 q94
       have q174 := @RankCircuits.Cash.Proof.both ℝ _ q172 q60 q119 q163 q80 q94 q173 q170 q171 (@RankCircuits.Cash.Proof.aj ℝ q7 q80 q94)
       have q175 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q99 q174 (@RankCircuits.Cash.Proof.azl ℝ q7 q173)
       have q176 := @RankCircuits.Cash.Proof.right0 ℝ _ q167 q124 (RankCircuits.Cash.Proof.node q102 (RankCircuits.Cash.Proof.node q172 q60)) q173 (RankCircuits.Cash.Proof.node q173 q124) q175 (@RankCircuits.Cash.Proof.aj ℝ q7 q173 q124)
       have q178 := @RankCircuits.Cash.Proof.left1 ℝ _ q95 q113 q142 RankCircuits.Cash.Proof.z q95 q141 (@RankCircuits.Cash.Proof.azr ℝ q7 q95)
       have q179 := @RankCircuits.Cash.Proof.right1 ℝ _ q139 q142 q124 q95 (RankCircuits.Cash.Proof.node q139 q95) q178 (@RankCircuits.Cash.Proof.aj ℝ q7 q139 q95)
       have q180 := @RankCircuits.Cash.Proof.aj ℝ q7 q173 (RankCircuits.Cash.Proof.node q139 q95)
       have q181 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q179 q180
       have q184 := fun (q1 : ¬|s i| ≤ (q4 + q5) / q6) => have q98 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q97 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
         have q127 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q98 q118 q126 :); have q136 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q88 q127 q135 :);
         have q146 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q136 q145 (@RankCircuits.Cash.Proof.left1 ℝ _ q130 q133 _ _ q130 (@RankCircuits.Cash.Proof.both ℝ _ q30 q113 q139 q142 _ _ _
         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q29 _ _ (@Eq.refl Bool true)) q141 q93) (@RankCircuits.Cash.Proof.azr ℝ _ q130)) :); have q150 := (fun (q65 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq
         (RankCircuits.Cash.Proof.node q53 q52)) => have q149 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q65 q146 q148 :); (RankCircuits.Cash.Proof.hfalse q149 :) :); have q151 := (Or.resolve_left
         (Or.imp q56 q63 (And.right (And.right q64))) q150 :); have q157 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q151 q156 (@RankCircuits.Cash.Proof.right1 ℝ _ q102 q80 _ _ _
         (@RankCircuits.Cash.Proof.left0 ℝ _ q53 q60 q80 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q53 q80) (@RankCircuits.Cash.Proof.aj ℝ _ _ q60)) (@RankCircuits.Cash.Proof.aj ℝ _ q102 _)) :);
         have q169 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q98 q162 q168 :); have q177 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q157 q169 q176 :);
         have q182 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q177 q145 q181 :); have q183 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q46 q182
         (@RankCircuits.Cash.Proof.both ℝ _ q44 q43 q173 _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q39 q41 q80 q94 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q38 _ _ (@Eq.refl Bool true)) q91 q93)
         (@RankCircuits.Cash.Proof.both ℝ _ q30 q32 q139 q95 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q29 _ _ (@Eq.refl Bool true)) q92 q93) q93) :); (RankCircuits.Cash.Proof.hfalse q183 :)
       exact Classical.byContradiction q184)
    exact ⟨fun i => (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩
  have normalize (p : Mom ι) (hp : 0 < p none) :
      dir (slope p) = (p none)⁻¹ • p := by
    rw [eq_inv_smul_iff₀ hp.ne', smul_dir_slope hp.ne']
  have sol : (interior S).Nonempty := by
    have hp := (hw none).trans h
    let U := {s | 0 < f (dir s)} ∩
      ⋂ i, {s | |dir s i - f (dir s) * c i| < f (dir s) * w i}
    have ho : IsOpen U := (isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) (by fun_prop))
    have sub : U ⊆ S := fun s hs =>
      ⟨le_of_lt hs.1, fun i => le_of_lt (mem_iInter.mp hs.2 i)⟩
    refine ⟨slope c, interior_maximal sub ho ?_⟩
    simp [U, normalize c hp, hc, hp, hw]
  have hom (p : Mom ι) (hp : P p) (a : ℝ) (ha : 0 ≤ a) : P (a • p) := by
    simp only [P, map_smul, Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg ha hp.1, fun i => by
      rw [mul_assoc, mul_assoc, ←mul_sub, abs_mul, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (hp.2 i) ha⟩
  refine ⟨⟨S,pol,cmp,sol⟩, fun p => ?_⟩
  constructor
  · rintro ⟨a,ha,s,hs,rfl⟩
    exact hom _ hs _ ha
  · intro hp
    rcases hp.1.eq_or_lt with hf | hf
    · have : p = 0 := by
        ext i
        simpa [←hf] using hp.2 i
      rw [this]
      exact Sector.zero_mem_cone _
    have hn : 0 < p none := by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1
                                have q4 := @RankCircuits.Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (p none - DFunLike.coe f p * c none)
                                have q8 := fun (q1 : ¬0 < p none) => have q2 : (0 : ℝ) < (DFunLike.coe f p) := (hf :); have q3 : ((|p none - DFunLike.coe f p * c none|) : ℝ) ≤ (DFunLike.coe f p * w none) := ((And.right hp none) :);
                                  have q5 : ((-(p none - DFunLike.coe f p * c none)) : ℝ) ≤ (|p none - DFunLike.coe f p * c none|) := ((And.left (And.right (And.right q4))) :); have q6 : ((p none) : ℝ) ≤ 0 := ((not_lt.mp q1) :);
                                  (lt_irrefl _ (by linear_combination (mul_pos (sub_pos.mpr q2) (sub_pos.mpr h)) + q3 + q5 + q6 : (0 : ℝ) < 0) :)
                                exact Classical.byContradiction q8)
    rw [Sector.cone_iff hn]
    change P (dir (slope p))
    rw [normalize p hn]
    exact hom _ hp _ (inv_nonneg.mpr hn.le)

def Brick.chi {d} (b : Brick d) : Face (Axis d) :=
  b.shift b.active • coord (some (.inr b.active))

theorem Brick.chi_apply {d} (b : Brick d) (p : Momentum d) :
    b.chi p = b.travel p := by simp [chi, travel, mul_comm]

variable {e : Env} {b : Brick e.d} {p : Momentum e.d}

set_option maxHeartbeats 4000000 in
theorem GoodBrick.cone (hb : GoodBrick e b) (v : e.Valid) :
    p ∈ (brickSector e b).cone ↔ BrickCone e b p := by
  let c : Momentum e.d
    | none => e.delta
    | some (.inr i) => b.shift i
    | some (.inl i) => b.box.c i
  let w : Momentum e.d
    | none => e.delta * e.s^10
    | some (.inr _) => e.eps * e.s^10
    | some (.inl i) => b.box.w i / 2
  have hc : b.chi c = 1 := by
    rw [Brick.chi_apply]
    change b.shift b.active * b.shift b.active = 1
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := b.shift b.active
     let q3 := q2 * q2
     let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q6 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
     have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q6) rfl
     have q8 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q7
     let q9 := RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps
     have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q8 q10) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q12 := fun (q4 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q3 1) => RankCircuits.Cash.Proof.certify _ _ _ _ q11 q4
     have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q15 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q14
     have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q8 q15 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q17 := fun (q13 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt 1 q3) => RankCircuits.Cash.Proof.certify _ _ _ _ q16 q13
     let q20 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9
     let q21 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q20
     let q22 := |q2|
     let q23 := RankCircuits.Cash.Proof.pre q22 1 RankCircuits.Cash.Proof.eps
     have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q25 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q22) q24
     let q26 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q23
     have q27 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q26
     have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q25 q27
     have q29 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q28 (step hb)
     have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
     have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q23) rfl
     have q32 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q30 q31 q27
     have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q23) rfl
     have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q22 _ _ _ 1 1 q6) rfl
     have q35 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q33 q34 (@RankCircuits.Cash.Proof.ajs ℝ _ q26 _)
     have q36 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q23 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     let q37 := RankCircuits.Cash.Proof.pre q22 2 RankCircuits.Cash.Proof.eps
     let q38 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q37
     have q39 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q38
     let q40 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q23
     have q41 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q38) q40
     have q42 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q39 q36 q41
     have q43 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q32 q35 q42
     have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q23) rfl
     have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q6 rfl
     have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q37) rfl
     have q47 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q45 q46 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q48 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q37
     let q49 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q48
     let q50 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q23
     have q51 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q47 q44 (@RankCircuits.Cash.Proof.aj ℝ q5 q49 q50)
     have q52 := RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q29 q43) q51
     let q53 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
     have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q55 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNeg ℝ _ q2 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) q54
     let q56 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q23
     let q57 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53
     have q58 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q22) q55 (@RankCircuits.Cash.Proof.aj ℝ q5 q56 q57)
     have q59 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q5 q2)
     have q60 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q58 (And.left (And.right q59))
     have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q62 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q61
     let q63 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53
     have q64 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q22) q62 (@RankCircuits.Cash.Proof.aj ℝ q5 q56 q63)
     have q65 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q64 (And.left q59)
     have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q22 _ _ _ 1 1 q6) rfl
     have q67 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q23)
     have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q67 rfl
     let q69 := RankCircuits.Cash.Proof.pre q2 1 q23
     let q70 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q69
     have q71 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q66 q68 (@RankCircuits.Cash.Proof.aj ℝ q5 q38 q70)
     have q72 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q23)
     have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
     have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q6) rfl
     let q75 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q69
     let q76 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9
     have q77 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q73 q74 (@RankCircuits.Cash.Proof.ajs ℝ q5 q75 q76)
     have q78 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q79 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.node q38 q76)
     have q80 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q38 q76) q78 q79
     have q81 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q71 q77 q80
     have q82 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q60 q65 q81
     have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q6 rfl
     have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q23) rfl
     have q85 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q40
     have q86 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q83 q84 q85
     have q87 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q38
     let q88 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q38
     let q89 := RankCircuits.Cash.Proof.node q40 q76
     have q90 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q87 (@RankCircuits.Cash.Proof.aj ℝ q5 q40 q76) (@RankCircuits.Cash.Proof.aj ℝ q5 q88 q89)
     have q91 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q29 q86) q82 q90
     have q92 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
     have q93 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q94 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q95 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q92 q93 q94
     have q96 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q23 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q97 := @RankCircuits.Cash.Proof.right0 ℝ _ q40 q76 q50 RankCircuits.Cash.Proof.z q76 q96 (@RankCircuits.Cash.Proof.azl ℝ q5 q76)
     have q98 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q76
     have q99 := @RankCircuits.Cash.Proof.both ℝ _ q49 q50 q88 q89 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q76 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q76) q95 q97 q98
     have q100 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q52 q91 q99
     have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q102 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
     have q103 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q101 q10 q102
     have q105 := fun (q19 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt q21) => have q104 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q19 q100 q103 :); (RankCircuits.Cash.Proof.hfalse q104 :)
     have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 3, 0⟩) (⟨6, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q23) rfl
     have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 3, 0⟩) q6 rfl
     have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 3, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q37) rfl
     have q109 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q107 q108 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q110 := RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ q37
     have q111 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ RankCircuits.Cash.Proof.eps) q110) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ q23)
     have q112 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q109 q106 q111
     have q113 := RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q29 q43) q112
     have q116 := fun (q114 : |q2| = q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 q22 q57 q26 _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q25
       (@RankCircuits.Cash.Proof.ajs ℝ _ q57 q26)) q114
     have q119 := fun (q117 : |q2| = -q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q22 q63 q26 _ q62 q25 (@RankCircuits.Cash.Proof.ajs ℝ _ q63 q26)) q117
     have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q23) rfl
     have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q6 rfl
     have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q37) rfl
     have q124 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q122 q123 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q125 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q37
     have q126 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) q125) q26
     have q127 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q124 q121 q126
     have q128 := RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q29 q43) q127
     have q129 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
     have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q9) rfl
     have q131 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q122 q130 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q23) rfl
     have q134 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q56
     have q135 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q45 q133 q134
     have q136 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     let q137 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q9
     have q138 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q56 q137)
     have q139 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q136 (@RankCircuits.Cash.Proof.aj ℝ q5 q56 q137) q138
     have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q23) rfl
     have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q22 _ _ _ 1 1 q6) rfl
     have q144 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q142 q143 (@RankCircuits.Cash.Proof.ajs ℝ q5 q56 q48)
     have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q53) rfl
     have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q67 rfl
     let q147 := RankCircuits.Cash.Proof.node q75 q63
     have q148 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q26 q63 q63 q75 q147 q145 q146 (@RankCircuits.Cash.Proof.ajs ℝ q5 q63 q75)
     have q149 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q48 q56) q147
     have q150 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q144 q148 q149
     have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q72 rfl
     have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q6) rfl
     have q153 := @RankCircuits.Cash.Proof.mulR ℝ _ q56 q63 q63 q70 q20 (RankCircuits.Cash.Proof.node q20 q70) q151 q152 (@RankCircuits.Cash.Proof.ajs ℝ q5 q70 q20)
     have q154 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q69 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     let q155 := RankCircuits.Cash.Proof.node q38 q20
     let q156 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q69
     have q157 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q38 q20) q154 (@RankCircuits.Cash.Proof.aj ℝ q5 q155 q156)
     have q158 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q71 q153 q157
     have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q69) (@Eq.refl Bool true)
     have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q9) rfl
     have q161 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q123 q160 (@RankCircuits.Cash.Proof.aj ℝ _ q125 _)
     let q162 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q9
     have q163 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q125 q162) q70
     have q164 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q161 q159 q163
     have q165 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.hsq _ _ q158) q129 q164
     have q166 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q167 := @RankCircuits.Cash.Proof.left0 ℝ _ q75 q63 q70 RankCircuits.Cash.Proof.z q63 q166 (@RankCircuits.Cash.Proof.azl ℝ q5 q63)
     have q168 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q37 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     let q169 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q37
     let q170 := RankCircuits.Cash.Proof.node q56 q162
     have q171 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q168 (@RankCircuits.Cash.Proof.aj ℝ q5 q56 q162) (@RankCircuits.Cash.Proof.aj ℝ q5 q169 q170)
     let q172 := RankCircuits.Cash.Proof.node q169 q170
     have q173 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q171 q167 (@RankCircuits.Cash.Proof.aj ℝ q5 q172 q63)
     have q174 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q29 q150) q165 q173
     have q175 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q37 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q177 := @RankCircuits.Cash.Proof.right1 ℝ _ q56 q162 q137 RankCircuits.Cash.Proof.z q56 q176 (@RankCircuits.Cash.Proof.azr ℝ q5 q56)
     have q178 := @RankCircuits.Cash.Proof.both ℝ _ q125 q137 q169 q170 RankCircuits.Cash.Proof.z q56 q56 q175 q177 (@RankCircuits.Cash.Proof.azl ℝ q5 q56)
     have q179 := @RankCircuits.Cash.Proof.right0 ℝ _ q172 q63 (RankCircuits.Cash.Proof.node q125 q137) q56 (RankCircuits.Cash.Proof.node q56 q63) q178 (@RankCircuits.Cash.Proof.aj ℝ q5 q56 q63)
     have q181 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q182 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q181 q61 q102
     have q186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q53) rfl
     have q187 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q84 q186 (@RankCircuits.Cash.Proof.aj ℝ _ q40 _)
     have q188 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q23 (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) rfl
     let q189 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q23
     have q190 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q189
     have q191 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q188 q190
     let q192 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q53
     have q193 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q189) q192
     have q194 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q191 q193
     have q196 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q23 (⟨6, 0, 0⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) rfl
     have q197 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 3, 0⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q198 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q110
     let q199 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q110
     have q200 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ RankCircuits.Cash.Proof.eps) q110 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q199 q197 q198
     have q201 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q200 q196 (@RankCircuits.Cash.Proof.aj ℝ q5 q199 q50)
     let q202 := RankCircuits.Cash.Proof.node q199 q50
     have q203 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q201 (@RankCircuits.Cash.Proof.aj ℝ q5 q202 q192)
     have q205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q37) rfl
     have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q23) rfl
     have q207 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q205 q206 (@RankCircuits.Cash.Proof.aj ℝ _ _ q40)
     have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q69) rfl
     have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q53) rfl
     let q210 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q53
     have q211 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q208 q209 (@RankCircuits.Cash.Proof.aj ℝ q5 q156 q210)
     have q212 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q37) q40) (RankCircuits.Cash.Proof.node q156 q210)
     have q213 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q207 q211 q212
     have q214 := RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q29 q150) q213
     have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
     have q216 := @RankCircuits.Cash.Proof.mulR ℝ _ q56 q57 q56 q38 q75 (RankCircuits.Cash.Proof.node q38 q75) q66 q215 (@RankCircuits.Cash.Proof.aj ℝ q5 q38 q75)
     have q217 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q73 q7 (@RankCircuits.Cash.Proof.ajs ℝ q5 q75 q20)
     have q218 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q69 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     let q219 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q69
     have q220 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q38 q20) q218 (@RankCircuits.Cash.Proof.aj ℝ q5 q155 q219)
     have q221 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q216 q217 q220
     have q222 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q69 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q223 := @RankCircuits.Cash.Proof.left0 ℝ _ q156 q210 q219 RankCircuits.Cash.Proof.z q210 q222 (@RankCircuits.Cash.Proof.azl ℝ q5 q210)
     have q224 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q37 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
     let q225 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ q37
     let q226 := RankCircuits.Cash.Proof.node q40 q20
     have q227 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q224 (@RankCircuits.Cash.Proof.aj ℝ q5 q40 q20) (@RankCircuits.Cash.Proof.aj ℝ q5 q225 q226)
     let q228 := RankCircuits.Cash.Proof.node q225 q226
     have q229 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q227 q223 (@RankCircuits.Cash.Proof.aj ℝ q5 q228 q210)
     have q230 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q214 (RankCircuits.Cash.Proof.hsq _ _ q221) q229
     have q231 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q37 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
     have q232 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q233 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q231 q232
     have q234 := @RankCircuits.Cash.Proof.right0 ℝ _ q40 q20 q50 RankCircuits.Cash.Proof.z q20 q96 (@RankCircuits.Cash.Proof.azl ℝ q5 q20)
     have q235 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q20
     have q236 := @RankCircuits.Cash.Proof.both ℝ _ q199 q50 q225 q226 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q20 q21 q233 q234 q235
     have q237 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q53 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q238 := @RankCircuits.Cash.Proof.both ℝ _ q202 q192 q228 q210 q21 RankCircuits.Cash.Proof.z q21 q236 q237 (@RankCircuits.Cash.Proof.azr ℝ q5 q21)
     have q240 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q241 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q14 q240 q102
     have q243 := fun (q1 : ¬q3 = 1) => have q18 := (Or.imp q12 q17 (RankCircuits.Cash.Proof.neCases _ _ _ q1) :); have q132 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ (Or.resolve_right q18 q105) q129 q131 :);
       have q140 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q29 q135) q132 q139 :);
       have q141 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q128 q140 (@RankCircuits.Cash.Proof.both ℝ _ _ q26 _ _ q125 q137 _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ q125 _ _ q125
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ q125)) (@RankCircuits.Cash.Proof.right0 ℝ _ q56 q137 q26 _ q137 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q23 _ _ rfl)
       (@RankCircuits.Cash.Proof.azl ℝ _ q137)) (@RankCircuits.Cash.Proof.aj ℝ _ q125 q137)) :); have q180 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q141 q174 q179 :);
       have q184 := (fun (q120 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q26 q57)) => have q183 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q120 q180 q182 :);
       (RankCircuits.Cash.Proof.hfalse q183 :) :); have q185 := (Or.resolve_left (Or.imp q116 q119 (And.right (And.right q59))) q184 :); have q195 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q29 q86)
       (RankCircuits.Cash.Proof.heqMul _ _ _ q185 q187) q194 :); have q204 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ q113 q195 q203 :);
       have q239 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q204 q230 q238 :); have q242 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _
       (Or.resolve_right q18 q105) q239 q241 :); (RankCircuits.Cash.Proof.hfalse q242 :)
     exact Classical.byContradiction q243)
  have hw : ∀ i, 0 < w i
    | none => mul_pos v.delta_pos (pow_pos v.s_pos _)
    | some (.inr _) => mul_pos v.eps_pos (pow_pos v.s_pos _)
    | some (.inl i) => half_pos (hb.solid v i)
  obtain ⟨K,hK⟩ := tilted b.chi c w hc hw
    (show e.delta * e.s^10 < e.delta by (set_option backward.isDefEq.respectTransparency false in
                                         let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                         let q4 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.eps 1 (RankCircuits.Cash.Proof.pre e.s 30 RankCircuits.Cash.Proof.eps))
                                         let q5 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4) 1 RankCircuits.Cash.Proof.eps
                                         let q6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                         let q7 := RankCircuits.Cash.Proof.pre e.eps 1 (RankCircuits.Cash.Proof.pre e.s 20 RankCircuits.Cash.Proof.eps)
                                         let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                         let q9 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q8) 1 RankCircuits.Cash.Proof.eps
                                         let q10 := RankCircuits.Cash.Proof.node q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                         have q11 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q4
                                         have q12 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q8
                                         have q14 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre e.s 20 RankCircuits.Cash.Proof.eps)
                                         have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL e.eps _ _ _ 1 q14) rfl
                                         have q16 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                         have q17 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q16
                                         have q18 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.eps 1 RankCircuits.Cash.Proof.eps))
                                         have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.eps) q17 q18
                                         have q20 := And.right (And.right (And.right (Env.Valid.scales v)))
                                         have q21 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q19 (And.left (And.right (And.right q20)))
                                         have q23 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                         have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 10 10 q23) rfl
                                         let q26 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 10 RankCircuits.Cash.Proof.eps)
                                         have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 5 5 q23) rfl
                                         let q29 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 5 RankCircuits.Cash.Proof.eps)
                                         have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 4 1 q23) rfl
                                         let q32 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 4 RankCircuits.Cash.Proof.eps)
                                         have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 2 q23) rfl
                                         let q35 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps)
                                         have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 1 1 q23) rfl
                                         let q37 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps)
                                         have q38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q17 (@RankCircuits.Cash.Proof.azr ℝ q3 q37)
                                         have q39 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q38 (And.left (And.right (Env.Valid.scales v)))
                                         have q41 := fun (q34 : RankCircuits.Cash.L.D q35 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q36 1 1 _ (RankCircuits.Cash.L.packD _ _ q39) (RankCircuits.Cash.L.packD _ _ q39) q34 rfl
                                         have q43 := fun (q31 : RankCircuits.Cash.L.D q32 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q33 _ _ _ (RankCircuits.Cash.L.refute _ _ q41) (RankCircuits.Cash.L.refute _ _ q41) q31 rfl
                                         have q45 := fun (q28 : RankCircuits.Cash.L.D q29 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ 1 _ (RankCircuits.Cash.L.refute _ _ q43) (RankCircuits.Cash.L.packD _ _ q39) q28 rfl
                                         have q47 := fun (q25 : RankCircuits.Cash.L.D q26 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q27 _ _ _ (RankCircuits.Cash.L.refute _ _ q45) (RankCircuits.Cash.L.refute _ _ q45) q25 rfl
                                         have q49 := fun (q22 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 20 RankCircuits.Cash.Proof.eps)) 6) =>
                                           RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ _ _ (RankCircuits.Cash.L.refute _ _ q47) (RankCircuits.Cash.L.refute _ _ q47) q22 rfl
                                         have q51 := fun (q13 : RankCircuits.Cash.L.D q8 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q15 1 _ _ (RankCircuits.Cash.L.packD _ _ q21) (RankCircuits.Cash.L.refute _ _ q49) q13 rfl
                                         have q52 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s)
                                         have q53 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q52 q36
                                         have q54 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q53 q33
                                         have q55 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q54 (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q30
                                         have q56 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q55 q27
                                         have q57 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q56 q24
                                         have q58 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.eps) q57 q15
                                         have q59 := RankCircuits.Cash.Proof.preL e.eps _ _ _ 1 (RankCircuits.Cash.Proof.preB e.s _ _ _ 20 10 q23)
                                         have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
                                         have q61 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q58 q56 q60
                                         have q62 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q63 := @RankCircuits.Cash.Proof.aj ℝ q3 q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                                         have q64 := RankCircuits.Cash.Proof.normSub (Env.delta e * e.s ^ 10) _ _ _ _ q61 (RankCircuits.Cash.Proof.normNeg _ _ _ q58 q62) q63
                                         have q69 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                                         have q70 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                         have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q72 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                         have q73 := RankCircuits.Cash.L.log2Upper _ _ q70 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q71 q72)
                                         have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q23 rfl
                                         have q75 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q75 rfl
                                         have q77 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q74 q76 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                         have q78 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q69 q77 (RankCircuits.Cash.L.packD _ _ q73)
                                         have q79 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                           (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q78
                                         have q80 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨427504694996232486039, 0, 44642499999⟩) rfl
                                         have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨427504694996232486039, 0, 44642499999⟩) (⟨427504694996232486039, 0, 44642499999⟩) q23 rfl
                                         have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨427504694996232486039, 0, 44642499999⟩) (⟨0, 246703558011240, 17856⟩) q75 rfl
                                         have q83 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q81 q82 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                         have q84 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q79 q80 q83
                                         let q86 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q29) 1 RankCircuits.Cash.Proof.eps
                                         let q87 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q86
                                         let q88 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q32) 1 RankCircuits.Cash.Proof.eps
                                         let q89 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q37) 1 RankCircuits.Cash.Proof.eps
                                         let q90 := RankCircuits.Cash.Proof.node q87 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q88) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q89))
                                         have q91 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q32
                                         have q92 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q37
                                         have q93 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q29
                                         let q94 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q88
                                         let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q89
                                         have q96 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q88 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q97 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q98 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q88) (RankCircuits.Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ q89) q94 q95 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q96 q97 q16
                                         have q99 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q98 (@RankCircuits.Cash.Proof.azr ℝ q3 q87)
                                         have q100 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q91 q92 q93 q30 (@RankCircuits.Cash.Proof.aj ℝ q3 q94 q95) q99
                                         have q101 := @RankCircuits.Cash.L.weaken ℝ _ q29 1 3 rfl (RankCircuits.Cash.L.refute _ _ q45)
                                         have q103 := fun (q85 : RankCircuits.Cash.L.D q90 3) => RankCircuits.Cash.L.orClash _ _ _ _ q100 q101 q85
                                         have q104 := @RankCircuits.Cash.L.unpackD ℝ q3 q90 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q103)
                                         have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q86) (@Eq.refl Bool true)
                                         have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q88) (@Eq.refl Bool true)
                                         have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q89) rfl
                                         let q108 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q88
                                         let q109 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q89
                                         have q110 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q106 q107 (@RankCircuits.Cash.Proof.aj ℝ q3 q108 q109)
                                         let q111 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q86
                                         let q112 := RankCircuits.Cash.Proof.node q108 q109
                                         have q113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q105 q110 (@RankCircuits.Cash.Proof.aj ℝ q3 q111 q112)
                                         have q114 := RankCircuits.Cash.Proof.preB (Nat.cast e.d) _ _ _ 1 1 q23
                                         have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q114 rfl
                                         let q116 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 1 RankCircuits.Cash.Proof.eps
                                         let q117 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q116
                                         have q118 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q117
                                         let q119 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 2 RankCircuits.Cash.Proof.eps
                                         let q120 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q119
                                         have q121 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q120
                                         let q122 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q117) 1 RankCircuits.Cash.Proof.eps
                                         have q123 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q122 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q124 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q122 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q125 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q120) 1 RankCircuits.Cash.Proof.eps
                                         let q126 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q125
                                         have q127 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q124 (@RankCircuits.Cash.Proof.azr ℝ q3 q126)
                                         have q128 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q118 q121 q115 q123 q127
                                         have q129 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q128)
                                         have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q125) (@Eq.refl Bool true)
                                         have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨10, 0, 0⟩) (⟨0, 20, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q122) (@Eq.refl Bool true)
                                         let q132 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q125
                                         have q133 := @RankCircuits.Cash.Proof.aj ℝ q3 q132 (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ q122)
                                         have q134 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q130 q131 q133
                                         let q136 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q122
                                         let q137 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q136 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                         have q138 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                         have q139 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨8, 0, 0⟩) rfl
                                         have q140 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨125, 0, 0⟩) rfl
                                         have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨125, 0, 0⟩) (⟨1000, 0, 0⟩) q23 rfl
                                         have q142 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl
                                         have q143 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                                         have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q23 rfl
                                         have q145 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                         have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q23 rfl
                                         have q147 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q148 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q70 q70 q143 q143 q146 q147
                                         have q149 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q148 q70 q142 q143 q144 q145
                                         have q150 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                         have q151 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q149 q138 q139 q140 q141 q150
                                         have q152 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1000, 0⟩) (⟨1000, 0, 0⟩) rfl
                                         have q153 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q117 (RankCircuits.Cash.Proof.leaf
                                           ⟨1000, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q117 q152 (@RankCircuits.Cash.Proof.azl ℝ q3 q117)
                                         have q154 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1000, 0, 0⟩) rfl
                                         have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) q23 rfl
                                         have q156 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
                                         have q157 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q154 q155 (RankCircuits.Cash.L.packD _ _ q156)
                                         have q158 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999⟩) rfl
                                         have q159 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast e.d)
                                         have q160 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                                         have q161 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 1000) q160
                                         have q162 := @RankCircuits.Cash.Proof.ajs ℝ q3 q117 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps)
                                         have q163 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q159 q161 q162
                                         have q164 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q163 (And.left (Env.Valid.scales v))
                                         have q165 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q116 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q166 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q152 q165 q16
                                         have q167 := RankCircuits.Cash.L.negD _ _ 5 q166 (RankCircuits.Cash.L.packD _ _ q164)
                                         have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) q23 rfl
                                         have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q116) rfl
                                         have q170 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q168 q169 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                         have q171 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q158 q170 q167
                                         have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q173 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q116 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
                                         have q174 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q172 q173 q16
                                         have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) q23 rfl
                                         have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q116) rfl
                                         have q177 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q117
                                         have q178 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q175 q176 q177
                                         have q179 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q154 q178 (RankCircuits.Cash.L.negD _ _ _ q174 q171)
                                         have q180 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                         have q181 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q182 := @RankCircuits.Cash.Proof.left1 ℝ _ q136 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q136 q181 (@RankCircuits.Cash.Proof.azr ℝ q3 q136)
                                         have q183 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q182 q180 (@RankCircuits.Cash.Proof.azr ℝ q3 q136)
                                         have q185 := fun (q135 : RankCircuits.Cash.L.D q137 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q118 q151 q153 q183 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q3 q117) q157 q179 q135
                                           (@Eq.refl Bool true)
                                         have q186 := @RankCircuits.Cash.L.unpackD ℝ q3 q137 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q185)
                                         have q187 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨20, 0, 0⟩) rfl
                                         have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨20, 0, 0⟩) (⟨0, 60, 0⟩) q75 rfl
                                         have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q122) rfl
                                         have q190 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         have q191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) q190 rfl
                                         let q192 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ q122
                                         have q193 := @RankCircuits.Cash.Proof.aj ℝ q3 q192 (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                         have q194 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q189 q191 q193
                                         have q195 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q192 (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                           (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre
                                           (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                         have q196 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q194 q188 q195
                                         have q197 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q186 q187 q196
                                         have q198 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q122 (⟨0, 20, 0⟩) (⟨20, 0, 0⟩) rfl
                                         have q199 := @RankCircuits.Cash.Proof.left1 ℝ _ q132 (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ q122) q192 RankCircuits.Cash.Proof.z q132 q198 (@RankCircuits.Cash.Proof.azr ℝ q3 q132)
                                         have q200 := @RankCircuits.Cash.Proof.aj ℝ q3 q132 (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                         have q201 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q199 q200
                                         have q202 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q132 (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                           (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre
                                           (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                         have q203 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q201 q202
                                         have q204 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q129 q134) q197 q203
                                         have q205 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q104 q113) q204 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                                           (@RankCircuits.Cash.Proof.both ℝ _ q111 q112 q132 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q111 q132) (@RankCircuits.Cash.Proof.ajs ℝ _ q112 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                         have q206 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 246703558011240, 17856⟩) (⟨0, 60, 0⟩) (⟨0, 246703559082660, 17856⟩) rfl
                                         let q207 := RankCircuits.Cash.Proof.node q111 q132
                                         have q208 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q207
                                         let q209 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q207
                                         let q210 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q112
                                         have q211 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q208 (@RankCircuits.Cash.Proof.aj ℝ q3 q209 q210)
                                         have q212 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q209 q210) (RankCircuits.Cash.Proof.leaf ⟨0, 246703559082660, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                           (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                         have q213 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q211 q206 q212
                                         have q214 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q84 q205 q213
                                         have q215 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 35713⟩) rfl
                                         have q216 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         have q217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q216 rfl
                                         have q218 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨35714, 0, 0⟩) (⟨1, 0, 0⟩) (⟨35714, 0, 0⟩) q218 rfl
                                         have q220 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                         have q221 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨35714, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                         have q222 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q220 q221
                                         have q223 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q70 q138 q143 q140 q217 q219 q222 (@Eq.refl Bool true)
                                         have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨35714, 0, 0⟩) (⟨1, 0, 35713⟩) (⟨1, 0, 0⟩) q190 rfl
                                         have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 35713⟩) (⟨0, 124388, 17856⟩) q75 rfl
                                         have q226 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q224 q225 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                         have q227 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q215 q226 (RankCircuits.Cash.L.packD _ _ q223)
                                         have q228 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 124388, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                           (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q227
                                         have q229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) q190 rfl
                                         have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 124388, 17856⟩) (⟨20, 0, 0⟩) (⟨0, 2487760, 17856⟩) q75 rfl
                                         have q231 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q229 q230 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                         have q232 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q228 q187 q231
                                         let q234 := RankCircuits.Cash.Proof.pre e.s 1 q119
                                         let q235 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q234
                                         let q236 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q235) 1 RankCircuits.Cash.Proof.eps
                                         let q237 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q236
                                         let q238 := RankCircuits.Cash.Proof.node q126 (RankCircuits.Cash.Proof.node q237 q95)
                                         have q239 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q235
                                         have q240 := RankCircuits.Cash.Proof.preR e.s _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q119)
                                         have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q240 rfl
                                         have q242 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q125 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         let q243 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q236
                                         have q244 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q97 (@RankCircuits.Cash.Proof.azr ℝ q3 q243)
                                         have q245 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q242 q244 (@RankCircuits.Cash.Proof.azl ℝ q3 q243)
                                         have q246 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q121 q92 q239 q241 (@RankCircuits.Cash.Proof.aj ℝ q3 q126 q95) q245
                                         have q251 := fun (q249 : RankCircuits.Cash.L.D q117 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q118 q151 q153 q183 _ _ _ _ q249 q157 q179
                                           (@RankCircuits.Cash.L.topD ℝ q3 q137) rfl
                                         have q253 := fun (q248 : RankCircuits.Cash.L.D q120 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q115 _ _ _ (RankCircuits.Cash.L.refute _ _ q251) (RankCircuits.Cash.L.refute _ _ q251) q248 rfl
                                         have q255 := fun (q247 : RankCircuits.Cash.L.D q235 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q241 _ 1 _ (RankCircuits.Cash.L.refute _ _ q253) (RankCircuits.Cash.L.packD _ _ q39) q247 rfl
                                         have q256 := @RankCircuits.Cash.L.weaken ℝ _ q235 1 3 rfl (RankCircuits.Cash.L.refute _ _ q255)
                                         have q257 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q125 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q258 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q236 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q259 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q260 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q258 q259 q16
                                         have q261 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q257 q260 q16
                                         have q263 := fun (q233 : RankCircuits.Cash.L.D q238 3) => RankCircuits.Cash.L.orClash _ _ _ _ q246 q256 (RankCircuits.Cash.L.negD _ _ _ q261 q233)
                                         have q264 := @RankCircuits.Cash.L.unpackD ℝ q3 q238 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q263)
                                         have q265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q125) rfl
                                         have q266 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q236) rfl
                                         have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q89) rfl
                                         have q268 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q266 q267 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                         let q269 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q125
                                         let q270 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q236
                                         let q271 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q89
                                         have q272 := @RankCircuits.Cash.Proof.aj ℝ q3 q269 (RankCircuits.Cash.Proof.node q270 q271)
                                         have q273 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q265 q268 q272
                                         have q274 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q270
                                         let q275 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q270
                                         have q276 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q274 (@RankCircuits.Cash.Proof.aj ℝ q3 q275 q271)
                                         let q277 := RankCircuits.Cash.Proof.node q275 q271
                                         have q278 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q276 (@RankCircuits.Cash.Proof.aj ℝ q3 q269 q277)
                                         have q279 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q269 q277) (RankCircuits.Cash.Proof.leaf ⟨0, 2487760, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                           (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                         have q280 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q278 q279
                                         have q281 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q232 (RankCircuits.Cash.Proof.heqMul _ _ _ q264 q273) q280
                                         have q282 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl
                                         have q283 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q26
                                         have q284 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q86 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q285 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q86 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q286 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q26) 1 RankCircuits.Cash.Proof.eps
                                         let q287 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q286
                                         have q288 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q285 (@RankCircuits.Cash.Proof.azl ℝ q3 q287)
                                         have q289 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q93 q283 q27 q284 q288
                                         have q290 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q286 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q291 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q285 q290 q16
                                         have q292 := RankCircuits.Cash.L.negD _ _ 4 q291 (RankCircuits.Cash.L.packD _ _ q289)
                                         have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q86) rfl
                                         have q294 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q286) rfl
                                         let q295 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q286
                                         have q296 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q293 q294 (@RankCircuits.Cash.Proof.aj ℝ q3 q87 q295)
                                         have q297 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q282 q296 q292
                                         have q298 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q87 q295) RankCircuits.Cash.Proof.Kind.eq q297
                                         have q299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q86) rfl
                                         have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q286) rfl
                                         let q301 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q86
                                         have q302 := @RankCircuits.Cash.Proof.aj ℝ q3 q301 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q286)
                                         have q303 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q299 q300 q302
                                         let q305 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5
                                         let q306 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                         let q307 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q287 q305) q306
                                         have q308 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q309 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q286 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q310 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q286) q6 q287 RankCircuits.Cash.Proof.z q6 q309 (@RankCircuits.Cash.Proof.azl ℝ q3 q6)
                                         have q311 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q310 q308 (@RankCircuits.Cash.Proof.azr ℝ q3 q6)
                                         have q312 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q12 q283 q11 q60 (@RankCircuits.Cash.Proof.ajs ℝ q3 q306 q287) q311
                                         have q315 := fun (q313 : RankCircuits.Cash.L.D q4 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q60 _ _ _ (RankCircuits.Cash.L.refute _ _ q51) (RankCircuits.Cash.L.refute _ _ q47) q313 rfl
                                         have q316 := @RankCircuits.Cash.L.weaken ℝ _ q4 1 3 rfl (RankCircuits.Cash.L.refute _ _ q315)
                                         have q317 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q318 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q319 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q290 q318 q16
                                         have q320 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q319 q317 q16
                                         have q322 := fun (q304 : RankCircuits.Cash.L.D q307 3) => RankCircuits.Cash.L.orClash _ _ _ _ q312 q316 (RankCircuits.Cash.L.negD _ _ _ q320 q304)
                                         have q323 := @RankCircuits.Cash.L.unpackD ℝ q3 q307 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q322)
                                         have q324 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q35
                                         let q325 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q35) 1 RankCircuits.Cash.Proof.eps
                                         have q326 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q325 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q327 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q325 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q328 := @RankCircuits.Cash.Proof.left1 ℝ _ q94 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q325) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q325) RankCircuits.Cash.Proof.z q94 q327
                                           (@RankCircuits.Cash.Proof.azr ℝ q3 q94)
                                         have q329 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q324 q91 q33 q326 q328
                                         have q330 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q329)
                                         have q331 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q88) rfl
                                         have q332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q325) (@Eq.refl Bool true)
                                         let q333 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q88
                                         let q334 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q325
                                         have q335 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q331 q332 (@RankCircuits.Cash.Proof.aj ℝ q3 q333 q334)
                                         have q336 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q323 (RankCircuits.Cash.Proof.heqMul _ _ _ q330 q335) (@RankCircuits.Cash.Proof.both ℝ _ _ q306 q333 q334 _ _ _
                                           (@RankCircuits.Cash.Proof.left1 ℝ _ q287 q305 q333 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q305 q333) (@RankCircuits.Cash.Proof.aj ℝ _ q287 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q306 q334)
                                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                         have q337 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q236 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q339 := @RankCircuits.Cash.L.linkOne ℝ q3 RankCircuits.Cash.L.Rules.realLaw
                                         have q340 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q341 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q340 (@RankCircuits.Cash.Proof.azl ℝ q3 q235)
                                         have q342 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                         have q343 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q159) q115
                                         have q344 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q343 (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q241
                                         have q345 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q234 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q346 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast e.d ^ 2 * e.s) q235 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q234) q344 q345
                                         have q347 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q346 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                         have q348 := And.left (And.right (And.right (Env.Valid.scales v)))
                                         have q349 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q347 q348
                                         have q350 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q234 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q351 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q234) (RankCircuits.Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q235 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q172 q350 q16
                                         have q352 := RankCircuits.Cash.L.negD _ _ 5 q351 (RankCircuits.Cash.L.packD _ _ q349)
                                         have q354 := fun (q338 : RankCircuits.Cash.L.D q243 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q239 q339 q341 (@RankCircuits.Cash.Proof.azr ℝ q3 q243) _ _ 6 _
                                           (RankCircuits.Cash.L.refute _ _ q255) q342 q352 q338 rfl
                                         have q355 := RankCircuits.Cash.L.negD _ _ _ q337 (RankCircuits.Cash.L.refute _ _ q354)
                                         have q356 := @RankCircuits.Cash.L.unpackD ℝ q3 q237 RankCircuits.Cash.Proof.Kind.ge q355
                                         have q357 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨10, 0, 0⟩) rfl
                                         have q358 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q236) rfl
                                         have q359 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q356 q357 q358
                                         have q360 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q336 q359 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                           (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                         let q361 := RankCircuits.Cash.Proof.node q305 q333
                                         have q362 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q309 (@RankCircuits.Cash.Proof.azl ℝ q3 q361)
                                         let q363 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q236
                                         have q364 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q362 (@RankCircuits.Cash.Proof.aj ℝ q3 q363 q361)
                                         let q365 := RankCircuits.Cash.Proof.node q363 q361
                                         have q366 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q364 (@RankCircuits.Cash.Proof.aj ℝ q3 q301 q365)
                                         let q367 := RankCircuits.Cash.Proof.node q306 q334
                                         have q368 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q301 q365) q367
                                         have q369 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q366 q368
                                         have q370 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q298 q303) q360 q369
                                         have q371 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q236 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                         have q372 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                         have q373 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q371 q372
                                         let q374 := RankCircuits.Cash.Proof.node q361 q271
                                         have q375 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q374
                                         have q376 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q373 (@RankCircuits.Cash.Proof.ajs ℝ q3 q271 q361) q375
                                         let q377 := RankCircuits.Cash.Proof.node q301 q269
                                         let q378 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q374
                                         have q379 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q269 q301) q376 (@RankCircuits.Cash.Proof.aj ℝ q3 q377 q378)
                                         have q380 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 2487760, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q367
                                         have q381 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q377 q378) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2487760, 17856⟩ (RankCircuits.Cash.Proof.pre
                                           (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q367)
                                         have q382 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q379 q380 q381
                                         have q383 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q281 q370 q382
                                         have q384 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 20, 0⟩) (⟨20, 0, 0⟩) rfl
                                         have q385 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q88 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                         have q386 := @RankCircuits.Cash.Proof.right1 ℝ _ q305 q333 q108 RankCircuits.Cash.Proof.z q305 q385 (@RankCircuits.Cash.Proof.azr ℝ q3 q305)
                                         have q387 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q89 (⟨2, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 8, 0⟩) rfl
                                         let q388 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q89
                                         have q389 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q386 q387 (@RankCircuits.Cash.Proof.aj ℝ q3 q305 q388)
                                         let q390 := RankCircuits.Cash.Proof.node q305 q388
                                         have q391 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q384 q389 (@RankCircuits.Cash.Proof.azl ℝ q3 q390)
                                         have q392 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q125 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                         have q393 := @RankCircuits.Cash.Proof.both ℝ _ q111 q132 q301 q269 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q285 q392 q16
                                         have q394 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps)
                                         have q395 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q393 q394
                                         have q396 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q390
                                         have q397 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q395 q391 q396
                                         have q398 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 246703559082660, 17856⟩) (⟨0, 2487760, 17856⟩) (⟨0, 246703561570420, 17856⟩) rfl
                                         have q399 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 246703561570420, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q367
                                         have q400 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q398 q399
                                         have q401 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q390)
                                           (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 246703561570420, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q367)
                                         have q402 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q397 q400 q401
                                         have q403 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q214 q383 q402
                                         have q404 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                                         have q405 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                         have q406 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                         have q407 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q405 q406
                                         have q408 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q70 q407)
                                         have q409 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q410 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q405 q409 q16
                                         have q411 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q23 rfl
                                         have q412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q75 rfl
                                         have q413 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q411 q412 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                         have q414 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q404 q413 (RankCircuits.Cash.L.negD _ _ 1 q410 q408)
                                         have q415 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                         have q416 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q172 q415 q16
                                         have q417 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                           (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                           (RankCircuits.Cash.L.negD _ _ _ q416 q414)
                                         have q418 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨427504694996232486039, 0, 44642499999⟩) (⟨0, 427504694996232486039, 44642499999⟩) q23 rfl
                                         have q419 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨427504694996232486039, 0, 44642499999⟩) (⟨246703561570420, 0, 17856⟩) q75 rfl
                                         have q420 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q418 q419 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                         have q421 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q417 q80 q420
                                         have q422 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q89 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q423 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q89 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q424 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q325)
                                         have q425 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q423 q424
                                         have q426 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q92 q324 q36 q422 q425
                                         have q427 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q325 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q428 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q89) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q325) q109 (RankCircuits.Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ q325) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q423 q427 q16
                                         have q429 := RankCircuits.Cash.L.negD _ _ 4 q428 (RankCircuits.Cash.L.packD _ _ q426)
                                         have q430 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q89) rfl
                                         have q431 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q325) rfl
                                         let q432 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q325
                                         have q433 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q430 q431 (@RankCircuits.Cash.Proof.aj ℝ q3 q95 q432)
                                         have q434 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q282 q433 q429
                                         have q435 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q95 q432) RankCircuits.Cash.Proof.Kind.eq q434
                                         have q436 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q89) rfl
                                         have q437 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q325) rfl
                                         have q438 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q89) (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q325)
                                         have q439 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q436 q437 q438
                                         have q440 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q421 (RankCircuits.Cash.Proof.heqMul _ _ _ q435 q439) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                         have q441 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨427504694996232486039, 0, 44642499999⟩) (⟨0, 427504694996232486039, 44642499999⟩) rfl
                                         have q442 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q89 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                         have q443 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q442 (@RankCircuits.Cash.Proof.azr ℝ q3 q305)
                                         have q444 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q441 q443 (@RankCircuits.Cash.Proof.azl ℝ q3 q305)
                                         have q445 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 246703561570420, 17856⟩) (⟨246703561570420, 0, 17856⟩) rfl
                                         have q446 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q325 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                         have q447 := @RankCircuits.Cash.Proof.left1 ℝ _ q306 q334 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q325) RankCircuits.Cash.Proof.z q306 q446 (@RankCircuits.Cash.Proof.azr ℝ q3 q306)
                                         have q448 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q445 q447 (@RankCircuits.Cash.Proof.azl ℝ q3 q306)
                                         have q449 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q444 q448 (@RankCircuits.Cash.Proof.aj ℝ q3 q305 q306)
                                         have q450 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q403 q440 q449
                                         have q452 := fun (q1 : ¬Env.delta e * e.s ^ 10 < Env.delta e) => have q65 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q64 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                           have q67 := (fun (q2 : RankCircuits.Cash.L.D q10 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q11 q12 (@RankCircuits.Cash.Proof.left1 ℝ _ q4 _ q8 _ q4
                                           (@RankCircuits.Cash.Proof.cLeaf ℝ _ q7 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q4)) (@RankCircuits.Cash.Proof.left1 ℝ _ q6 _ _ _ q6 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q9 _ _ rfl)
                                           (@RankCircuits.Cash.Proof.azr ℝ _ q6)) _ _ 5 _ (@RankCircuits.Cash.L.topD ℝ q3 q4) (RankCircuits.Cash.L.refute _ _ q51) (RankCircuits.Cash.L.packD _ _ q65) q2 rfl :);
                                           have q68 := (@RankCircuits.Cash.L.unpackD ℝ q3 q10 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q67) :);
                                           have q451 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q68 q450 (@RankCircuits.Cash.Proof.both ℝ _ q6 _ q305 q306 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q5 _ _
                                           (@Eq.refl Bool true)) q308 q16) :); (RankCircuits.Cash.Proof.hfalse q451 :)
                                         exact Classical.byContradiction q452))
  have h (q) : q ∈ K.cone ↔ BrickCone e b q := by
    rw [hK, Brick.chi_apply]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₁, by rw [mul_assoc]; exact h₂ none,
        fun i => by rw [mul_assoc]; exact h₂ (some (.inr i)),
        fun i => h₂ (some (.inl i))⟩
    · intro hq
      refine ⟨hq.travel_nonneg, fun
        | none => by simpa only [c,w, mul_assoc] using hq.vertical
        | some (.inr i) => by simpa only [c,w, mul_assoc] using hq.tags i
        | some (.inl i) => hq.ball i⟩
  rw [brickSector, zoneOf_eq h]
  exact h p

set_option maxHeartbeats 4000000 in
theorem BrickCone.vertical_hi (hp : BrickCone e b p) (v : e.Valid) :
    p none ≤ 2 * e.delta * b.travel p := by
  have : e.s^10 ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                           let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           let q4 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 2 RankCircuits.Cash.Proof.eps
                           let q5 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1 q4)
                           let q6 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q5) 1 RankCircuits.Cash.Proof.eps
                           let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                           have q8 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q5
                           have q9 := @RankCircuits.Cash.L.linkOne ℝ q3 RankCircuits.Cash.L.Rules.realLaw
                           have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q11 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.azl ℝ q3 q5)
                           let q14 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                           have q15 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                           have q16 := RankCircuits.Cash.Proof.preB (Nat.cast e.d) _ _ _ 1 1 q15
                           have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                           let q19 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 1 RankCircuits.Cash.Proof.eps
                           let q20 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19
                           have q21 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q20
                           have q22 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                           have q23 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨8, 0, 0⟩) rfl
                           have q24 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨125, 0, 0⟩) rfl
                           have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨125, 0, 0⟩) (⟨1000, 0, 0⟩) q15 rfl
                           have q26 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                           have q27 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl
                           have q28 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                           have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q15 rfl
                           have q30 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩)
                             (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                           have q31 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.L.linkAtom ℝ _ _ _)
                             (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q15 rfl) (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q26 q27 q28 q29 q30
                           have q32 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                           have q33 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q31 q22 q23 q24 q25 q32
                           have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1000, 0⟩) (⟨1000, 0, 0⟩) rfl
                           have q35 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q20 (RankCircuits.Cash.Proof.leaf
                             ⟨1000, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q20 q34 (@RankCircuits.Cash.Proof.azl ℝ q3 q20)
                           have q36 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1000, 0, 0⟩) rfl
                           have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) q15 rfl
                           have q38 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
                           have q39 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q36 q37 (RankCircuits.Cash.L.packD _ _ q38)
                           have q40 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999⟩) rfl
                           have q41 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast e.d)
                           have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                           have q43 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 1000) q42
                           have q44 := @RankCircuits.Cash.Proof.ajs ℝ q3 q20 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps)
                           have q45 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q41 q43 q44
                           have q46 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q45 (And.left (Env.Valid.scales v))
                           have q47 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q48 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                           have q49 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q34 q47 q48
                           have q50 := RankCircuits.Cash.L.negD _ _ 5 q49 (RankCircuits.Cash.L.packD _ _ q46)
                           have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) q15 rfl
                           have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q19) rfl
                           have q53 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q51 q52 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                           have q54 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q40 q53 q50
                           have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q19 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
                           have q57 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q55 q56 q48
                           have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) q15 rfl
                           have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q19) rfl
                           have q60 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q20
                           have q61 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q58 q59 q60
                           have q62 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q36 q61 (RankCircuits.Cash.L.negD _ _ _ q57 q54)
                           have q63 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩)
                             (⟨0, 3, 0⟩) rfl
                           have q64 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           let q65 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q20) 1 RankCircuits.Cash.Proof.eps
                           have q66 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q67 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q64 q66 q48
                           have q68 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q67 q63 q48
                           let q69 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q65)) (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                             (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                           have q70 := RankCircuits.Cash.L.negD _ _ _ q68 (@RankCircuits.Cash.L.topD ℝ q3 q69)
                           have q72 := fun (q18 : RankCircuits.Cash.L.D q20 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q21 q33 q35 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                             (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                             (@RankCircuits.Cash.Proof.azr ℝ _ _)) _ _ _ 7 q18 q39 q62 q70 rfl
                           have q74 := fun (q13 : RankCircuits.Cash.L.D q14 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _ (RankCircuits.Cash.L.refute _ _ q72) (RankCircuits.Cash.L.refute _ _ q72) q13 rfl
                           have q75 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q48
                           let q76 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps)
                           have q77 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q75 (@RankCircuits.Cash.Proof.azr ℝ q3 q76)
                           have q78 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q77 (And.left (And.right (Env.Valid.scales v)))
                           have q80 := fun (q12 : RankCircuits.Cash.L.D q5 6) => RankCircuits.Cash.L.Product.conflict _ _ _ (@RankCircuits.Cash.Proof.mLeaf ℝ _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.preR ℝ _ _ q4 _ q4 1
                             (@RankCircuits.Cash.Proof.epsR ℝ _ q4)) rfl) _ 1 _ (RankCircuits.Cash.L.refute _ _ q74) (RankCircuits.Cash.L.packD _ _ q78) q12 rfl
                           have q81 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                           have q82 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q41) q17
                           have q83 := RankCircuits.Cash.Proof.preR e.s _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q4)
                           have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
                           have q85 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q82 (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q84
                           have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre e.s 1 q4) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q87 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q85 q86) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                           have q88 := And.left (And.right (And.right (Env.Valid.scales v)))
                           have q89 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q87 q88
                           have q90 := RankCircuits.Cash.L.negD _ _ 5 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q5 _ _ _ q55 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q48) (RankCircuits.Cash.L.packD _ _ q89)
                           have q92 := fun (q2 : RankCircuits.Cash.L.D q7 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q8 q9 q11 (@RankCircuits.Cash.Proof.azr ℝ q3 q7) _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q80) q81 q90 q2 rfl
                           have q93 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q94 := RankCircuits.Cash.L.negD _ _ _ q93 (RankCircuits.Cash.L.refute _ _ q92)
                           let q95 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                           have q96 := @RankCircuits.Cash.L.unpackD ℝ q3 q95 RankCircuits.Cash.Proof.Kind.ge q94
                           have q97 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                           have q98 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                             (⟨1, 0, 0⟩) rfl
                           have q99 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                           have q100 := RankCircuits.Cash.L.log2Upper _ _ q26 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q98 q99)
                           have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q15 rfl
                           have q102 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                           have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q102 rfl
                           have q104 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q101 q103 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                           have q105 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q97 q104 (RankCircuits.Cash.L.packD _ _ q100)
                           have q106 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                             (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q105
                           have q107 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨427504694996232486039, 0, 446424999999⟩) rfl
                           have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨427504694996232486039, 0, 446424999999⟩) (⟨427504694996232486039, 0, 446424999999⟩) q15 rfl
                           have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨427504694996232486039, 0, 446424999999⟩) (⟨0, 24670355801124, 17856⟩) q102 rfl
                           have q110 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q108 q109 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                           have q111 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q106 q107 q110
                           let q113 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 10 RankCircuits.Cash.Proof.eps)
                           let q114 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q113) 1 RankCircuits.Cash.Proof.eps
                           let q115 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q114
                           have q116 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q113
                           have q117 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.azl ℝ q3 q113)
                           have q118 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre e.s 10 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q119 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q55 q118 q48
                           have q120 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre e.s 10 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q121 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q10 q120 q48
                           have q122 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s)
                           have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 1 1 q15) rfl
                           have q124 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q122 q123
                           have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 2 q15) rfl
                           have q126 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q124 q125
                           have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 4 1 q15) rfl
                           have q128 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q126 (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q127
                           have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 5 5 q15) rfl
                           have q130 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q128 q129
                           have q131 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q55
                           have q132 := @RankCircuits.Cash.Proof.ajs ℝ q3 q113 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                           have q133 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q130 q131 q132
                           have q139 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 9⟩) rfl
                           have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q114) (@Eq.refl Bool true)
                           have q143 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 35713⟩) rfl
                           have q144 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                           have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q144 rfl
                           have q146 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                           have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨35714, 0, 0⟩) (⟨1, 0, 0⟩) (⟨35714, 0, 0⟩) q146 rfl
                           have q148 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                           have q149 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨35714, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                           have q150 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q148 q149
                           have q151 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q26 q22 q28 q24 q145 q147 q150 (@Eq.refl Bool true)
                           have q152 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                           have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨35714, 0, 0⟩) (⟨1, 0, 35713⟩) (⟨1, 0, 0⟩) q152 rfl
                           have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 35713⟩) (⟨0, 124388, 17856⟩) q102 rfl
                           have q155 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q153 q154 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                           have q156 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q143 q155 (RankCircuits.Cash.L.packD _ _ q151)
                           have q157 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 124388, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q156
                           have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q152 rfl
                           have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 124388, 17856⟩) (⟨2, 0, 0⟩) (⟨0, 248776, 17856⟩) q102 rfl
                           have q160 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q158 q159 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                           have q161 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q157 q28 q160
                           have q163 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                           have q164 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           let q165 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q65
                           have q166 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q164 (@RankCircuits.Cash.Proof.azl ℝ q3 q165)
                           have q167 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q166 q163 (@RankCircuits.Cash.Proof.azr ℝ q3 q165)
                           have q169 := fun (q162 : RankCircuits.Cash.L.D q69 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q21 q33 q35 q167 _ _ _ 2 (@RankCircuits.Cash.L.topD ℝ q3 q20) q39 q62
                             (RankCircuits.Cash.L.negD _ _ _ q68 q162) (@Eq.refl Bool true)
                           have q170 := RankCircuits.Cash.L.negD _ _ _ q68 (RankCircuits.Cash.L.refute _ _ q169)
                           have q171 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                             (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q165) (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                             (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.ge q170
                           have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨2, 0, 0⟩) (⟨0, 6, 0⟩) q102 rfl
                           have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q152 rfl
                           have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q65) rfl
                           have q175 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q173 q174 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                           let q176 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q65
                           have q177 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q176) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                           have q178 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q175 q172 q177
                           have q179 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q171 q28 q178
                           let q180 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 5 RankCircuits.Cash.Proof.eps)
                           have q181 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q180
                           let q182 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q180) 1 RankCircuits.Cash.Proof.eps
                           have q183 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q182 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                           have q184 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q182 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                           have q185 := @RankCircuits.Cash.Proof.left1 ℝ _ q115 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q182) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q182) RankCircuits.Cash.Proof.z q115 q184
                             (@RankCircuits.Cash.Proof.azr ℝ q3 q115)
                           have q186 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q181 q116 q129 q183 q185
                           have q187 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q186)
                           have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 9⟩) (⟨0, 1, 9⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q114) rfl
                           have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 9⟩) (⟨1, 0, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q182) (@Eq.refl Bool true)
                           let q190 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 9⟩ q114
                           let q191 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 4⟩ q182
                           have q192 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q188 q189 (@RankCircuits.Cash.Proof.aj ℝ q3 q190 q191)
                           have q193 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl
                           let q194 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps)
                           have q195 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q194
                           let q196 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 4 RankCircuits.Cash.Proof.eps)
                           have q197 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q196
                           let q198 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q194) 1 RankCircuits.Cash.Proof.eps
                           have q199 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q198 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                           have q200 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q198 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                           let q201 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q196) 1 RankCircuits.Cash.Proof.eps
                           let q202 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q201
                           have q203 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q200 (@RankCircuits.Cash.Proof.azl ℝ q3 q202)
                           have q204 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q195 q197 q125 q199 q203
                           have q205 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q201 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q206 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q200 q205 q48
                           have q207 := RankCircuits.Cash.L.negD _ _ 4 q206 (RankCircuits.Cash.L.packD _ _ q204)
                           have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q198) (@Eq.refl Bool true)
                           have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q201) rfl
                           let q210 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q198
                           let q211 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q201
                           have q212 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q208 q209 (@RankCircuits.Cash.Proof.aj ℝ q3 q210 q211)
                           have q213 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q193 q212 q207
                           have q214 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q210 q211) RankCircuits.Cash.Proof.Kind.eq q213
                           have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 4⟩) (⟨2, 0, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q198) rfl
                           have q216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 4⟩) (⟨0, 1, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q201) rfl
                           let q217 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 4⟩ q198
                           let q218 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 4⟩ q201
                           have q219 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q215 q216 (@RankCircuits.Cash.Proof.aj ℝ q3 q217 q218)
                           have q220 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q187 q192) (RankCircuits.Cash.Proof.heqMul _ _ _ q214 q219) (@RankCircuits.Cash.Proof.right0 ℝ _ q217 q218 _ _ _
                             (@RankCircuits.Cash.Proof.left1 ℝ _ q190 q191 q217 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q191 q217) (@RankCircuits.Cash.Proof.aj ℝ _ q190 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q218))
                           let q221 := RankCircuits.Cash.Proof.node q191 q217
                           let q222 := RankCircuits.Cash.Proof.node q176 q221
                           have q223 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q222
                           have q224 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q176 q221) q223
                           let q225 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q222
                           have q226 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q224 (@RankCircuits.Cash.Proof.aj ℝ q3 q190 q225)
                           have q227 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q218
                           have q228 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q190 q225) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                             (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q218)
                           have q229 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q226 q227 q228
                           have q230 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q179 q220 q229
                           have q231 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                           have q232 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q222 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q222 q231 (@RankCircuits.Cash.Proof.azl ℝ q3 q222)
                           have q233 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q232 (@RankCircuits.Cash.Proof.aj ℝ q3 q190 q222)
                           have q234 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             (⟨0, 248776, 17856⟩) (⟨0, 6, 0⟩) (⟨0, 355918, 17856⟩) rfl
                           have q235 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 355918, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q218
                           have q236 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q234 q235
                           have q237 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q190 q222) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 355918, 17856⟩ (RankCircuits.Cash.Proof.pre
                             (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q218)
                           have q238 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q233 q236 q237
                           have q239 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q161 q230 q238
                           have q240 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q114 (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) rfl
                           have q241 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps)
                           have q242 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q240 q241
                           have q243 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) q222
                           have q244 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q242 q243
                           have q245 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             (⟨0, 24670355801124, 17856⟩) (⟨0, 355918, 17856⟩) (⟨0, 24670356157042, 17856⟩) rfl
                           have q246 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 24670356157042, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q218
                           have q247 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q245 q246
                           have q248 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) q222) (RankCircuits.Cash.Proof.node
                             (RankCircuits.Cash.Proof.leaf ⟨0, 24670356157042, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q218)
                           have q249 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q244 q247 q248
                           have q251 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q76
                           let q252 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q76) 1 RankCircuits.Cash.Proof.eps
                           have q253 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q252 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                           have q254 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q252 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                           have q255 := @RankCircuits.Cash.Proof.left1 ℝ _ q210 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q252) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q252) RankCircuits.Cash.Proof.z q210 q254
                             (@RankCircuits.Cash.Proof.azr ℝ q3 q210)
                           have q256 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q251 q195 q123 q253 q255
                           have q257 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q256)
                           have q258 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 4⟩) (⟨0, 2, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q198) rfl
                           have q259 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 4⟩) (⟨4, 0, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q252) rfl
                           let q260 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 4⟩ q198
                           have q261 := @RankCircuits.Cash.Proof.aj ℝ q3 q260 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 4⟩ q252)
                           have q262 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q258 q259 q261
                           have q263 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                           have q264 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                           have q265 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                           have q266 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q264 q265
                           have q267 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q26 q266)
                           have q268 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q269 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q264 q268 q48
                           have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q15 rfl
                           have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q102 rfl
                           have q272 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q270 q271 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                           have q273 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q263 q272 (RankCircuits.Cash.L.negD _ _ 1 q269 q267)
                           have q274 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                           have q275 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q55 q274 q48
                           have q276 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                             (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                             (RankCircuits.Cash.L.negD _ _ _ q275 q273)
                           have q277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨427504694996232486039, 0, 446424999999⟩) (⟨0, 427504694996232486039, 446424999999⟩) q15 rfl
                           have q278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨427504694996232486039, 0, 446424999999⟩) (⟨24670356157042, 0, 17856⟩) q102 rfl
                           have q279 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q277 q278 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                           have q280 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q276 q107 q279
                           have q281 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q257 q262) q280 (@RankCircuits.Cash.Proof.both ℝ _ q260 _ _ _ _ _ _
                             (@RankCircuits.Cash.Proof.ajs ℝ _ q260 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                           have q282 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q14
                           have q283 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q65 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                           have q284 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q65 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                           let q285 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q14) 1 RankCircuits.Cash.Proof.eps
                           let q286 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q285
                           have q287 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q284 (@RankCircuits.Cash.Proof.azl ℝ q3 q286)
                           have q288 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q21 q282 q17 q283 q287
                           have q289 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q285 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q290 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q284 q289 q48
                           have q291 := RankCircuits.Cash.L.negD _ _ 4 q290 (RankCircuits.Cash.L.packD _ _ q288)
                           have q292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q65) rfl
                           have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q285) rfl
                           have q294 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q292 q293 (@RankCircuits.Cash.Proof.aj ℝ _ q165 _)
                           have q295 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q193 q294 q291
                           have q296 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q165 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q285)) RankCircuits.Cash.Proof.Kind.eq q295
                           have q297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q65) rfl
                           have q298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q285) rfl
                           have q299 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q297 q298 (@RankCircuits.Cash.Proof.aj ℝ _ _ q286)
                           let q301 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q252
                           let q302 := RankCircuits.Cash.Proof.node q301 (RankCircuits.Cash.Proof.node q286 q95)
                           have q303 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q252 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q304 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q285 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q305 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q285) q7 q286 RankCircuits.Cash.Proof.z q7 q304 (@RankCircuits.Cash.Proof.azl ℝ q3 q7)
                           have q306 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q303 q305 (@RankCircuits.Cash.Proof.azl ℝ q3 q7)
                           have q307 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q282 q251 q8 q84 (@RankCircuits.Cash.Proof.ajs ℝ q3 q286 q301) q306
                           have q308 := @RankCircuits.Cash.L.weaken ℝ _ q5 1 3 rfl (RankCircuits.Cash.L.refute _ _ q80)
                           have q309 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q252 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q310 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q311 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q289 q310 q48
                           have q312 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q309 q311 q48
                           have q314 := fun (q300 : RankCircuits.Cash.L.D q302 3) => RankCircuits.Cash.L.orClash _ _ _ _ q307 q308 (RankCircuits.Cash.L.negD _ _ _ q312 q300)
                           have q315 := @RankCircuits.Cash.L.unpackD ℝ q3 q302 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q314)
                           have q316 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q252) rfl
                           have q317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q285) rfl
                           have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q6) rfl
                           have q319 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q317 q318 (@RankCircuits.Cash.Proof.aj ℝ _ _ q7)
                           let q320 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q252
                           have q321 := @RankCircuits.Cash.Proof.aj ℝ q3 q320 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q285) q7)
                           have q322 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q316 q319 q321
                           have q323 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q296 q299) (RankCircuits.Cash.Proof.heqMul _ _ _ q315 q322) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q286 _ _ _
                             (@RankCircuits.Cash.Proof.right1 ℝ _ q320 _ q286 q7 _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ q7 q286 _ q7 q289 (@RankCircuits.Cash.Proof.azl ℝ q3 q7)) (@RankCircuits.Cash.Proof.aj ℝ _ q320 q7))
                             (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                           let q325 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q182
                           let q326 := RankCircuits.Cash.Proof.node q325 (RankCircuits.Cash.Proof.node q320 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q201))
                           have q327 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q201 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q328 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q303 q327 q48
                           have q329 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q328 (@RankCircuits.Cash.Proof.azr ℝ q3 q325)
                           have q330 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q197 q251 q181 q127 (@RankCircuits.Cash.Proof.ajs ℝ q3 q202 q301) q329
                           have q335 := fun (q333 : RankCircuits.Cash.L.D q194 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q123 1 1 _ (RankCircuits.Cash.L.packD _ _ q78) (RankCircuits.Cash.L.packD _ _ q78) q333 rfl
                           have q337 := fun (q332 : RankCircuits.Cash.L.D q196 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q125 _ _ _ (RankCircuits.Cash.L.refute _ _ q335) (RankCircuits.Cash.L.refute _ _ q335) q332 rfl
                           have q339 := fun (q331 : RankCircuits.Cash.L.D q180 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q127 _ 1 _ (RankCircuits.Cash.L.refute _ _ q337) (RankCircuits.Cash.L.packD _ _ q78) q331 rfl
                           have q340 := @RankCircuits.Cash.L.weaken ℝ _ q180 1 3 rfl (RankCircuits.Cash.L.refute _ _ q339)
                           have q342 := fun (q324 : RankCircuits.Cash.L.D q326 3) => RankCircuits.Cash.L.orClash _ _ _ _ q330 q340 q324
                           have q343 := @RankCircuits.Cash.L.unpackD ℝ q3 q326 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q342)
                           have q344 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 4⟩) (⟨0, 1, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q182) rfl
                           have q345 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q252) rfl
                           have q346 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q201) rfl
                           have q347 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q345 q346 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                           let q348 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 4⟩ q182
                           let q349 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 4⟩ q201
                           have q350 := @RankCircuits.Cash.Proof.aj ℝ q3 q348 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 4⟩ q252) q349)
                           have q351 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q344 q347 q350
                           let q352 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q65
                           have q353 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q252 (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 4, 4⟩) rfl
                           let q354 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 4⟩ q252
                           let q355 := RankCircuits.Cash.Proof.node q7 q349
                           have q356 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q353 (@RankCircuits.Cash.Proof.aj ℝ q3 q7 q349) (@RankCircuits.Cash.Proof.aj ℝ q3 q354 q355)
                           have q357 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q352 q348) (RankCircuits.Cash.Proof.node q354 q355)
                           have q358 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q352 q348) q356 q357
                           have q359 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q323 (RankCircuits.Cash.Proof.heqMul _ _ _ q343 q351) q358
                           let q360 := RankCircuits.Cash.Proof.node q348 q260
                           have q361 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q260 q348) (@RankCircuits.Cash.Proof.aj ℝ q3 q352 q360)
                           let q362 := RankCircuits.Cash.Proof.node q352 q360
                           have q363 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 446424999999⟩ RankCircuits.Cash.Proof.eps) q362
                           have q364 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q361 q363
                           have q365 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q252 (⟨4, 0, 4⟩) (⟨0, 4, 4⟩) rfl
                           have q366 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨24670356157042, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                           have q367 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q365 q366
                           have q368 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨24670356157042, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q355
                           have q369 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q367 q368
                           have q370 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 446424999999⟩ RankCircuits.Cash.Proof.eps) q362) (RankCircuits.Cash.Proof.node
                             (RankCircuits.Cash.Proof.leaf ⟨24670356157042, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q355)
                           have q371 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q364 q369 q370
                           have q372 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q281 q359 q371
                           have q373 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨427504694996232486039, 0, 446424999999⟩) (⟨0, 427504694996232486039, 446424999999⟩) rfl
                           have q374 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q65 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                           have q375 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q182 (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) rfl
                           have q376 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q198 (⟨2, 0, 4⟩) (⟨0, 2, 4⟩) rfl
                           have q377 := @RankCircuits.Cash.Proof.both ℝ _ q191 q217 q348 q260 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q375 q376 q48
                           have q378 := @RankCircuits.Cash.Proof.both ℝ _ q176 q221 q352 q360 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q374 q377 q48
                           have q379 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) q222 (RankCircuits.Cash.Proof.leaf
                             ⟨0, 427504694996232486039, 446424999999⟩ RankCircuits.Cash.Proof.eps) q362 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q373 q378 q48
                           have q380 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             (⟨0, 24670356157042, 17856⟩) (⟨24670356157042, 0, 17856⟩) rfl
                           have q381 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q201 (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
                           have q382 := @RankCircuits.Cash.Proof.right1 ℝ _ q7 q349 q218 RankCircuits.Cash.Proof.z q7 q381 (@RankCircuits.Cash.Proof.azr ℝ q3 q7)
                           have q383 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 24670356157042, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q218 (RankCircuits.Cash.Proof.leaf ⟨24670356157042, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                             (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q355 RankCircuits.Cash.Proof.z q7 q7 q380 q382 (@RankCircuits.Cash.Proof.azl ℝ q3 q7)
                           have q384 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q379 q383 (@RankCircuits.Cash.Proof.azl ℝ q3 q7)
                           have q387 := fun (q1 : ¬e.s ^ 10 ≤ 1) => have q134 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q133 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                             have q135 := (RankCircuits.Cash.L.negD _ _ 1 q121 (RankCircuits.Cash.L.packD _ _ q134) :); have q137 := (fun (q112 : RankCircuits.Cash.L.D q115 6) =>
                             RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q116 q9 q117 (@RankCircuits.Cash.Proof.azr ℝ q3 q115) _ 1 1 _ (@RankCircuits.Cash.L.topD ℝ q3 q113) (RankCircuits.Cash.L.packD _ _ q38)
                             (RankCircuits.Cash.L.negD _ _ 2 q119 q135) q112 rfl :); have q138 := (@RankCircuits.Cash.L.unpackD ℝ q3 q115 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q137) :);
                             have q141 := (@RankCircuits.Cash.Proof.hmul ℝ _ RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt q115 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 9⟩ RankCircuits.Cash.Proof.eps)
                             (RankCircuits.Cash.Proof.leaf ⟨1, 0, 9⟩ q114) q138 q139 q140 :); have q142 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q111 q141
                             (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                             have q250 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q142 q239 q249 :);
                             have q385 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q250 q372 q384 :);
                             have q386 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q96 q385 q310 :); (RankCircuits.Cash.Proof.hfalse q386 :)
                           exact Classical.byContradiction q387)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q7 := @RankCircuits.Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (p none - Brick.travel b p * Env.delta e)
   have q10 := fun (q1 : ¬p none ≤ 2 * Env.delta e * Brick.travel b p) => have q3 : (0 : ℝ) < (Env.delta e) := ((Env.Valid.delta_pos v) :); have q4 : (0 : ℝ) ≤ (Brick.travel b p) := ((travel_nonneg hp) :);
     have q5 : ((2 * Env.delta e * Brick.travel b p) : ℝ) < (p none) := ((not_le.mp q1) :); have q6 : ((|p none - Brick.travel b p * Env.delta e|) : ℝ) ≤ (Brick.travel b p * Env.delta e * e.s ^ 10) := ((vertical hp) :);
     have q8 : ((p none - Brick.travel b p * Env.delta e) : ℝ) ≤ (|p none - Brick.travel b p * Env.delta e|) := ((And.left (And.right q7)) :);
     (lt_irrefl _ (by linear_combination (mul_nonneg (mul_nonneg (le_of_lt (sub_pos.mpr q3)) (sub_nonneg.mpr q4)) (sub_nonneg.mpr this)) + q5 + q6 + q8 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q10)

set_option maxHeartbeats 4000000 in
theorem GoodBrick.far_slope (hb : GoodBrick e b) (v : e.Valid)
    {q : Slope (Axis e.d)} (hq : q ∈ brickSector e b) :
    4 * (e.d : ℝ) < |q (.inr b.active)| := by
  rw [← Sector.dir_mem_cone, hb.cone v] at hq
  have hn := hq.vertical_hi v
  rw [dir_none, Brick.travel, dir_some] at hn
  (set_option backward.isDefEq.respectTransparency false in
   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let qq3 : ℝ := Nat.cast e.d
   let qq4 := q (Sum.inr b.active)
   let qq5 := |qq4|
   let qq7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let qq8 := b.shift b.active
   let qq9 := |qq8|
   let qq10 := RankCircuits.Cash.Proof.pre (Real.log qq9) 1 RankCircuits.Cash.Proof.eps
   let qq11 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq10
   have qq12 := @RankCircuits.Cash.L.linkOne ℝ qq7 RankCircuits.Cash.L.Rules.realLaw
   have qq13 := @RankCircuits.Cash.L.topD ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   let qq14 := RankCircuits.Cash.Proof.pre qq9 1 RankCircuits.Cash.Proof.eps
   have qq15 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq16 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq9) qq15
   have qq17 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq14)
   have qq18 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq7) qq16 qq17
   have qq19 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq18 (step hb)
   have qq20 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq21 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq22 := @RankCircuits.Cash.Proof.azl ℝ qq7 RankCircuits.Cash.Proof.z
   have qq23 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq20 qq21 qq22
   have qq24 := RankCircuits.Cash.L.negD _ _ 4 qq23 (RankCircuits.Cash.L.packD _ _ qq19)
   have qq26 := fun (qq6 : RankCircuits.Cash.L.D qq11 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ (@RankCircuits.Cash.L.linkGiven ℝ _ _ qq9 _ qq11 (@RankCircuits.Cash.Proof.normAtom ℝ _ qq9)
     (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) qq12 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ qq7 qq11) _ _ 4 _
     (@RankCircuits.Cash.L.topD ℝ _ _) qq13 qq24 qq6 rfl
   have qq27 := @RankCircuits.Cash.L.unpackD ℝ qq7 qq11 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ qq26)
   have qq28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq10) (@Eq.refl Bool true)
   have qq29 := @RankCircuits.Cash.Proof.heqMul ℝ _ qq11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq10) qq27 qq28
   have qq30 := @RankCircuits.Cash.Proof.hpos ℝ qq7 (⟨100000000, 0, 69314718⟩) rfl
   have qq31 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have qq32 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq33 := @RankCircuits.Cash.Proof.azr ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
   have qq34 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq32 qq33
   have qq35 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ qq31 qq34)
   have qq36 := @RankCircuits.Cash.Proof.epsL ℝ qq7 RankCircuits.Cash.Proof.eps
   have qq37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) qq36 rfl
   have qq38 := @RankCircuits.Cash.Proof.epsR ℝ qq7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have qq39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq38 rfl
   have qq40 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq37 qq39 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq41 := RankCircuits.Cash.L.posScaleD _ _ _ 1 qq30 qq40 qq35
   have qq42 := @RankCircuits.Cash.L.unpackD ℝ qq7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt qq41
   have qq43 := @RankCircuits.Cash.Proof.hpos ℝ qq7 (⟨856663789128581102069643, 0, 89284999999⟩) rfl
   have qq44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨856663789128581102069643, 0, 89284999999⟩) (⟨856663789128581102069643, 0, 89284999999⟩) qq36 rfl
   have qq45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨856663789128581102069643, 0, 89284999999⟩) (⟨0, 247180916690603940, 17856⟩) qq38 rfl
   have qq46 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq44 qq45 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq47 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq42 qq43 qq46
   let qq49 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.M 4 RankCircuits.Cash.Proof.eps)
   let qq50 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq49) 1 RankCircuits.Cash.Proof.eps
   let qq51 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq50
   let qq52 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.M 5 RankCircuits.Cash.Proof.eps)
   let qq53 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq52) 1 RankCircuits.Cash.Proof.eps
   let qq54 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.M 1 RankCircuits.Cash.Proof.eps)
   let qq55 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq54) 1 RankCircuits.Cash.Proof.eps
   let qq56 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq55
   let qq57 := RankCircuits.Cash.Proof.node qq51 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq53) qq56)
   have qq58 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq49
   have qq59 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq54
   have qq60 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq52
   have qq61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.M _ _ _ 4 1 qq36) rfl
   have qq62 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq63 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq64 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq53
   have qq65 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq63 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq64)
   have qq66 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq62 qq65 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq64)
   have qq67 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ qq58 qq59 qq60 qq61 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq51 qq56) qq66
   have qq70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.M _ _ _ 2 2 qq36) rfl
   let qq72 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.M 2 RankCircuits.Cash.Proof.eps)
   have qq73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.M _ _ _ 1 1 qq36) rfl
   let qq75 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.zmin 1 RankCircuits.Cash.Proof.eps)
   have qq76 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq75
   have qq77 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre e.zmin 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq78 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq77 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq54)
   have qq80 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 e.s)
   have qq81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 1 1 qq36) rfl
   have qq82 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq80 qq81
   have qq83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 1 qq36) rfl
   have qq84 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq82 (@RankCircuits.Cash.Proof.normAtom ℝ qq7 e.s) qq83
   have qq85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 3 3 qq36) rfl
   have qq86 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq84 qq85
   have qq87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 6 1 qq36) rfl
   have qq88 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq86 (@RankCircuits.Cash.Proof.normAtom ℝ qq7 e.s) qq87
   have qq89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 7 7 qq36) rfl
   have qq90 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq88 qq89
   have qq91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 14 1 qq36) rfl
   have qq92 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq90 (@RankCircuits.Cash.Proof.normAtom ℝ qq7 e.s) qq91
   have qq93 := RankCircuits.Cash.Proof.preB e.s _ _ _ 15 15 qq36
   have qq94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq93 rfl
   have qq95 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq92 qq94
   have qq96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 30 1 qq36) rfl
   have qq97 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq95 (@RankCircuits.Cash.Proof.normAtom ℝ qq7 e.s) qq96
   have qq98 := RankCircuits.Cash.Proof.preB e.s _ _ _ 31 31 qq36
   have qq99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq98 rfl
   have qq100 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq97 qq99
   have qq101 := RankCircuits.Cash.Proof.preB e.s _ _ _ 62 62 qq36
   have qq102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq101 rfl
   have qq103 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq100 qq102
   have qq104 := RankCircuits.Cash.Proof.preB e.s _ _ _ 124 1 qq36
   have qq105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq104 rfl
   have qq106 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq103 (@RankCircuits.Cash.Proof.normAtom ℝ qq7 e.s) qq105
   have qq107 := RankCircuits.Cash.Proof.preB e.s _ _ _ 125 125 qq36
   have qq108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq107 rfl
   have qq109 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq106 qq108
   have qq110 := RankCircuits.Cash.Proof.preB e.s _ _ _ 250 250 qq36
   have qq111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq110 rfl
   have qq112 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq109 qq111
   have qq113 := RankCircuits.Cash.Proof.preB e.s _ _ _ 500 500 qq36
   have qq114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq113 rfl
   have qq115 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq112 qq114
   let qq116 := e.s ^ 1000
   let qq117 := qq116⁻¹
   have qq118 := RankCircuits.Cash.Proof.invOther _ _ _ _ qq115 qq115 (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq117)
   have qq119 := @RankCircuits.Cash.Proof.normAtom ℝ qq7 (Real.log qq116⁻¹)
   let qq121 := RankCircuits.Cash.Proof.pre qq117 1 RankCircuits.Cash.Proof.eps
   have qq122 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq7 qq116)
   have qq128 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre e.s 1000 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq129 := RankCircuits.Cash.Proof.normNeg _ _ _ qq115 qq128
   have qq130 := @RankCircuits.Cash.Proof.azl ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1000 RankCircuits.Cash.Proof.eps))
   have qq131 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq7) qq129 qq130
   let qq135 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 500 RankCircuits.Cash.Proof.eps)
   let qq137 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 250 RankCircuits.Cash.Proof.eps)
   let qq139 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 125 RankCircuits.Cash.Proof.eps)
   let qq141 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 124 RankCircuits.Cash.Proof.eps)
   let qq143 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 62 RankCircuits.Cash.Proof.eps)
   let qq145 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 31 RankCircuits.Cash.Proof.eps)
   let qq147 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 30 RankCircuits.Cash.Proof.eps)
   let qq149 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 15 RankCircuits.Cash.Proof.eps)
   let qq151 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 14 RankCircuits.Cash.Proof.eps)
   let qq153 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 7 RankCircuits.Cash.Proof.eps)
   let qq155 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 6 RankCircuits.Cash.Proof.eps)
   let qq157 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 3 RankCircuits.Cash.Proof.eps)
   let qq159 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps)
   have qq160 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq7) qq22
   let qq161 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps)
   have qq162 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 e.s) qq160 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq161)
   have qq163 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq162 (And.left (And.right (Env.Valid.scales v)))
   have qq165 := fun (qq158 : RankCircuits.Cash.L.D qq159 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq81 1 1 _ (RankCircuits.Cash.L.packD _ _ qq163) (RankCircuits.Cash.L.packD _ _ qq163) qq158 rfl
   have qq167 := fun (qq156 : RankCircuits.Cash.L.D qq157 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq83 _ 1 _ (RankCircuits.Cash.L.refute _ _ qq165) (RankCircuits.Cash.L.packD _ _ qq163) qq156 rfl
   have qq169 := fun (qq154 : RankCircuits.Cash.L.D qq155 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq85 _ _ _ (RankCircuits.Cash.L.refute _ _ qq167) (RankCircuits.Cash.L.refute _ _ qq167) qq154 rfl
   have qq171 := fun (qq152 : RankCircuits.Cash.L.D qq153 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq87 _ 1 _ (RankCircuits.Cash.L.refute _ _ qq169) (RankCircuits.Cash.L.packD _ _ qq163) qq152 rfl
   have qq173 := fun (qq150 : RankCircuits.Cash.L.D qq151 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq89 _ _ _ (RankCircuits.Cash.L.refute _ _ qq171) (RankCircuits.Cash.L.refute _ _ qq171) qq150 rfl
   have qq175 := fun (qq148 : RankCircuits.Cash.L.D qq149 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq91 _ 1 _ (RankCircuits.Cash.L.refute _ _ qq173) (RankCircuits.Cash.L.packD _ _ qq163) qq148 rfl
   have qq177 := fun (qq146 : RankCircuits.Cash.L.D qq147 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq94 _ _ _ (RankCircuits.Cash.L.refute _ _ qq175) (RankCircuits.Cash.L.refute _ _ qq175) qq146 rfl
   have qq179 := fun (qq144 : RankCircuits.Cash.L.D qq145 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq96 _ 1 _ (RankCircuits.Cash.L.refute _ _ qq177) (RankCircuits.Cash.L.packD _ _ qq163) qq144 rfl
   have qq181 := fun (qq142 : RankCircuits.Cash.L.D qq143 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq99 _ _ _ (RankCircuits.Cash.L.refute _ _ qq179) (RankCircuits.Cash.L.refute _ _ qq179) qq142 rfl
   have qq183 := fun (qq140 : RankCircuits.Cash.L.D qq141 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq102 _ _ _ (RankCircuits.Cash.L.refute _ _ qq181) (RankCircuits.Cash.L.refute _ _ qq181) qq140 rfl
   have qq185 := fun (qq138 : RankCircuits.Cash.L.D qq139 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq105 _ 1 _ (RankCircuits.Cash.L.refute _ _ qq183) (RankCircuits.Cash.L.packD _ _ qq163) qq138 rfl
   have qq187 := fun (qq136 : RankCircuits.Cash.L.D qq137 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq108 _ _ _ (RankCircuits.Cash.L.refute _ _ qq185) (RankCircuits.Cash.L.refute _ _ qq185) qq136 rfl
   have qq189 := fun (qq134 : RankCircuits.Cash.L.D qq135 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq111 _ _ _ (RankCircuits.Cash.L.refute _ _ qq187) (RankCircuits.Cash.L.refute _ _ qq187) qq134 rfl
   have qq191 := fun (qq133 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1000 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq114 _ _ _
     (RankCircuits.Cash.L.refute _ _ qq189) (RankCircuits.Cash.L.refute _ _ qq189) qq133 rfl
   have qq192 := RankCircuits.Cash.L.negD _ _ _ qq128 (RankCircuits.Cash.L.refute _ _ qq191)
   have qq194 := fun (qq127 : qq116 ≤ 0) => have qq132 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq131 qq127 :); have qq193 := (RankCircuits.Cash.L.intersect _ 5 2
     (RankCircuits.Cash.L.packD _ _ qq132) qq192 :); (RankCircuits.Cash.L.botD _ qq193 :)
   have qq195 := fun (qq120 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq121) 6) => have qq126 := (fun (qq123 : 0 < qq117) => have qq124 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _
     (@RankCircuits.Cash.Proof.normSub ℝ _ qq117 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq117) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) qq22)
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) qq123 :); have qq125 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ qq124) qq120 :); (RankCircuits.Cash.L.botD _ qq125 :) :);
     (Or.elim (And.left (And.right qq122)) qq126 qq194 :)
   have qq196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq121) (@Eq.refl Bool true)
   have qq197 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 qq117 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq121) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq121)
     (@RankCircuits.Cash.Proof.normOne ℝ qq7) (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq117) qq196
   have qq198 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq7 1 qq116) qq197
   have qq199 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq121 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq200 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / qq116) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq121) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq121) qq198 qq199
   have qq201 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 e.zmin) qq200 (@RankCircuits.Cash.Proof.ajs ℝ _ qq75 _)
   have qq202 := And.right (And.right (And.right (Env.Valid.scales v)))
   have qq203 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq201 (And.left qq202)
   have qq204 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq121 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq205 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre e.zmin 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq206 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq121) qq75 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq121) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
     (RankCircuits.Cash.Proof.pre e.zmin 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq204 qq205 qq22
   have qq207 := RankCircuits.Cash.L.negD _ _ 5 qq206 (RankCircuits.Cash.L.packD _ _ qq203)
   have qq208 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq199 qq77 qq22
   have qq209 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq204 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq75)
   let qq210 := RankCircuits.Cash.Proof.pre (Real.log qq116⁻¹) 1 RankCircuits.Cash.Proof.eps
   have qq211 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq210 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq212 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq75) 1 RankCircuits.Cash.Proof.eps
   let qq213 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq212
   have qq214 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq211 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq213)
   let qq215 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq210
   let qq216 := RankCircuits.Cash.Proof.node qq213 qq215
   have qq218 := fun (qq79 : RankCircuits.Cash.L.D qq75 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ qq76 (RankCircuits.Cash.L.linkGiven _ _ _ qq118 qq119) qq209 qq214 _ _ 5 _ qq79 (RankCircuits.Cash.L.refute _ _ qq195)
     (RankCircuits.Cash.L.negD _ _ 6 qq208 qq207) (@RankCircuits.Cash.L.topD ℝ qq7 qq216) (@Eq.refl Bool true)
   have qq219 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ qq54 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ qq75 _
     (@RankCircuits.Cash.Proof.normAtom ℝ qq7 e.zmin) qq205) (@RankCircuits.Cash.Proof.aj ℝ _ qq54 _)) (And.left (And.right qq202))
   have qq220 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq212 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq221 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq220 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq56)
   have qq222 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq212 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq223 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq222 qq63 qq22
   let qq224 := RankCircuits.Cash.Proof.node qq213 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq55)
   have qq225 := RankCircuits.Cash.L.negD _ _ _ qq223 (@RankCircuits.Cash.L.topD ℝ qq7 qq224)
   have qq227 := fun (qq74 : RankCircuits.Cash.L.D qq54 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ qq59 qq76 qq78 qq221 _ _ 5 7 qq74 (RankCircuits.Cash.L.refute _ _ qq218) (RankCircuits.Cash.L.packD _ _ qq219) qq225
     (@Eq.refl Bool true)
   have qq229 := fun (qq71 : RankCircuits.Cash.L.D qq72 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq73 _ _ _ (RankCircuits.Cash.L.refute _ _ qq227) (RankCircuits.Cash.L.refute _ _ qq227) qq71 rfl
   have qq231 := fun (qq69 : RankCircuits.Cash.L.D qq49 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq70 _ _ _ (RankCircuits.Cash.L.refute _ _ qq229) (RankCircuits.Cash.L.refute _ _ qq229) qq69 rfl
   have qq233 := fun (qq68 : RankCircuits.Cash.L.D qq52 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq61 _ _ _ (RankCircuits.Cash.L.refute _ _ qq231) (RankCircuits.Cash.L.refute _ _ qq227) qq68 rfl
   have qq234 := @RankCircuits.Cash.L.weaken ℝ _ qq52 1 3 rfl (RankCircuits.Cash.L.refute _ _ qq233)
   have qq235 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq236 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq237 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq238 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq53) qq56 qq64 (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq55) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq236 qq237 qq22
   have qq239 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq235 qq238 qq22
   have qq241 := fun (qq48 : RankCircuits.Cash.L.D qq57 3) => RankCircuits.Cash.L.orClash _ _ _ _ qq67 qq234 (RankCircuits.Cash.L.negD _ _ _ qq239 qq48)
   have qq242 := @RankCircuits.Cash.L.unpackD ℝ qq7 qq57 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ qq241)
   have qq243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq50) (@Eq.refl Bool true)
   have qq244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq53) (@Eq.refl Bool true)
   have qq245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq55) rfl
   let qq246 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq53
   let qq247 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq55
   have qq248 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq244 qq245 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq246 qq247)
   let qq249 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq50
   let qq250 := RankCircuits.Cash.Proof.node qq246 qq247
   have qq251 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq243 qq248 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq249 qq250)
   have qq252 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq47 (RankCircuits.Cash.Proof.heqMul _ _ _ qq242 qq251) (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq249 qq250 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ qq249)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ qq250) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let qq254 := RankCircuits.Cash.Proof.pre e.eps 1 RankCircuits.Cash.Proof.eps
   let qq255 := RankCircuits.Cash.Proof.pre e.M 10 qq254
   let qq256 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq255
   let qq257 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq256) 1 RankCircuits.Cash.Proof.eps
   let qq258 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq257
   have qq259 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq256
   have qq260 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq261 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq260 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq256)
   have qq263 := RankCircuits.Cash.Proof.preR e.M _ _ _ 10 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq254)
   have qq264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq263 rfl
   let qq265 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq254
   have qq266 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 e.eps) qq160 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq265)
   have qq267 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq266 (And.left (And.right (And.right qq202)))
   let qq269 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.M 10 RankCircuits.Cash.Proof.eps)
   have qq270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.M _ _ _ 5 5 qq36) rfl
   have qq272 := fun (qq268 : RankCircuits.Cash.L.D qq269 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq270 _ _ _ (RankCircuits.Cash.L.refute _ _ qq233) (RankCircuits.Cash.L.refute _ _ qq233) qq268 rfl
   have qq274 := fun (qq262 : RankCircuits.Cash.L.D qq256 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq264 1 _ _ (RankCircuits.Cash.L.packD _ _ qq267) (RankCircuits.Cash.L.refute _ _ qq272) qq262 rfl
   have qq275 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 e.M)
   have qq276 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq275 qq73
   have qq277 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq276 qq70
   have qq278 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq277 (@RankCircuits.Cash.Proof.normAtom ℝ qq7 e.M) qq61
   have qq279 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq278 qq270
   have qq280 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 e.eps) qq279 qq264
   have qq281 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq255 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq282 := RankCircuits.Cash.Proof.normNeg _ _ _ qq280 qq281
   have qq283 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq7) qq282 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq284 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq283 (And.right (And.right (And.right qq202)))
   have qq285 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq255 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq286 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq20 qq285 qq22
   have qq287 := RankCircuits.Cash.L.negD _ _ 5 qq286 (RankCircuits.Cash.L.packD _ _ qq284)
   have qq289 := fun (qq253 : RankCircuits.Cash.L.D qq258 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ qq259 qq12 qq261 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq258) _ _ 6 _
     (RankCircuits.Cash.L.refute _ _ qq274) qq13 qq287 qq253 rfl
   have qq290 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq257 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq291 := RankCircuits.Cash.L.negD _ _ _ qq290 (RankCircuits.Cash.L.refute _ _ qq289)
   let qq292 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq257
   have qq293 := @RankCircuits.Cash.L.unpackD ℝ qq7 qq292 RankCircuits.Cash.Proof.Kind.ge qq291
   have qq294 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq252 qq293 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ qq292 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ qq292) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have qq295 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq139
   have qq296 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq137
   let qq297 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq139) 1 RankCircuits.Cash.Proof.eps
   have qq298 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq297 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq299 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq297 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq300 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq137) 1 RankCircuits.Cash.Proof.eps
   let qq301 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq300
   have qq302 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq299 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq301)
   have qq303 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ qq295 qq296 qq108 qq298 qq302
   have qq304 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ qq303)
   have qq305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40, 0⟩) (⟨0, 40, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq300) (@Eq.refl Bool true)
   have qq306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 40, 0⟩) (⟨80, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq297) (@Eq.refl Bool true)
   let qq307 := RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ qq300
   let qq308 := RankCircuits.Cash.Proof.leaf ⟨80, 0, 0⟩ qq297
   have qq309 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq305 qq306 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq307 qq308)
   have qq310 := And.right (And.right (RankCircuits.Cash.L.Rules.abs qq8))
   have qq311 := @RankCircuits.Cash.Proof.normAtom ℝ qq7 (Real.log qq8)
   have qq312 := @RankCircuits.Cash.Proof.normAtom ℝ qq7 (Real.log qq9)
   have qq313 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq314 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Real.log qq9) qq11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq10) qq312 qq313
   let qq315 := RankCircuits.Cash.Proof.pre (Real.log qq8) 1 RankCircuits.Cash.Proof.eps
   let qq316 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq315
   have qq317 := @RankCircuits.Cash.Proof.ajs ℝ qq7 qq316 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq10)
   have qq318 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq311 qq314 qq317
   have qq319 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq318 qq310
   have qq320 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq321 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq315 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq322 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq315
   have qq323 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq10) qq316 qq11 qq322 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq320 qq321 qq22
   have qq324 := RankCircuits.Cash.L.negD _ _ 4 qq323 (RankCircuits.Cash.L.packD _ _ qq319)
   have qq325 := @RankCircuits.Cash.L.unpackD ℝ qq7 (RankCircuits.Cash.Proof.node qq11 qq322) RankCircuits.Cash.Proof.Kind.eq qq324
   have qq326 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq304 qq309) qq325 (@RankCircuits.Cash.Proof.left0 ℝ _ qq307 qq308 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ qq11 qq322 qq307 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ qq307 qq11) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq322)) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq308))
   let qq328 := RankCircuits.Cash.Proof.pre e.s 20 qq254
   let qq329 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq328
   let qq330 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq329) 1 RankCircuits.Cash.Proof.eps
   let qq331 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq330
   let qq332 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq328
   let qq333 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq332) 1 RankCircuits.Cash.Proof.eps
   let qq334 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq333
   let qq335 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node qq331 qq334) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have qq336 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq332
   have qq337 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq329
   have qq338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq328) rfl
   let qq339 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq333
   have qq340 := @RankCircuits.Cash.Proof.ajs ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) qq339
   have qq341 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq333 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq342 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq341 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq331)
   have qq343 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node qq331 qq334) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) qq339 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) qq331 RankCircuits.Cash.Proof.z qq331 qq342 qq32 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq331)
   have qq344 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ qq31 qq336 qq337 qq338 qq340 qq343
   have qq345 := @RankCircuits.Cash.Proof.hpos ℝ qq7 (⟨2, 0, 0⟩) rfl
   have qq346 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq328) rfl
   have qq348 := RankCircuits.Cash.Proof.preR e.s _ _ _ 20 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq254)
   have qq349 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq348 rfl
   let qq351 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 20 RankCircuits.Cash.Proof.eps)
   have qq352 := RankCircuits.Cash.Proof.preB e.s _ _ _ 10 10 qq36
   have qq353 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq352 rfl
   let qq355 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 10 RankCircuits.Cash.Proof.eps)
   have qq356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 5 5 qq36) rfl
   let qq358 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 5 RankCircuits.Cash.Proof.eps)
   have qq359 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 4 1 qq36) rfl
   let qq361 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 4 RankCircuits.Cash.Proof.eps)
   have qq362 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 2 qq36) rfl
   have qq364 := fun (qq360 : RankCircuits.Cash.L.D qq361 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq362 _ _ _ (RankCircuits.Cash.L.refute _ _ qq165) (RankCircuits.Cash.L.refute _ _ qq165) qq360 rfl
   have qq366 := fun (qq357 : RankCircuits.Cash.L.D qq358 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq359 _ 1 _ (RankCircuits.Cash.L.refute _ _ qq364) (RankCircuits.Cash.L.packD _ _ qq163) qq357 rfl
   have qq368 := fun (qq354 : RankCircuits.Cash.L.D qq355 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq356 _ _ _ (RankCircuits.Cash.L.refute _ _ qq366) (RankCircuits.Cash.L.refute _ _ qq366) qq354 rfl
   have qq370 := fun (qq350 : RankCircuits.Cash.L.D qq351 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq353 _ _ _ (RankCircuits.Cash.L.refute _ _ qq368) (RankCircuits.Cash.L.refute _ _ qq368) qq350 rfl
   have qq372 := fun (qq347 : RankCircuits.Cash.L.D qq332 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq349 1 _ _ (RankCircuits.Cash.L.packD _ _ qq267) (RankCircuits.Cash.L.refute _ _ qq370) qq347 rfl
   have qq373 := @RankCircuits.Cash.L.weaken ℝ _ qq332 1 3 rfl (RankCircuits.Cash.L.refute _ _ qq372)
   have qq374 := RankCircuits.Cash.L.posScaleD _ _ _ _ qq345 qq346 qq373
   have qq376 := fun (qq327 : RankCircuits.Cash.L.D qq335 3) => RankCircuits.Cash.L.orClash _ _ _ _ qq344 qq374 qq327
   have qq377 := @RankCircuits.Cash.L.unpackD ℝ qq7 qq335 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ qq376)
   have qq378 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq38 rfl
   have qq379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq330) (@Eq.refl Bool true)
   have qq380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq333) rfl
   let qq381 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq330
   have qq382 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq379 qq380 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq381 qq339)
   have qq383 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq381 qq339) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have qq384 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq382 qq378 qq383
   let qq386 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq153) 1 RankCircuits.Cash.Proof.eps
   let qq387 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq386
   let qq388 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq161) 1 RankCircuits.Cash.Proof.eps
   let qq389 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq155) 1 RankCircuits.Cash.Proof.eps
   let qq390 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node qq387 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq388)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq389)
   have qq391 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq155
   have qq392 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq161
   have qq393 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq153
   let qq394 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq389
   let qq395 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq388
   have qq396 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq389 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq397 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq388 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq398 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq397 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq387)
   have qq399 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq398 qq396 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq387)
   have qq400 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ qq391 qq392 qq393 qq87 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq394 qq395) qq399
   have qq401 := @RankCircuits.Cash.L.weaken ℝ _ qq153 1 3 rfl (RankCircuits.Cash.L.refute _ _ qq171)
   have qq403 := fun (qq385 : RankCircuits.Cash.L.D qq390 3) => RankCircuits.Cash.L.orClash _ _ _ _ qq400 qq401 qq385
   have qq404 := @RankCircuits.Cash.L.unpackD ℝ qq7 qq390 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ qq403)
   have qq405 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1280, 0⟩) (⟨1280, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq389) rfl
   have qq406 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1280, 0⟩) (⟨0, 1280, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq386) (@Eq.refl Bool true)
   have qq407 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1280, 0⟩) (⟨1280, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq388) rfl
   let qq408 := RankCircuits.Cash.Proof.leaf ⟨0, 1280, 0⟩ qq386
   let qq409 := RankCircuits.Cash.Proof.leaf ⟨1280, 0, 0⟩ qq388
   have qq410 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq406 qq407 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq408 qq409)
   let qq411 := RankCircuits.Cash.Proof.leaf ⟨1280, 0, 0⟩ qq389
   have qq412 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq408 qq409) qq411
   have qq413 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq410 qq405 qq412
   let qq414 := RankCircuits.Cash.Proof.node qq339 qq408
   have qq415 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq339 qq408) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq414 qq409)
   let qq416 := RankCircuits.Cash.Proof.node qq414 qq409
   have qq417 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq415 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq381 qq416)
   let qq418 := RankCircuits.Cash.Proof.node qq381 qq416
   have qq419 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq417 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq418 qq411)
   have qq420 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq418 qq411) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have qq421 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq419 qq420
   have qq422 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq377 qq384) (RankCircuits.Cash.Proof.heqMul _ _ _ qq404 qq413) qq421
   have qq423 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq355
   have qq424 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq351
   let qq425 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq355) 1 RankCircuits.Cash.Proof.eps
   have qq426 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq425 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq427 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq425 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq428 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq351) 1 RankCircuits.Cash.Proof.eps
   let qq429 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq428
   have qq430 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq427 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq429)
   have qq431 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ qq423 qq424 qq353 qq426 qq430
   have qq432 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ qq431)
   have qq433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq428) (@Eq.refl Bool true)
   have qq434 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq425) (@Eq.refl Bool true)
   let qq435 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq428
   let qq436 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq425
   have qq437 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq433 qq434 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq435 qq436)
   let qq438 := RankCircuits.Cash.Proof.node qq414 qq435
   have qq439 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq414 qq435) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq438 qq409)
   let qq440 := RankCircuits.Cash.Proof.node qq438 qq409
   have qq441 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq439 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq381 qq440)
   let qq442 := RankCircuits.Cash.Proof.node qq381 qq440
   let qq443 := RankCircuits.Cash.Proof.node qq411 qq436
   have qq444 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq441 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq411 qq436) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq442 qq443)
   have qq445 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq442 qq443) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have qq446 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq444 qq445
   have qq447 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ qq422 (RankCircuits.Cash.Proof.heqMul _ _ _ qq432 qq437) qq446
   let qq448 := RankCircuits.Cash.Proof.node qq307 qq11
   let qq449 := RankCircuits.Cash.Proof.node qq448 qq438
   have qq450 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq448 qq438) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq449 qq409)
   let qq451 := RankCircuits.Cash.Proof.node qq449 qq409
   have qq452 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq450 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq381 qq451)
   let qq453 := RankCircuits.Cash.Proof.node qq411 qq322
   have qq454 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq322 qq411) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq453 qq436)
   let qq455 := RankCircuits.Cash.Proof.node qq381 qq451
   let qq456 := RankCircuits.Cash.Proof.node qq453 qq436
   have qq457 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq452 qq454 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq455 qq456)
   have qq458 := @RankCircuits.Cash.Proof.aj ℝ qq7 qq308 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have qq459 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq455 qq456) (RankCircuits.Cash.Proof.node qq308 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have qq460 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq457 qq458 qq459
   have qq461 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ qq326 qq447 qq460
   let qq463 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq265) 1 RankCircuits.Cash.Proof.eps
   let qq464 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq463
   let qq465 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node qq339 qq435) qq464
   have qq466 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq265
   let qq467 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq463
   have qq468 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq428 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq469 := @RankCircuits.Cash.Proof.left1 ℝ _ qq339 qq435 qq429 RankCircuits.Cash.Proof.z qq339 qq468 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq339)
   have qq470 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq463 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq471 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node qq339 qq435) qq464 qq429 qq467 qq339 RankCircuits.Cash.Proof.z qq339 qq469 qq470 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq339)
   have qq472 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ qq466 qq424 qq336 qq349 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq467 qq429) qq471
   have qq474 := fun (qq462 : RankCircuits.Cash.L.D qq465 3) => RankCircuits.Cash.L.orClash _ _ _ _ qq472 qq373 qq462
   have qq475 := @RankCircuits.Cash.L.unpackD ℝ qq7 qq465 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ qq474)
   have qq476 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq463) rfl
   have qq477 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq333) rfl
   have qq478 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq428) rfl
   let qq479 := RankCircuits.Cash.Proof.node qq334 qq429
   have qq480 := @RankCircuits.Cash.Proof.mulL ℝ _ qq339 qq435 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq334 qq429 qq479 qq477 qq478 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq334 qq429)
   have qq481 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq480 qq476 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq479 qq467)
   let qq483 := RankCircuits.Cash.Proof.pre qq4 1 (RankCircuits.Cash.Proof.pre qq8 1 RankCircuits.Cash.Proof.eps)
   let qq484 := RankCircuits.Cash.Proof.pre e.s 20 (RankCircuits.Cash.Proof.pre e.eps 1 qq483)
   let qq485 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq484
   let qq486 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq485) 1 RankCircuits.Cash.Proof.eps
   let qq487 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq486
   let qq488 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq483
   let qq489 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq488) 1 RankCircuits.Cash.Proof.eps
   let qq490 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq489
   let qq491 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node qq331 qq487) qq490
   have qq492 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq488
   have qq493 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq485
   have qq494 := RankCircuits.Cash.Proof.preL e.eps _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq483)
   have qq495 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL e.s _ _ _ 20 qq494) (@Eq.refl Bool true)
   have qq496 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq489 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq497 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq330 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq498 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq486
   have qq499 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq497 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq498)
   have qq500 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq499 qq496 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq498)
   have qq501 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ qq337 qq492 qq493 qq495 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq331 qq490) qq500
   have qq502 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq484) rfl
   let qq504 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq484
   have qq505 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq260 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq485)
   have qq507 := @RankCircuits.Cash.Proof.hpos ℝ qq7 (⟨1, 0, 0⟩) rfl
   have qq508 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq82 qq362
   have qq509 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq508 (@RankCircuits.Cash.Proof.normAtom ℝ qq7 e.s) qq359
   have qq510 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq509 qq356
   have qq511 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq510 qq353
   have qq512 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 e.eps) qq511 qq349
   have qq513 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq7 2) qq512 qq338
   have qq514 := @RankCircuits.Cash.Proof.epsL ℝ qq7 (RankCircuits.Cash.Proof.pre qq8 1 RankCircuits.Cash.Proof.eps)
   have qq515 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL qq4 _ _ _ 1 qq514) rfl
   have qq516 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq4) (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq8) qq515
   have qq517 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq513 qq516 qq495
   have qq518 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq7) qq20
   have qq519 := @RankCircuits.Cash.Proof.ajs ℝ qq7 qq485 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have qq520 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have qq521 := RankCircuits.Cash.Proof.normSub (2 * Env.delta e * (qq4 * qq8)) _ _ _ _ qq517 qq518 qq519
   have qq522 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq521 hn
   have qq523 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq484 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq524 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq260 qq523 qq22
   have qq525 := RankCircuits.Cash.L.negD _ _ 5 qq524 (RankCircuits.Cash.L.packD _ _ qq522)
   have qq526 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq484 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq527 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq20 qq526 qq22
   have qq529 := fun (qq503 : RankCircuits.Cash.L.D qq504 6) => have qq506 := (RankCircuits.Cash.L.posScaleD _ _ _ _ qq345 qq502 qq503 :);
     (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ qq493 qq12 qq505 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq498) _ 1 5 _ qq506 (RankCircuits.Cash.L.packD _ _ qq507) (RankCircuits.Cash.L.negD _ _ 6 qq527 qq525)
        (@RankCircuits.Cash.L.topD ℝ qq7 qq498) rfl :)
   have qq530 := @RankCircuits.Cash.L.weaken ℝ _ qq504 1 3 rfl (RankCircuits.Cash.L.refute _ _ qq529)
   have qq531 := RankCircuits.Cash.L.posScaleD _ _ _ _ qq345 qq502 qq530
   have qq532 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq330 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq533 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq486 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq534 := @RankCircuits.Cash.Proof.both ℝ _ qq331 qq487 qq381 qq498 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq532 qq533 qq22
   have qq535 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq489 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq536 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq489
   have qq537 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node qq331 qq487) qq490
     (RankCircuits.Cash.Proof.node qq381 qq498) qq536 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq534 qq535 qq22
   have qq539 := fun (qq482 : RankCircuits.Cash.L.D qq491 3) => RankCircuits.Cash.L.orClash _ _ _ _ qq501 qq531 (RankCircuits.Cash.L.negD _ _ _ qq537 qq482)
   have qq540 := @RankCircuits.Cash.L.unpackD ℝ qq7 qq491 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ qq539)
   let qq542 := RankCircuits.Cash.Proof.pre qq3 2 (RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps)
   let qq543 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq542
   let qq544 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq543) 1 RankCircuits.Cash.Proof.eps
   let qq545 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq544
   have qq546 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq543
   have qq547 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq260 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq543)
   have qq549 := @RankCircuits.Cash.Proof.epsL ℝ qq7 (RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps)
   have qq550 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL qq3 _ _ _ 2 qq549) rfl
   let qq552 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq3 2 RankCircuits.Cash.Proof.eps)
   have qq553 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq3 _ _ _ 1 1 qq36) rfl
   let qq555 := RankCircuits.Cash.Proof.pre qq3 1 RankCircuits.Cash.Proof.eps
   let qq556 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq555
   have qq557 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq556
   have qq558 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have qq559 := @RankCircuits.Cash.Proof.hpos ℝ qq7 (⟨8, 0, 0⟩) rfl
   have qq560 := @RankCircuits.Cash.Proof.hpos ℝ qq7 (⟨125, 0, 0⟩) rfl
   have qq561 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨125, 0, 0⟩) (⟨1000, 0, 0⟩) qq36 rfl
   have qq562 := @RankCircuits.Cash.Proof.hpos ℝ qq7 (⟨4, 0, 0⟩) rfl
   have qq563 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) qq36 rfl
   have qq564 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨3, 0, 0⟩) rfl
   have qq565 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) qq36 rfl
   have qq566 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨2, 0, 0⟩) rfl
   have qq567 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ qq31 qq31 qq345 qq345 qq565 qq566
   have qq568 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ qq567 qq31 qq562 qq345 qq563 qq564
   have qq569 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have qq570 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ qq568 qq558 qq559 qq560 qq561 qq569
   have qq571 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 RankCircuits.Cash.Proof.eps (⟨0, 1000, 0⟩) (⟨1000, 0, 0⟩) rfl
   have qq572 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) qq556 (RankCircuits.Cash.Proof.leaf ⟨1000, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z qq556 qq571
     (@RankCircuits.Cash.Proof.azl ℝ qq7 qq556)
   have qq573 := @RankCircuits.Cash.Proof.hpos ℝ qq7 (⟨1000, 0, 0⟩) rfl
   have qq574 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) qq36 rfl
   have qq575 := RankCircuits.Cash.L.posScaleD _ _ _ 1 qq573 qq574 (RankCircuits.Cash.L.packD _ _ qq507)
   have qq576 := @RankCircuits.Cash.Proof.hpos ℝ qq7 (⟨1, 0, 999⟩) rfl
   have qq577 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 RankCircuits.Cash.Proof.eps (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
   have qq578 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq7 1000) qq577
   have qq579 := @RankCircuits.Cash.Proof.ajs ℝ qq7 qq556 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps)
   have qq580 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq3) qq578 qq579
   have qq581 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq580 (And.left (Env.Valid.scales v))
   have qq582 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq555 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq583 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq571 qq582 qq22
   have qq584 := RankCircuits.Cash.L.negD _ _ 5 qq583 (RankCircuits.Cash.L.packD _ _ qq581)
   have qq585 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) qq36 rfl
   have qq586 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq555) rfl
   have qq587 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq585 qq586 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq588 := RankCircuits.Cash.L.posScaleD _ _ _ 6 qq576 qq587 qq584
   have qq589 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq555 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
   have qq590 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq20 qq589 qq22
   have qq591 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) qq36 rfl
   have qq592 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq555) rfl
   have qq593 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) qq556
   have qq594 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq591 qq592 qq593
   have qq595 := RankCircuits.Cash.L.posScaleD _ _ _ 5 qq573 qq594 (RankCircuits.Cash.L.negD _ _ _ qq590 qq588)
   have qq596 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
   have qq597 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq598 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq596 qq597 qq22
   let qq599 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq556) 1 RankCircuits.Cash.Proof.eps
   let qq600 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq599
   have qq601 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq598 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq600)
   let qq602 := RankCircuits.Cash.Proof.node qq600 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have qq604 := fun (qq554 : RankCircuits.Cash.L.D qq556 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ qq557 qq570 qq572 qq601 _ _ _ _ qq554 qq575 qq595 (@RankCircuits.Cash.L.topD ℝ qq7 qq602) (@Eq.refl Bool true)
   have qq606 := fun (qq551 : RankCircuits.Cash.L.D qq552 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq553 _ _ _ (RankCircuits.Cash.L.refute _ _ qq604) (RankCircuits.Cash.L.refute _ _ qq604) qq551 rfl
   have qq608 := fun (qq548 : RankCircuits.Cash.L.D qq543 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq550 _ 1 _ (RankCircuits.Cash.L.refute _ _ qq606) (RankCircuits.Cash.L.packD _ _ qq163) qq548 (@Eq.refl Bool true)
   have qq609 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq3)
   have qq610 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq609 qq553
   have qq611 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq610 (@RankCircuits.Cash.Proof.normAtom ℝ qq7 e.s) qq550
   have qq612 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq542 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq613 := @RankCircuits.Cash.Proof.normNeg ℝ _ (qq3 ^ 2 * e.s) qq543 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq542) qq611 qq612
   have qq614 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq7) qq613 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq615 := And.left (And.right (And.right (Env.Valid.scales v)))
   have qq616 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq614 qq615
   have qq617 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq542 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq618 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq542) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq543 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq20 qq617 qq22
   have qq619 := RankCircuits.Cash.L.negD _ _ 5 qq618 (RankCircuits.Cash.L.packD _ _ qq616)
   have qq621 := fun (qq541 : RankCircuits.Cash.L.D qq545 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ qq546 qq12 qq547 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq545) _ _ 6 _
     (RankCircuits.Cash.L.refute _ _ qq608) qq13 qq619 qq541 rfl
   have qq622 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq544 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq623 := RankCircuits.Cash.L.negD _ _ _ qq622 (RankCircuits.Cash.L.refute _ _ qq621)
   let qq624 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq544
   have qq625 := @RankCircuits.Cash.L.unpackD ℝ qq7 qq624 RankCircuits.Cash.Proof.Kind.ge qq623
   have qq626 := @RankCircuits.Cash.Proof.hpos ℝ qq7 (⟨10020, 0, 0⟩) rfl
   have qq627 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10020, 0, 0⟩) (⟨0, 10020, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq544) rfl
   have qq628 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq625 qq626 qq627
   have qq629 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq540 qq628 (@RankCircuits.Cash.Proof.left1 ℝ _ _ qq490 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ qq490 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have qq632 := fun (qq630 : RankCircuits.Cash.L.D qq602 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ qq557 qq570 qq572 qq601 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ qq7 qq556) qq575 qq595 qq630 rfl
   have qq633 := @RankCircuits.Cash.L.unpackD ℝ qq7 qq602 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ qq632)
   have qq634 := @RankCircuits.Cash.Proof.hpos ℝ qq7 (⟨20039, 0, 0⟩) rfl
   have qq635 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20039, 0, 0⟩) (⟨20039, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq599) rfl
   have qq636 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨20039, 0, 0⟩) (⟨0, 60117, 0⟩) qq38 rfl
   have qq637 := @RankCircuits.Cash.Proof.epsR ℝ qq7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have qq638 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20039, 0, 0⟩) (⟨0, 20039, 0⟩) qq637 rfl
   have qq639 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq636 qq638 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let qq640 := RankCircuits.Cash.Proof.leaf ⟨20039, 0, 0⟩ qq599
   have qq641 := @RankCircuits.Cash.Proof.aj ℝ qq7 qq640 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 60117, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 20039, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have qq642 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq635 qq639 qq641
   have qq643 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq633 qq634 qq642
   have qq644 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq629 qq643 (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq640 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ qq640)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let qq646 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq269) 1 RankCircuits.Cash.Proof.eps
   let qq647 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq646
   let qq648 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node qq467 qq647) qq292
   have qq649 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq269
   have qq650 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq646 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq651 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq646
   have qq652 := @RankCircuits.Cash.Proof.both ℝ _ qq464 qq651 qq467 qq647 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq470 qq650 qq22
   have qq653 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq652 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq258)
   have qq654 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ qq466 qq649 qq259 qq264 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq467 qq647) qq653
   have qq655 := @RankCircuits.Cash.L.weaken ℝ _ qq256 1 3 rfl (RankCircuits.Cash.L.refute _ _ qq274)
   have qq656 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq463 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq657 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq646 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq658 := @RankCircuits.Cash.Proof.both ℝ _ qq467 qq647 qq464 qq651 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq656 qq657 qq22
   have qq659 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq257 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq660 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node qq467 qq647) qq292
     (RankCircuits.Cash.Proof.node qq464 qq651) qq258 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq658 qq659 qq22
   have qq662 := fun (qq645 : RankCircuits.Cash.L.D qq648 3) => RankCircuits.Cash.L.orClash _ _ _ _ qq654 qq655 (RankCircuits.Cash.L.negD _ _ _ qq660 qq645)
   have qq663 := @RankCircuits.Cash.L.unpackD ℝ qq7 qq648 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ qq662)
   have qq664 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq257) rfl
   have qq665 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq463) rfl
   have qq666 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq646) (@Eq.refl Bool true)
   have qq667 := @RankCircuits.Cash.Proof.mulL ℝ _ qq467 qq647 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq464 qq651 (RankCircuits.Cash.Proof.node qq464 qq651) qq665 qq666
     (@RankCircuits.Cash.Proof.aj ℝ qq7 qq464 qq651)
   have qq668 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq464 qq651) qq258
   have qq669 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq667 qq664 qq668
   let qq670 := RankCircuits.Cash.Proof.node qq487 qq651
   have qq671 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq487 qq651) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq464 qq670)
   let qq672 := RankCircuits.Cash.Proof.node qq464 qq670
   have qq673 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq671 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq331 qq672)
   let qq674 := RankCircuits.Cash.Proof.node qq331 qq672
   let qq675 := RankCircuits.Cash.Proof.node qq258 qq640
   have qq676 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq673 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq640 qq258) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq674 qq675)
   let qq677 := RankCircuits.Cash.Proof.leaf ⟨0, 10020, 0⟩ qq544
   let qq678 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node qq677 qq490) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 60117, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 20039, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have qq679 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq674 qq675) qq678
   have qq680 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq676 qq679
   have qq681 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq644 (RankCircuits.Cash.Proof.heqMul _ _ _ qq663 qq669) qq680
   have qq682 := @RankCircuits.Cash.Proof.right0 ℝ _ qq464 qq670 qq467 RankCircuits.Cash.Proof.z qq670 qq656 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq670)
   let qq683 := RankCircuits.Cash.Proof.node qq479 qq670
   have qq684 := @RankCircuits.Cash.Proof.left1 ℝ _ qq479 qq467 qq672 qq670 qq683 qq682 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq479 qq670)
   have qq685 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq684 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq331 qq683)
   let qq686 := RankCircuits.Cash.Proof.node qq331 qq683
   have qq687 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq685 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq686 qq675)
   have qq688 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq686 qq675) qq678
   have qq689 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq687 qq688
   have qq690 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq475 qq481) qq681 qq689
   have qq691 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq333 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq692 := @RankCircuits.Cash.Proof.left0 ℝ _ qq339 qq408 qq334 RankCircuits.Cash.Proof.z qq408 qq691 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq408)
   have qq693 := @RankCircuits.Cash.Proof.both ℝ _ qq414 qq435 qq334 qq429 qq408 RankCircuits.Cash.Proof.z qq408 qq692 qq468 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq408)
   let qq694 := RankCircuits.Cash.Proof.node qq448 qq408
   have qq695 := @RankCircuits.Cash.Proof.left1 ℝ _ qq448 qq438 qq479 qq408 qq694 qq693 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq448 qq408)
   let qq696 := RankCircuits.Cash.Proof.node qq487 qq409
   have qq697 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq409 qq487) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq696 qq651)
   let qq698 := RankCircuits.Cash.Proof.node qq696 qq651
   have qq699 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq695 qq697 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq694 qq698)
   have qq700 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq497 qq699 (@RankCircuits.Cash.Proof.azl ℝ _ _)
   let qq701 := RankCircuits.Cash.Proof.node qq436 qq640
   have qq702 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq436 qq640) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq453 qq701)
   let qq703 := RankCircuits.Cash.Proof.node qq453 qq701
   have qq704 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq702 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq258 qq703)
   let qq705 := RankCircuits.Cash.Proof.node qq694 qq698
   let qq706 := RankCircuits.Cash.Proof.node qq258 qq703
   have qq707 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq700 qq704 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq705 qq706)
   let qq708 := RankCircuits.Cash.Proof.node qq490 qq308
   have qq709 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq308 qq490) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq677 qq708)
   have qq710 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 60117, 0⟩)
     (⟨0, 60116, 0⟩) rfl
   have qq711 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨0, 60116, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 20039, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have qq712 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq710 qq711
   let qq713 := RankCircuits.Cash.Proof.node qq677 qq708
   have qq714 := @RankCircuits.Cash.Proof.aj ℝ qq7 qq713 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 60116, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 20039, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have qq715 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq709 qq712 qq714
   have qq716 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq705 qq706) (RankCircuits.Cash.Proof.node qq713 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 60116, 0⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 20039, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
     (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))))
   have qq717 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq707 qq715 qq716
   have qq718 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ qq461 qq690 qq717
   have qq719 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 247180916690603940, 17856⟩)
     (⟨0, 60116, 0⟩) (⟨0, 247180917764095352, 17856⟩) rfl
   have qq720 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨0, 247180917764095352, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 20039, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have qq721 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq719 qq720
   have qq722 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 247180917764095352, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 20039, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) qq250
   have qq723 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq721 qq722
   let qq724 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 247180917764095352, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 20039, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) qq250
   have qq725 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq723 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq713 qq724)
   have qq726 := @RankCircuits.Cash.Proof.right0 ℝ _ qq258 qq703 qq292 RankCircuits.Cash.Proof.z qq703 qq659 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq703)
   let qq727 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨856663789128581102069643, 0, 89284999999⟩ RankCircuits.Cash.Proof.eps) qq249
   let qq728 := RankCircuits.Cash.Proof.node qq727 qq705
   have qq729 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq727 qq705) qq726 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq728 qq703)
   have qq730 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq728 qq703) (RankCircuits.Cash.Proof.node qq713 qq724)
   have qq731 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq729 qq725 qq730
   have qq732 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq294 qq718 qq731
   have qq733 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq149
   have qq734 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq147
   let qq735 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq149) 1 RankCircuits.Cash.Proof.eps
   have qq736 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq735 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq737 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq735 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq738 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq147) 1 RankCircuits.Cash.Proof.eps
   let qq739 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq738
   have qq740 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq737 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq739)
   have qq741 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ qq733 qq734 qq94 qq736 qq740
   have qq742 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ qq741)
   have qq743 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320, 0⟩) (⟨0, 320, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq738) (@Eq.refl Bool true)
   have qq744 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 320, 0⟩) (⟨640, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq735) (@Eq.refl Bool true)
   let qq745 := RankCircuits.Cash.Proof.leaf ⟨0, 320, 0⟩ qq738
   let qq746 := RankCircuits.Cash.Proof.leaf ⟨640, 0, 0⟩ qq735
   have qq747 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq743 qq744 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq745 qq746)
   have qq748 := @RankCircuits.Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl
   have qq749 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq151
   have qq750 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq386 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq751 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq386 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq752 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq151) 1 RankCircuits.Cash.Proof.eps
   let qq753 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq752
   have qq754 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq751 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq753)
   have qq755 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ qq393 qq749 qq89 qq750 qq754
   have qq756 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq752 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq757 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq751 qq756 qq22
   have qq758 := RankCircuits.Cash.L.negD _ _ 4 qq757 (RankCircuits.Cash.L.packD _ _ qq755)
   have qq759 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq386) rfl
   have qq760 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq752) rfl
   let qq761 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq752
   have qq762 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq759 qq760 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq387 qq761)
   have qq763 := RankCircuits.Cash.L.posScaleD _ _ _ 4 qq748 qq762 qq758
   have qq764 := @RankCircuits.Cash.L.unpackD ℝ qq7 (RankCircuits.Cash.Proof.node qq387 qq761) RankCircuits.Cash.Proof.Kind.eq qq763
   have qq765 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1280, 0, 0⟩) (⟨1280, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq386) rfl
   have qq766 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1280, 0, 0⟩) (⟨0, 640, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq752) rfl
   let qq767 := RankCircuits.Cash.Proof.leaf ⟨1280, 0, 0⟩ qq386
   let qq768 := RankCircuits.Cash.Proof.leaf ⟨0, 640, 0⟩ qq752
   have qq769 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq765 qq766 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq767 qq768)
   let qq771 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq358) 1 RankCircuits.Cash.Proof.eps
   let qq772 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq361) 1 RankCircuits.Cash.Proof.eps
   let qq773 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq772
   let qq774 := RankCircuits.Cash.Proof.node qq395 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq771) qq773)
   have qq775 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq361
   have qq776 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq358
   have qq777 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq772 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq778 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq771
   have qq779 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq777 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq778)
   have qq780 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq397 qq779 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq778)
   have qq781 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ qq775 qq392 qq776 qq359 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq773 qq395) qq780
   have qq782 := @RankCircuits.Cash.L.weaken ℝ _ qq358 1 3 rfl (RankCircuits.Cash.L.refute _ _ qq366)
   have qq783 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq388 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq784 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq771 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq785 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq772 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq786 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq771) qq773 qq778 (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq772) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq784 qq785 qq22
   have qq787 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq783 qq786 qq22
   have qq789 := fun (qq770 : RankCircuits.Cash.L.D qq774 3) => RankCircuits.Cash.L.orClash _ _ _ _ qq781 qq782 (RankCircuits.Cash.L.negD _ _ _ qq787 qq770)
   have qq790 := @RankCircuits.Cash.L.unpackD ℝ qq7 qq774 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ qq789)
   have qq791 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq388) rfl
   have qq792 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq771) rfl
   have qq793 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq772) (@Eq.refl Bool true)
   let qq794 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ qq771
   let qq795 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ qq772
   have qq796 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq792 qq793 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq794 qq795)
   have qq797 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ qq388) (RankCircuits.Cash.Proof.node qq794 qq795)
   have qq798 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq791 qq796 qq797
   let qq800 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq157) 1 RankCircuits.Cash.Proof.eps
   let qq801 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq159) 1 RankCircuits.Cash.Proof.eps
   let qq802 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq801
   let qq803 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node qq395 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq800)) qq802
   have qq804 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq159
   have qq805 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq157
   have qq806 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq801 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq807 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq800
   have qq808 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq397 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq807)
   have qq809 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq808 qq806 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq807)
   have qq810 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ qq804 qq392 qq805 qq83 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq802 qq395) qq809
   have qq811 := @RankCircuits.Cash.L.weaken ℝ _ qq157 1 3 rfl (RankCircuits.Cash.L.refute _ _ qq167)
   have qq812 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq801 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq813 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq800 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq814 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq783 qq813 qq22
   have qq815 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq814 qq812 qq22
   have qq817 := fun (qq799 : RankCircuits.Cash.L.D qq803 3) => RankCircuits.Cash.L.orClash _ _ _ _ qq810 qq811 (RankCircuits.Cash.L.negD _ _ _ qq815 qq799)
   have qq818 := @RankCircuits.Cash.L.unpackD ℝ qq7 qq803 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ qq817)
   have qq819 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2560, 0, 0⟩) (⟨2560, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq801) rfl
   have qq820 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2560, 0, 0⟩) (⟨2560, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq388) rfl
   have qq821 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2560, 0, 0⟩) (⟨0, 2560, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq800) rfl
   have qq822 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq820 qq821 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let qq823 := RankCircuits.Cash.Proof.leaf ⟨0, 2560, 0⟩ qq800
   let qq824 := RankCircuits.Cash.Proof.leaf ⟨2560, 0, 0⟩ qq801
   have qq825 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2560, 0, 0⟩ qq388) qq823) qq824
   have qq826 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq822 qq819 qq825
   have qq827 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq388 (⟨4, 0, 0⟩) (⟨2560, 0, 0⟩) (⟨2564, 0, 0⟩) rfl
   let qq828 := RankCircuits.Cash.Proof.node qq794 qq823
   have qq829 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq794 qq823) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq828 qq795)
   let qq830 := RankCircuits.Cash.Proof.leaf ⟨2564, 0, 0⟩ qq388
   let qq831 := RankCircuits.Cash.Proof.node qq828 qq795
   have qq832 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq827 qq829 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq830 qq831)
   have qq833 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq830 qq831) qq824
   have qq834 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq832 qq833
   have qq835 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq790 qq798) (RankCircuits.Cash.Proof.heqMul _ _ _ qq818 qq826) qq834
   let qq836 := RankCircuits.Cash.Proof.node qq768 qq828
   have qq837 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq768 qq828) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq836 qq795)
   let qq838 := RankCircuits.Cash.Proof.node qq767 qq830
   let qq839 := RankCircuits.Cash.Proof.node qq836 qq795
   have qq840 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq767 qq830) qq837 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq838 qq839)
   have qq841 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq838 qq839) qq824
   have qq842 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq840 qq841
   have qq843 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq764 qq769) qq835 qq842
   have qq844 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq552
   have qq845 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq599 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq846 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq599 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq847 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq552) 1 RankCircuits.Cash.Proof.eps
   let qq848 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq847
   have qq849 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq846 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq848)
   have qq850 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ qq557 qq844 qq553 qq845 qq849
   have qq851 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ qq850)
   have qq852 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10020, 0, 0⟩) (⟨10020, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq847) (@Eq.refl Bool true)
   have qq853 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨10020, 0, 0⟩) (⟨0, 20040, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq599) rfl
   let qq854 := RankCircuits.Cash.Proof.leaf ⟨10020, 0, 0⟩ qq847
   let qq855 := RankCircuits.Cash.Proof.leaf ⟨0, 20040, 0⟩ qq599
   have qq856 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq852 qq853 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq854 qq855)
   have qq857 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq72
   let qq858 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq72) 1 RankCircuits.Cash.Proof.eps
   have qq859 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq858 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq860 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq858 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq861 := @RankCircuits.Cash.Proof.left1 ℝ _ qq51 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq858) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq858) RankCircuits.Cash.Proof.z qq51 qq860 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq51)
   have qq862 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ qq857 qq58 qq70 qq859 qq861
   have qq863 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ qq862)
   have qq864 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq50) rfl
   have qq865 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq858) (@Eq.refl Bool true)
   let qq866 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq50
   let qq867 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ qq858
   have qq868 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq864 qq865 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq866 qq867)
   have qq869 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq851 qq856) (RankCircuits.Cash.Proof.heqMul _ _ _ qq863 qq868) (@RankCircuits.Cash.Proof.right1 ℝ _ qq866 qq867 _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ qq854 qq855 qq867 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ qq854 qq867) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq855)) (@RankCircuits.Cash.Proof.aj ℝ _ qq866 _))
   let qq870 := RankCircuits.Cash.Proof.node qq854 qq867
   let qq871 := RankCircuits.Cash.Proof.node qq836 qq870
   let qq872 := RankCircuits.Cash.Proof.node qq795 qq855
   have qq873 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq836 qq870) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq795 qq855) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq871 qq872)
   let qq874 := RankCircuits.Cash.Proof.node qq866 qq838
   let qq875 := RankCircuits.Cash.Proof.node qq871 qq872
   have qq876 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq838 qq866) qq873 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq874 qq875)
   have qq877 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq874 qq875) qq824
   have qq878 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq876 qq877
   have qq879 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ qq843 qq869 qq878
   let qq880 := RankCircuits.Cash.Proof.node qq745 qq871
   have qq881 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq745 qq871) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq880 qq872)
   let qq882 := RankCircuits.Cash.Proof.node qq880 qq872
   have qq883 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq881 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq874 qq882)
   have qq884 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq874 qq882) (RankCircuits.Cash.Proof.node qq824 qq746)
   have qq885 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq883 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq746 qq824) qq884
   have qq886 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq742 qq747) qq879 qq885
   have qq889 := fun (qq887 : RankCircuits.Cash.L.D qq224 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ qq59 qq76 qq78 qq221 _ _ 5 2 (@RankCircuits.Cash.L.topD ℝ qq7 qq54) (RankCircuits.Cash.L.refute _ _ qq218)
     (RankCircuits.Cash.L.packD _ _ qq219) (@RankCircuits.Cash.L.negD ℝ _ qq224 _ 1 qq223 qq887) rfl
   have qq890 := RankCircuits.Cash.L.negD _ _ _ qq223 (RankCircuits.Cash.L.refute _ _ qq889)
   have qq891 := @RankCircuits.Cash.L.unpackD ℝ qq7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq212) qq56) RankCircuits.Cash.Proof.Kind.ge qq890
   have qq892 := @RankCircuits.Cash.Proof.hpos ℝ qq7 (⟨10, 0, 0⟩) rfl
   have qq893 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq212) rfl
   have qq894 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq55) rfl
   have qq895 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq893 qq894 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq896 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq891 qq892 qq895
   have qq897 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ qq886 qq896 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ qq824 qq746 _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ qq824 _) (@RankCircuits.Cash.Proof.aj ℝ _ qq746 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have qq898 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq145
   have qq899 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq143
   let qq900 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq145) 1 RankCircuits.Cash.Proof.eps
   have qq901 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq900 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq902 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq900 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq903 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq143) 1 RankCircuits.Cash.Proof.eps
   let qq904 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq903
   have qq905 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq902 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq904)
   have qq906 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ qq898 qq899 qq99 qq901 qq905
   have qq907 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ qq906)
   have qq908 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 160, 0⟩) (⟨0, 160, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq903) (@Eq.refl Bool true)
   have qq909 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 160, 0⟩) (⟨320, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq900) (@Eq.refl Bool true)
   let qq910 := RankCircuits.Cash.Proof.leaf ⟨0, 160, 0⟩ qq903
   let qq911 := RankCircuits.Cash.Proof.leaf ⟨320, 0, 0⟩ qq900
   have qq912 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq908 qq909 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq910 qq911)
   have qq913 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq800 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq914 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq800 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq915 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq800) qq394 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq800) RankCircuits.Cash.Proof.z qq394 qq914 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq394)
   have qq916 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ qq805 qq391 qq85 qq913 qq915
   have qq917 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq389 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq918 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq914 qq917 qq22
   have qq919 := RankCircuits.Cash.L.negD _ _ 4 qq918 (RankCircuits.Cash.L.packD _ _ qq916)
   have qq920 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq800) rfl
   have qq921 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq389) rfl
   have qq922 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq920 qq921 (@RankCircuits.Cash.Proof.aj ℝ _ qq807 _)
   have qq923 := RankCircuits.Cash.L.posScaleD _ _ _ 4 qq748 qq922 qq919
   have qq924 := @RankCircuits.Cash.L.unpackD ℝ qq7 (RankCircuits.Cash.Proof.node qq807 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq389)) RankCircuits.Cash.Proof.Kind.eq qq923
   have qq925 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2560, 0, 0⟩) (⟨2560, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq800) rfl
   have qq926 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2560, 0, 0⟩) (⟨0, 1280, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq389) rfl
   have qq927 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq925 qq926 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let qq929 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ qq555
   let qq930 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq929) 1 RankCircuits.Cash.Proof.eps
   let qq931 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq930
   let qq932 := RankCircuits.Cash.Proof.pre (Real.log qq5) 1 RankCircuits.Cash.Proof.eps
   let qq933 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq932
   let qq934 := RankCircuits.Cash.Proof.node qq931 qq933
   have qq935 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq929
   have qq936 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq555) rfl
   have qq937 := RankCircuits.Cash.L.posScaleD _ _ _ _ qq562 qq936 (@RankCircuits.Cash.L.topD ℝ qq7 qq556)
   let qq939 := RankCircuits.Cash.Proof.pre qq5 1 RankCircuits.Cash.Proof.eps
   have qq940 := And.left (And.right (RankCircuits.Cash.L.Rules.abs qq4))
   let qq942 := RankCircuits.Cash.Proof.pre qq4 1 RankCircuits.Cash.Proof.eps
   have qq943 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq942 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq944 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq4) qq943
   have qq945 := @RankCircuits.Cash.Proof.azl ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq942)
   have qq946 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq7) qq944 qq945
   have qq950 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL e.s _ _ _ 20 qq494) rfl
   have qq952 := fun (qq949 : RankCircuits.Cash.L.D qq488 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq950 _ _ _ (RankCircuits.Cash.L.refute _ _ qq372) qq949 (RankCircuits.Cash.L.refute _ _ qq529) rfl
   have qq954 := fun (qq948 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq942) 4) => RankCircuits.Cash.L.Product.conflict _ _ _ qq515 _ _ _ qq948 (@RankCircuits.Cash.L.topD ℝ _ _)
     (RankCircuits.Cash.L.refute _ _ qq952) rfl
   have qq955 := RankCircuits.Cash.L.negD _ _ _ qq943 (RankCircuits.Cash.L.refute _ _ qq954)
   have qq957 := fun (qq941 : qq4 = 0) => have qq947 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq946 qq941 :); have qq956 := (RankCircuits.Cash.L.intersect _ 4 3
     (RankCircuits.Cash.L.packD _ _ qq947) qq955 :); (RankCircuits.Cash.L.botD _ qq956 :)
   have qq962 := fun (qq938 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq939) 6) => have qq961 := (fun (qq958 : 0 < qq5) => have qq959 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _
     (@RankCircuits.Cash.Proof.normSub ℝ _ qq5 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ qq5) qq160 (@RankCircuits.Cash.Proof.azr ℝ _ _)) qq958 :); have qq960 := (RankCircuits.Cash.L.intersect _ 1 _
     (RankCircuits.Cash.L.packD _ _ qq959) qq938 :); (RankCircuits.Cash.L.botD _ qq960 :) :); (Or.elim qq940 qq957 qq961 :)
   have qq963 := @RankCircuits.Cash.Proof.hpos ℝ qq7 (⟨1, 0, 3⟩) rfl
   have qq964 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq555) rfl
   have qq965 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq7 4) (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq3) qq964
   have qq966 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq939 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq967 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq5) qq966
   have qq968 := @RankCircuits.Cash.Proof.aj ℝ qq7 qq929 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq939)
   have qq969 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq965 qq967 qq968
   have qq971 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq555) rfl
   have qq972 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq939) rfl
   have qq973 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq971 qq972 (@RankCircuits.Cash.Proof.aj ℝ _ qq556 _)
   have qq975 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq939) rfl
   have qq976 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq936 qq975 qq968
   have qq978 := @RankCircuits.Cash.Proof.normAtom ℝ qq7 (Real.log qq5)
   have qq979 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq5) qq978
   have qq980 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq939 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq981 := @RankCircuits.Cash.Proof.left1 ℝ _ qq929 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq939) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq939) RankCircuits.Cash.Proof.z qq929 qq980 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq929)
   have qq982 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq932 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq983 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq932
   have qq984 := @RankCircuits.Cash.Proof.left1 ℝ _ qq931 qq933 qq983 RankCircuits.Cash.Proof.z qq931 qq982 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq931)
   have qq989 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq801 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq990 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq801 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq991 := @RankCircuits.Cash.Proof.left1 ℝ _ qq773 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq801) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq801) RankCircuits.Cash.Proof.z qq773 qq990 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq773)
   have qq992 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ qq804 qq775 qq362 qq989 qq991
   have qq993 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ qq992)
   have qq994 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq772) rfl
   have qq995 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq801) rfl
   let qq996 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ qq772
   let qq997 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ qq801
   have qq998 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq994 qq995 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq996 qq997)
   let qq999 := RankCircuits.Cash.Proof.leaf ⟨0, 1280, 0⟩ qq389
   let qq1000 := RankCircuits.Cash.Proof.leaf ⟨2560, 0, 0⟩ qq800
   let qq1001 := RankCircuits.Cash.Proof.node qq999 qq996
   have qq1002 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq999 qq996) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1000 qq1001)
   let qq1003 := RankCircuits.Cash.Proof.node qq1000 qq1001
   have qq1004 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq1002 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq931 qq1003)
   have qq1005 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq931 qq1003) (RankCircuits.Cash.Proof.node qq933 qq997)
   have qq1006 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1004 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq933 qq997) qq1005
   let qq1008 := RankCircuits.Cash.Proof.node qq910 qq1001
   have qq1009 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq910 qq1001) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1000 qq1008)
   let qq1010 := RankCircuits.Cash.Proof.node qq1000 qq1008
   have qq1011 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq1009 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq931 qq1010)
   let qq1012 := RankCircuits.Cash.Proof.node qq933 qq911
   have qq1013 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq911 qq933) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1012 qq997)
   have qq1014 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq931 qq1010) (RankCircuits.Cash.Proof.node qq1012 qq997)
   have qq1015 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1011 qq1013 qq1014
   have qq1017 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq771 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1018 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq771 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1019 := @RankCircuits.Cash.Proof.azl ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq425)
   have qq1020 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq1018 qq1019
   have qq1021 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ qq776 qq423 qq356 qq1017 qq1020
   have qq1022 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq425 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1023 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq771) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq425) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq771) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq425) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq1018 qq1022 qq22
   have qq1024 := RankCircuits.Cash.L.negD _ _ 4 qq1023 (RankCircuits.Cash.L.packD _ _ qq1021)
   have qq1025 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq771) rfl
   have qq1026 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq425) rfl
   let qq1027 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq425
   have qq1028 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1025 qq1026 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq778 qq1027)
   have qq1029 := RankCircuits.Cash.L.posScaleD _ _ _ 4 qq748 qq1028 qq1024
   have qq1030 := @RankCircuits.Cash.L.unpackD ℝ qq7 (RankCircuits.Cash.Proof.node qq778 qq1027) RankCircuits.Cash.Proof.Kind.eq qq1029
   have qq1031 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq771) rfl
   have qq1032 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq425) rfl
   let qq1033 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ qq771
   let qq1034 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq425
   have qq1035 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1031 qq1032 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1033 qq1034)
   have qq1036 := RankCircuits.Cash.Proof.heqMul _ _ _ qq1030 qq1035
   let qq1038 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node qq931 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq599)) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have qq1039 := @RankCircuits.Cash.Proof.ajs ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) qq600
   have qq1040 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1041 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq599 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1042 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq1041 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq931)
   have qq1043 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1042 qq1040 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq931)
   have qq1044 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ qq567 qq557 qq935 qq964 qq1039 qq1043
   have qq1045 := @RankCircuits.Cash.L.weaken ℝ _ qq556 1 3 rfl (RankCircuits.Cash.L.refute _ _ qq604)
   have qq1046 := RankCircuits.Cash.L.posScaleD _ _ _ _ qq562 qq936 qq1045
   have qq1048 := fun (qq1037 : RankCircuits.Cash.L.D qq1038 3) => RankCircuits.Cash.L.orClash _ _ _ _ qq1044 qq1046 qq1037
   have qq1049 := @RankCircuits.Cash.L.unpackD ℝ qq7 qq1038 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ qq1048)
   have qq1050 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) qq38 rfl
   have qq1051 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq930) (@Eq.refl Bool true)
   have qq1052 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq599) rfl
   let qq1053 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq930
   have qq1054 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1051 qq1052 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1053 qq600)
   have qq1055 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq1053 qq600) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have qq1056 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1054 qq1050 qq1055
   have qq1057 := RankCircuits.Cash.Proof.heqMul _ _ _ qq1049 qq1056
   let qq1058 := RankCircuits.Cash.Proof.node qq1034 qq600
   have qq1059 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1034 qq600) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1033 qq1058)
   let qq1060 := RankCircuits.Cash.Proof.node qq1033 qq1058
   have qq1061 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq1059 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1053 qq1060)
   have qq1062 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq1053 qq1060) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have qq1063 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq1061 qq1062
   have qq1064 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq1036 qq1057 qq1063
   have qq1065 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq135
   have qq1066 := @RankCircuits.Cash.Proof.normAtom ℝ qq7 (Real.log qq116)
   let qq1067 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq135) 1 RankCircuits.Cash.Proof.eps
   have qq1068 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq1067 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1069 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq1067 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq1070 := RankCircuits.Cash.Proof.pre (Real.log qq116) 1 RankCircuits.Cash.Proof.eps
   let qq1071 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq1070
   have qq1072 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq1069 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq1071)
   have qq1073 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ qq1065 (RankCircuits.Cash.L.linkGiven _ _ _ qq115 qq1066) qq114 qq1068 qq1072
   have qq1074 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ qq1073)
   have qq1075 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq1070) (@Eq.refl Bool true)
   have qq1076 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 10, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq1067) (@Eq.refl Bool true)
   let qq1077 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq1070
   let qq1078 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ qq1067
   have qq1079 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1075 qq1076 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1077 qq1078)
   have qq1080 := RankCircuits.Cash.Proof.heqMul _ _ _ qq1074 qq1079
   let qq1081 := RankCircuits.Cash.Proof.node qq1058 qq1077
   have qq1082 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1058 qq1077) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1033 qq1081)
   let qq1083 := RankCircuits.Cash.Proof.node qq1033 qq1081
   have qq1084 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq1082 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1053 qq1083)
   have qq1085 := @RankCircuits.Cash.Proof.ajs ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) qq1078
   let qq1086 := RankCircuits.Cash.Proof.node qq1078 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have qq1087 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq1053 qq1083) qq1086
   have qq1088 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1084 qq1085 qq1087
   have qq1089 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ qq1064 qq1080 qq1088
   let qq1091 := RankCircuits.Cash.Proof.pre (Real.log qq4) 1 RankCircuits.Cash.Proof.eps
   let qq1092 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq1091
   let qq1093 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node qq316 qq1092) qq536
   have qq1094 := @RankCircuits.Cash.Proof.normAtom ℝ qq7 (Real.log qq4)
   have qq1095 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq4) qq1094
   have qq1096 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq8) qq311
   have qq1097 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq315 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1098 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq1091 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq1099 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq1091
   have qq1100 := @RankCircuits.Cash.Proof.both ℝ _ qq322 qq1099 qq316 qq1092 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq1097 qq1098 qq22
   have qq1101 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq1100 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq490)
   have qq1102 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1095 qq1096 qq492 qq515 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq1092 qq316) qq1101
   have qq1103 := @RankCircuits.Cash.L.weaken ℝ _ qq488 1 3 rfl (RankCircuits.Cash.L.refute _ _ qq952)
   have qq1104 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq1091 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1105 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq321 qq1104 qq22
   have qq1106 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node qq316 qq1092) qq536
     (RankCircuits.Cash.Proof.node qq322 qq1099) qq490 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq1105 qq496 qq22
   have qq1108 := fun (qq1090 : RankCircuits.Cash.L.D qq1093 3) => RankCircuits.Cash.L.orClash _ _ _ _ qq1102 qq1103 (RankCircuits.Cash.L.negD _ _ _ qq1106 qq1090)
   have qq1109 := @RankCircuits.Cash.L.unpackD ℝ qq7 qq1093 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ qq1108)
   let qq1110 := RankCircuits.Cash.Proof.node qq1081 qq1092
   have qq1111 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1081 qq1092) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq316 qq1110)
   let qq1112 := RankCircuits.Cash.Proof.node qq316 qq1110
   have qq1113 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq1111 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1033 qq1112)
   let qq1114 := RankCircuits.Cash.Proof.node qq1033 qq1112
   have qq1115 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq1113 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1053 qq1114)
   have qq1116 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq1053 qq1114) (RankCircuits.Cash.Proof.node qq536 qq1086)
   have qq1117 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1115 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq1086 qq536) qq1116
   have qq1118 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ qq1089 qq1109 qq1117
   have qq1119 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq930 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq1120 := RankCircuits.Cash.Proof.node qq999 qq316
   have qq1121 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq999 qq316) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1120 qq996)
   let qq1122 := RankCircuits.Cash.Proof.node qq1120 qq996
   have qq1123 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq1121 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq910 qq1122)
   let qq1124 := RankCircuits.Cash.Proof.node qq910 qq1122
   have qq1125 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq1123 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1124 qq1110)
   let qq1126 := RankCircuits.Cash.Proof.node qq1033 qq1000
   let qq1127 := RankCircuits.Cash.Proof.node qq1124 qq1110
   have qq1128 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq1000 qq1033) qq1125 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1126 qq1127)
   let qq1129 := RankCircuits.Cash.Proof.node qq1126 qq1127
   have qq1130 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1119 qq1128 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq1129)
   let qq1131 := RankCircuits.Cash.Proof.node qq997 qq536
   have qq1132 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq997 qq536) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1012 qq1131)
   let qq1133 := RankCircuits.Cash.Proof.node qq1012 qq1131
   have qq1134 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq1132 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1133 qq1086)
   have qq1135 := @RankCircuits.Cash.Proof.aj ℝ qq7 qq1129 (RankCircuits.Cash.Proof.node qq1133 qq1086)
   have qq1136 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1130 qq1134 qq1135
   have qq1138 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq771 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have qq1139 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq800 (⟨0, 2560, 0⟩) (⟨2560, 0, 0⟩) rfl
   have qq1140 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1138 qq1139 qq22
   have qq1141 := @RankCircuits.Cash.Proof.left1 ℝ _ qq768 qq828 qq1126 RankCircuits.Cash.Proof.z qq768 qq1140 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq768)
   let qq1142 := RankCircuits.Cash.Proof.node qq768 qq870
   have qq1143 := @RankCircuits.Cash.Proof.left0 ℝ _ qq836 qq870 qq1126 qq768 qq1142 qq1141 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq768 qq870)
   let qq1144 := RankCircuits.Cash.Proof.node qq745 qq1142
   have qq1145 := @RankCircuits.Cash.Proof.left1 ℝ _ qq745 qq871 qq1126 qq1142 qq1144 qq1143 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq745 qq1142)
   have qq1146 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq599 (⟨0, 20040, 0⟩) (⟨1, 0, 0⟩) (⟨0, 20039, 0⟩) rfl
   let qq1147 := RankCircuits.Cash.Proof.leaf ⟨0, 20039, 0⟩ qq599
   have qq1148 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq1146 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1034 qq1147)
   let qq1149 := RankCircuits.Cash.Proof.node qq1034 qq1147
   have qq1150 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq1148 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1149 qq1077)
   let qq1151 := RankCircuits.Cash.Proof.node qq1149 qq1077
   have qq1152 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq1150 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1151 qq1092)
   have qq1153 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq772 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have qq1154 := @RankCircuits.Cash.Proof.right1 ℝ _ qq1120 qq996 qq795 RankCircuits.Cash.Proof.z qq1120 qq1153 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq1120)
   let qq1155 := RankCircuits.Cash.Proof.node qq910 qq1120
   have qq1156 := @RankCircuits.Cash.Proof.right1 ℝ _ qq910 qq1122 qq795 qq1120 qq1155 qq1154 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq910 qq1120)
   let qq1157 := RankCircuits.Cash.Proof.node qq1151 qq1092
   have qq1158 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1156 qq1152 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1155 qq1157)
   have qq1159 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1145 qq1158 (@RankCircuits.Cash.Proof.aj ℝ _ qq1144 _)
   have qq1160 := @RankCircuits.Cash.Proof.aj ℝ qq7 qq874 (RankCircuits.Cash.Proof.node qq1144 (RankCircuits.Cash.Proof.node qq1155 qq1157))
   have qq1161 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq1159 qq1160
   have qq1162 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq801 (⟨2560, 0, 0⟩) (⟨8, 0, 0⟩) (⟨2568, 0, 0⟩) rfl
   let qq1163 := RankCircuits.Cash.Proof.leaf ⟨2568, 0, 0⟩ qq801
   let qq1164 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq212
   have qq1165 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq1162 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1163 qq1164)
   let qq1166 := RankCircuits.Cash.Proof.node qq1163 qq1164
   have qq1167 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq1165 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1166 qq536)
   let qq1168 := RankCircuits.Cash.Proof.node qq1166 qq536
   have qq1169 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq1167 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1012 qq1168)
   let qq1170 := RankCircuits.Cash.Proof.node qq746 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ qq55)
   have qq1171 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq1012 qq1168) (RankCircuits.Cash.Proof.node qq1086 qq1170)
   have qq1172 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1169 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq1170 qq1086) qq1171
   have qq1173 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1161 qq1172 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq1175 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq386 (⟨0, 1280, 0⟩) (⟨1280, 0, 0⟩) rfl
   have qq1176 := @RankCircuits.Cash.Proof.left1 ℝ _ qq448 qq408 qq767 RankCircuits.Cash.Proof.z qq448 qq1175 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq448)
   have qq1177 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq388 (⟨1280, 0, 0⟩) (⟨2564, 0, 0⟩) (⟨3844, 0, 0⟩) rfl
   let qq1178 := RankCircuits.Cash.Proof.leaf ⟨3844, 0, 0⟩ qq388
   have qq1179 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq1177 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq487 qq1178)
   let qq1180 := RankCircuits.Cash.Proof.node qq487 qq1178
   have qq1181 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq1179 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1180 qq651)
   let qq1182 := RankCircuits.Cash.Proof.node qq1180 qq651
   have qq1183 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1176 qq1181 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq448 qq1182)
   have qq1184 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq50 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1185 := @RankCircuits.Cash.Proof.azr ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨856663789128581102069643, 0, 89284999999⟩ RankCircuits.Cash.Proof.eps)
   have qq1186 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq1184 qq1185
   have qq1187 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨856663789128581102069643, 0, 89284999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node qq448 qq1182)
   have qq1188 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1186 qq1183 qq1187
   have qq1189 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq389 (⟨1280, 0, 0⟩) (⟨0, 1280, 0⟩) rfl
   have qq1190 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1189 qq1097 qq22
   have qq1191 := @RankCircuits.Cash.Proof.right1 ℝ _ qq910 qq1120 qq453 RankCircuits.Cash.Proof.z qq910 qq1190 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq910)
   have qq1192 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq425 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq1193 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq599 (⟨20039, 0, 0⟩) (⟨0, 20039, 0⟩) rfl
   have qq1194 := @RankCircuits.Cash.Proof.both ℝ _ qq436 qq640 qq1034 qq1147 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq1192 qq1193 qq22
   have qq1195 := @RankCircuits.Cash.Proof.right0 ℝ _ qq1149 qq1077 qq701 RankCircuits.Cash.Proof.z qq1077 qq1194 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq1077)
   let qq1196 := RankCircuits.Cash.Proof.node qq1077 qq1092
   have qq1197 := @RankCircuits.Cash.Proof.right0 ℝ _ qq1151 qq1092 qq701 qq1077 qq1196 qq1195 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1077 qq1092)
   have qq1198 := @RankCircuits.Cash.Proof.both ℝ _ qq453 qq701 qq1155 qq1157 qq910 qq1196 (RankCircuits.Cash.Proof.node qq910 qq1196) qq1191 qq1197 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq910 qq1196)
   have qq1199 := @RankCircuits.Cash.Proof.aj ℝ qq7 qq1144 (RankCircuits.Cash.Proof.node qq910 qq1196)
   have qq1200 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq1198 qq1199
   have qq1201 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1188 qq1200 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let qq1202 := RankCircuits.Cash.Proof.node qq933 qq677
   have qq1203 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq677 qq933) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1202 qq911)
   have qq1204 := @RankCircuits.Cash.Proof.left0 ℝ _ qq490 qq308 qq536 RankCircuits.Cash.Proof.z qq308 qq535 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq308)
   have qq1205 := @RankCircuits.Cash.Proof.right1 ℝ _ qq1166 qq536 qq708 qq308 (RankCircuits.Cash.Proof.node qq1166 qq308) qq1204 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1166 qq308)
   have qq1206 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq1202 qq911) (RankCircuits.Cash.Proof.node qq1166 qq308)
   have qq1207 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1203 qq1205 qq1206
   have qq1208 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     (⟨0, 247180917764095352, 17856⟩) (⟨2, 0, 0⟩) (⟨0, 247180917764059638, 17856⟩) rfl
   have qq1209 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨0, 247180917764059638, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 20039, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have qq1210 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq1208 qq1209
   have qq1211 := @RankCircuits.Cash.Proof.aj ℝ qq7 qq1078 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 247180917764059638, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 20039, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have qq1212 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq1210 qq1211
   have qq1213 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq55 (⟨0, 2, 0⟩) (⟨10, 0, 0⟩) (⟨8, 0, 0⟩) rfl
   let qq1214 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ qq55
   have qq1215 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq1213 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq246 qq1214)
   let qq1216 := RankCircuits.Cash.Proof.node qq246 qq1214
   have qq1217 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq1215 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq746 qq1216)
   have qq1218 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq1078 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 247180917764059638, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 20039, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) (RankCircuits.Cash.Proof.node qq746 qq1216)
   have qq1219 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1212 qq1217 qq1218
   have qq1220 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1207 qq1219 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq1221 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1201 qq1220 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq1223 := And.right (And.right (RankCircuits.Cash.L.Rules.abs qq4))
   have qq1224 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq932 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1225 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Real.log qq5) qq983 qq933 qq978 qq1224
   have qq1226 := @RankCircuits.Cash.Proof.normSub ℝ _ (Real.log qq4) (Real.log qq5) qq1092 qq933 (RankCircuits.Cash.Proof.node qq1092 qq933) qq1094 qq1225 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1092 qq933)
   have qq1227 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq1226 qq1223
   have qq1228 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ qq1227)
   have qq1229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq1091) rfl
   have qq1230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq932) (@Eq.refl Bool true)
   have qq1231 := @RankCircuits.Cash.Proof.mulL ℝ _ qq1092 qq933 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq1099 qq983 (RankCircuits.Cash.Proof.node qq1099 qq983) qq1229 qq1230
     (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1099 qq983)
   have qq1232 := RankCircuits.Cash.Proof.heqMul _ _ _ qq1228 qq1231
   let qq1234 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node qq395 qq848) qq624
   have qq1235 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq847 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1236 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq388) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq847) qq395 qq848 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq397 qq1235 qq22
   have qq1237 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq1236 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq545)
   have qq1238 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ qq844 qq392 qq546 qq550 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq848 qq395) qq1237
   have qq1239 := @RankCircuits.Cash.L.weaken ℝ _ qq543 1 3 rfl (RankCircuits.Cash.L.refute _ _ qq608)
   have qq1240 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq544 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1241 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq847 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1242 := @RankCircuits.Cash.Proof.both ℝ _ qq395 qq848 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq388) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq847) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq783 qq1241 qq22
   have qq1243 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1242 qq1240 qq22
   have qq1245 := fun (qq1233 : RankCircuits.Cash.L.D qq1234 3) => RankCircuits.Cash.L.orClash _ _ _ _ qq1238 qq1239 (RankCircuits.Cash.L.negD _ _ _ qq1243 qq1233)
   have qq1246 := @RankCircuits.Cash.L.unpackD ℝ qq7 qq1234 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ qq1245)
   have qq1247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 10020, 0⟩) (⟨10020, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq544) rfl
   have qq1248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10020, 0⟩) (⟨0, 10020, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq388) rfl
   have qq1249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10020, 0⟩) (⟨0, 10020, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq847) rfl
   let qq1250 := RankCircuits.Cash.Proof.leaf ⟨0, 10020, 0⟩ qq388
   let qq1251 := RankCircuits.Cash.Proof.leaf ⟨0, 10020, 0⟩ qq847
   have qq1252 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1248 qq1249 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1250 qq1251)
   let qq1253 := RankCircuits.Cash.Proof.leaf ⟨10020, 0, 0⟩ qq544
   have qq1254 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq1250 qq1251) qq1253
   have qq1255 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1252 qq1247 qq1254
   have qq1256 := RankCircuits.Cash.Proof.heqMul _ _ _ qq1246 qq1255
   have qq1257 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq1232 qq1256 (@RankCircuits.Cash.Proof.both ℝ _ qq1099 qq983 _ qq1253 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ qq1250 qq1251 qq1099 _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ qq1099 qq1251) (@RankCircuits.Cash.Proof.aj ℝ _ qq1250 _)) (@RankCircuits.Cash.Proof.aj ℝ _ qq983 qq1253) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let qq1259 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node qq395 qq739) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq900)
   have qq1260 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq738 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1261 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq388) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq738) qq395 qq739 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq397 qq1260 qq22
   have qq1262 := @RankCircuits.Cash.Proof.azl ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq900)
   have qq1263 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq1261 qq1262
   have qq1264 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ qq734 qq392 qq898 qq96 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq739 qq395) qq1263
   have qq1265 := @RankCircuits.Cash.L.weaken ℝ _ qq145 1 3 rfl (RankCircuits.Cash.L.refute _ _ qq179)
   have qq1266 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq900 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1267 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq738 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1268 := @RankCircuits.Cash.Proof.both ℝ _ qq395 qq739 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq388) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq738) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq783 qq1267 qq22
   have qq1269 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1268 qq1266 qq22
   have qq1271 := fun (qq1258 : RankCircuits.Cash.L.D qq1259 3) => RankCircuits.Cash.L.orClash _ _ _ _ qq1264 qq1265 (RankCircuits.Cash.L.negD _ _ _ qq1269 qq1258)
   have qq1272 := @RankCircuits.Cash.L.unpackD ℝ qq7 qq1259 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ qq1271)
   have qq1273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨320, 0, 0⟩) (⟨0, 320, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq900) rfl
   have qq1274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨320, 0, 0⟩) (⟨320, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq388) rfl
   have qq1275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨320, 0, 0⟩) (⟨320, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq738) rfl
   let qq1276 := RankCircuits.Cash.Proof.leaf ⟨320, 0, 0⟩ qq388
   let qq1277 := RankCircuits.Cash.Proof.leaf ⟨320, 0, 0⟩ qq738
   have qq1278 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1274 qq1275 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1276 qq1277)
   let qq1279 := RankCircuits.Cash.Proof.leaf ⟨0, 320, 0⟩ qq900
   have qq1280 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq1276 qq1277) qq1279
   have qq1281 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1278 qq1273 qq1280
   have qq1282 := RankCircuits.Cash.Proof.heqMul _ _ _ qq1272 qq1281
   have qq1283 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq388 (⟨0, 10020, 0⟩) (⟨320, 0, 0⟩) (⟨0, 9700, 0⟩) rfl
   let qq1284 := RankCircuits.Cash.Proof.node qq1277 qq1251
   have qq1285 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq1251 qq1277) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1284 qq1099)
   let qq1286 := RankCircuits.Cash.Proof.leaf ⟨0, 9700, 0⟩ qq388
   let qq1287 := RankCircuits.Cash.Proof.node qq1284 qq1099
   have qq1288 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1283 qq1285 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1286 qq1287)
   let qq1289 := RankCircuits.Cash.Proof.node qq983 qq1253
   let qq1290 := RankCircuits.Cash.Proof.node qq1289 qq1279
   have qq1291 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq1286 qq1287) qq1290
   have qq1292 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1288 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1289 qq1279) qq1291
   have qq1293 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ qq1257 qq1282 qq1292
   have qq1294 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq388 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1295 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq388 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1296 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq388) qq802 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq388) RankCircuits.Cash.Proof.z qq802 qq1295 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq802)
   have qq1297 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ qq392 qq804 qq81 qq1294 qq1296
   have qq1298 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1295 qq812 qq22
   have qq1299 := RankCircuits.Cash.L.negD _ _ 4 qq1298 (RankCircuits.Cash.L.packD _ _ qq1297)
   have qq1300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq388) rfl
   have qq1301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq801) rfl
   have qq1302 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1300 qq1301 (@RankCircuits.Cash.Proof.aj ℝ _ qq395 _)
   have qq1303 := RankCircuits.Cash.L.posScaleD _ _ _ 4 qq748 qq1302 qq1299
   have qq1304 := @RankCircuits.Cash.L.unpackD ℝ qq7 (RankCircuits.Cash.Proof.node qq395 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq801)) RankCircuits.Cash.Proof.Kind.eq qq1303
   have qq1305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5136, 0, 0⟩) (⟨5136, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq388) rfl
   have qq1306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨5136, 0, 0⟩) (⟨0, 2568, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq801) rfl
   have qq1307 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1305 qq1306 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq1308 := RankCircuits.Cash.Proof.heqMul _ _ _ qq1304 qq1307
   have qq1311 := fun (qq1309 : RankCircuits.Cash.L.D qq216 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ qq76 (RankCircuits.Cash.L.linkGiven _ _ _ qq118 qq119) qq209 qq214 _ _ 5 _ (@RankCircuits.Cash.L.topD ℝ qq7 qq75)
     (RankCircuits.Cash.L.refute _ _ qq195) (RankCircuits.Cash.L.negD _ _ 6 qq208 qq207) qq1309 rfl
   have qq1312 := @RankCircuits.Cash.L.unpackD ℝ qq7 qq216 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ qq1311)
   have qq1313 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq212) rfl
   have qq1314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq210) rfl
   have qq1315 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1313 qq1314 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq1316 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq1312 qq892 qq1315
   have qq1317 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq1308 qq1316 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have qq1319 := RankCircuits.Cash.L.posScaleD _ _ _ _ qq345 qq502 (@RankCircuits.Cash.L.topD ℝ qq7 qq504)
   have qq1321 := fun (qq1318 : RankCircuits.Cash.L.D qq498 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ qq493 qq12 qq505 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq498) _ 1 5 _ qq1319 (RankCircuits.Cash.L.packD _ _ qq507)
     (RankCircuits.Cash.L.negD _ _ 6 qq527 qq525) qq1318 rfl
   have qq1322 := @RankCircuits.Cash.L.unpackD ℝ qq7 qq498 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ qq1321)
   let qq1324 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq141) 1 RankCircuits.Cash.Proof.eps
   let qq1325 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq1324
   let qq1326 := RankCircuits.Cash.Proof.node qq395 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq297) qq1325)
   have qq1327 := @RankCircuits.Cash.L.linkAtom ℝ qq7 RankCircuits.Cash.L.Rules.realLaw qq141
   have qq1328 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq1324 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq1329 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq297
   have qq1330 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq1328 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq1329)
   have qq1331 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq397 qq1330 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq1329)
   have qq1332 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1327 qq392 qq295 qq105 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq1325 qq395) qq1331
   have qq1333 := @RankCircuits.Cash.L.weaken ℝ _ qq139 1 3 rfl (RankCircuits.Cash.L.refute _ _ qq185)
   have qq1334 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq297 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1335 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq1324 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1336 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq297) qq1325 qq1329 (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq1324) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq1334 qq1335 qq22
   have qq1337 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq783 qq1336 qq22
   have qq1339 := fun (qq1323 : RankCircuits.Cash.L.D qq1326 3) => RankCircuits.Cash.L.orClash _ _ _ _ qq1332 qq1333 (RankCircuits.Cash.L.negD _ _ _ qq1337 qq1323)
   have qq1340 := @RankCircuits.Cash.L.unpackD ℝ qq7 qq1326 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ qq1339)
   have qq1341 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨80, 0, 0⟩) (⟨80, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq388) rfl
   have qq1342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨80, 0, 0⟩) (⟨0, 80, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq297) rfl
   have qq1343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨80, 0, 0⟩) (⟨80, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq1324) rfl
   let qq1344 := RankCircuits.Cash.Proof.leaf ⟨0, 80, 0⟩ qq297
   let qq1345 := RankCircuits.Cash.Proof.leaf ⟨80, 0, 0⟩ qq1324
   have qq1346 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1342 qq1343 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1344 qq1345)
   have qq1347 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨80, 0, 0⟩ qq388) (RankCircuits.Cash.Proof.node qq1344 qq1345)
   have qq1348 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1341 qq1346 qq1347
   have qq1349 := RankCircuits.Cash.Proof.heqMul _ _ _ qq1340 qq1348
   have qq1350 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq1322 qq1349 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ qq498 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ qq498 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have qq1351 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq388 (⟨5136, 0, 0⟩) (⟨80, 0, 0⟩) (⟨5216, 0, 0⟩) rfl
   have qq1352 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq1351 (@RankCircuits.Cash.Proof.aj ℝ _ qq498 _)
   let qq1353 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2568, 0⟩ qq801) (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ qq212)
   let qq1354 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq210
   let qq1355 := RankCircuits.Cash.Proof.node qq1353 qq1344
   let qq1356 := RankCircuits.Cash.Proof.node qq1345 qq1354
   have qq1357 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1353 qq1344) (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq1354 qq1345) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1355 qq1356)
   have qq1358 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq498 (RankCircuits.Cash.Proof.leaf ⟨5216, 0, 0⟩ qq388)) (RankCircuits.Cash.Proof.node qq1355 qq1356)
   have qq1359 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1352 qq1357 qq1358
   have qq1360 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq1317 qq1350 qq1359
   have qq1361 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq388 (⟨0, 9700, 0⟩) (⟨5216, 0, 0⟩) (⟨0, 4484, 0⟩) rfl
   have qq1362 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq1361 (@RankCircuits.Cash.Proof.aj ℝ _ qq498 _)
   let qq1363 := RankCircuits.Cash.Proof.node qq498 (RankCircuits.Cash.Proof.leaf ⟨0, 4484, 0⟩ qq388)
   have qq1364 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq1362 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1363 qq1287)
   let qq1365 := RankCircuits.Cash.Proof.node qq1290 qq1355
   have qq1366 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1290 qq1355) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1365 qq1356)
   have qq1367 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq1363 qq1287) (RankCircuits.Cash.Proof.node qq1365 qq1356)
   have qq1368 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1364 qq1366 qq1367
   have qq1369 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ qq1293 qq1360 qq1368
   have qq1370 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq300 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1371 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq300 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1372 := @RankCircuits.Cash.Proof.azl ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq1067)
   have qq1373 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq1371 qq1372
   have qq1374 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ qq296 qq1065 qq111 qq1370 qq1373
   have qq1375 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq1067 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1376 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq300) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq1067) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq300) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq1067) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq1371 qq1375 qq22
   have qq1377 := RankCircuits.Cash.L.negD _ _ 4 qq1376 (RankCircuits.Cash.L.packD _ _ qq1374)
   have qq1378 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq300) rfl
   have qq1379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq1067) rfl
   let qq1380 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq1067
   have qq1381 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1378 qq1379 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq301 qq1380)
   have qq1382 := RankCircuits.Cash.L.posScaleD _ _ _ 4 qq748 qq1381 qq1377
   have qq1383 := @RankCircuits.Cash.L.unpackD ℝ qq7 (RankCircuits.Cash.Proof.node qq301 qq1380) RankCircuits.Cash.Proof.Kind.eq qq1382
   have qq1384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) (⟨40, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq300) rfl
   have qq1385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨40, 0, 0⟩) (⟨0, 20, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq1067) rfl
   let qq1386 := RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ qq300
   let qq1387 := RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ qq1067
   have qq1388 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1384 qq1385 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1386 qq1387)
   have qq1389 := RankCircuits.Cash.Proof.heqMul _ _ _ qq1383 qq1388
   have qq1390 := @RankCircuits.Cash.Proof.hpos ℝ qq7 (⟨50000000, 0, 34657358⟩) rfl
   have qq1391 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have qq1392 := @RankCircuits.Cash.Proof.azl ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have qq1393 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq1391 qq1392
   have qq1394 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ qq31 qq1393)
   have qq1395 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1396 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1391 qq1395 qq22
   have qq1397 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) qq36 rfl
   have qq1398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq38 rfl
   have qq1399 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1397 qq1398 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq1400 := RankCircuits.Cash.L.posScaleD _ _ _ 2 qq1390 qq1399 (RankCircuits.Cash.L.negD _ _ 1 qq1396 qq1394)
   have qq1401 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
     (⟨50000000, 0, 34657358⟩) rfl
   have qq1402 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq20 qq1401 qq22
   have qq1403 := @RankCircuits.Cash.L.unpackD ℝ qq7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ qq1402 qq1400)
   have qq1404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨856663789128581102069643, 0, 89284999999⟩) (⟨0, 856663789128581102069643, 89284999999⟩) qq36 rfl
   have qq1405 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨856663789128581102069643, 0, 89284999999⟩) (⟨247180920256670770, 0, 17856⟩) qq38 rfl
   have qq1406 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1404 qq1405 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq1407 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq1403 qq43 qq1406
   have qq1408 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq903 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1409 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq903 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1410 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq903) qq1325 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq903) RankCircuits.Cash.Proof.z qq1325 qq1409 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq1325)
   have qq1411 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ qq899 qq1327 qq102 qq1408 qq1410
   have qq1412 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1409 qq1335 qq22
   have qq1413 := RankCircuits.Cash.L.negD _ _ 4 qq1412 (RankCircuits.Cash.L.packD _ _ qq1411)
   have qq1414 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq903) rfl
   have qq1415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq1324) rfl
   let qq1416 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq1324
   have qq1417 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1414 qq1415 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq904 qq1416)
   have qq1418 := RankCircuits.Cash.L.posScaleD _ _ _ 4 qq748 qq1417 qq1413
   have qq1419 := @RankCircuits.Cash.L.unpackD ℝ qq7 (RankCircuits.Cash.Proof.node qq904 qq1416) RankCircuits.Cash.Proof.Kind.eq qq1418
   have qq1420 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨160, 0, 0⟩) (⟨160, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq903) rfl
   have qq1421 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨160, 0, 0⟩) (⟨0, 80, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq1324) rfl
   let qq1422 := RankCircuits.Cash.Proof.leaf ⟨160, 0, 0⟩ qq903
   let qq1423 := RankCircuits.Cash.Proof.leaf ⟨0, 80, 0⟩ qq1324
   have qq1424 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1420 qq1421 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1422 qq1423)
   have qq1425 := RankCircuits.Cash.Proof.heqMul _ _ _ qq1419 qq1424
   have qq1426 := @RankCircuits.Cash.Proof.hpos ℝ qq7 (⟨1, 0, 248775⟩) rfl
   have qq1427 := @RankCircuits.Cash.Proof.epsL ℝ qq7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have qq1428 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) qq1427 rfl
   have qq1429 := @RankCircuits.Cash.Proof.epsL ℝ qq7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have qq1430 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨35714, 0, 0⟩) (⟨1, 0, 0⟩) (⟨35714, 0, 0⟩) qq1429 rfl
   have qq1431 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 0⟩)
     (⟨248776, 0, 0⟩) rfl
   have qq1432 := @RankCircuits.Cash.Proof.azl ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨35714, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have qq1433 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq1431 qq1432
   have qq1434 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ qq31 qq558 qq345 qq560 qq1428 qq1430 qq1433 (@Eq.refl Bool true)
   have qq1435 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨35714, 0, 0⟩)
     (⟨0, 35714, 0⟩) rfl
   have qq1436 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1431 qq1435 qq22
   have qq1437 := RankCircuits.Cash.L.negD _ _ 1 qq1436 (RankCircuits.Cash.L.packD _ _ qq1434)
   have qq1438 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) qq38 rfl
   have qq1439 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 35714, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 124387⟩) qq637 rfl
   have qq1440 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1438 qq1439 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq1441 := RankCircuits.Cash.L.posScaleD _ _ _ 2 qq1426 qq1440 qq1437
   have qq1442 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 17857, 124387⟩)
     (⟨17857, 0, 124387⟩) rfl
   have qq1443 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1395 qq1442 qq22
   have qq1444 := @RankCircuits.Cash.L.unpackD ℝ qq7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 124387⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ qq1443 qq1441)
   have qq1445 := @RankCircuits.Cash.Proof.hpos ℝ qq7 (⟨2492611132, 0, 17856⟩) rfl
   have qq1446 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2492611132, 0, 17856⟩) (⟨0, 2492611132, 17856⟩) qq38 rfl
   have qq1447 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 124387⟩) (⟨2492611132, 0, 17856⟩) (⟨20039, 0, 0⟩) qq637 rfl
   have qq1448 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1446 qq1447 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq1449 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq1444 qq1445 qq1448
   have qq1450 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq1425 qq1449 (@RankCircuits.Cash.Proof.left1 ℝ _ qq1422 qq1423 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ qq1423 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ qq1423 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ qq1422 _))
   have qq1451 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨0, 856663789128581102069643, 89284999999⟩ RankCircuits.Cash.Proof.eps) qq1422
   have qq1452 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     (⟨247180920256670770, 0, 17856⟩) (⟨0, 2492611132, 17856⟩) (⟨247180917764059638, 0, 17856⟩) rfl
   let qq1453 := RankCircuits.Cash.Proof.node qq1423 (RankCircuits.Cash.Proof.leaf ⟨20039, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have qq1454 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨247180917764059638, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) qq1453
   have qq1455 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq1452 qq1454
   let qq1456 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨247180917764059638, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) qq1453
   have qq1457 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 856663789128581102069643, 89284999999⟩ RankCircuits.Cash.Proof.eps) qq1422) qq1456
   have qq1458 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1451 qq1455 qq1457
   have qq1459 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq1407 qq1450 qq1458
   have qq1460 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq1389 qq1459 (@RankCircuits.Cash.Proof.both ℝ _ qq1386 qq1387 _ qq1456 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ qq1422 qq1386 _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ qq1386 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq1422)) (@RankCircuits.Cash.Proof.aj ℝ _ qq1387 qq1456) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let qq1462 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node qq395 qq753) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq735)
   have qq1463 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq752 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1464 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq397 qq1463 qq22
   have qq1465 := @RankCircuits.Cash.Proof.azl ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq735)
   have qq1466 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq1464 qq1465
   have qq1467 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ qq749 qq392 qq733 qq91 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq753 qq395) qq1466
   have qq1468 := @RankCircuits.Cash.L.weaken ℝ _ qq149 1 3 rfl (RankCircuits.Cash.L.refute _ _ qq175)
   have qq1470 := fun (qq1461 : RankCircuits.Cash.L.D qq1462 3) => RankCircuits.Cash.L.orClash _ _ _ _ qq1467 qq1468 (@RankCircuits.Cash.L.negD ℝ _ qq1462 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ qq395 qq753 _ _ _ _ _ qq783 qq756 qq22) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq735 _ _ (@Eq.refl Bool true)) qq22) qq1461)
   have qq1471 := @RankCircuits.Cash.L.unpackD ℝ qq7 qq1462 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ qq1470)
   have qq1472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨640, 0, 0⟩) (⟨0, 640, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq735) rfl
   have qq1473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨640, 0, 0⟩) (⟨640, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq388) rfl
   have qq1474 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨640, 0, 0⟩) (⟨640, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq752) rfl
   have qq1475 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1473 qq1474 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let qq1476 := RankCircuits.Cash.Proof.leaf ⟨640, 0, 0⟩ qq388
   let qq1477 := RankCircuits.Cash.Proof.leaf ⟨640, 0, 0⟩ qq752
   let qq1478 := RankCircuits.Cash.Proof.leaf ⟨0, 640, 0⟩ qq735
   have qq1479 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq1476 qq1477) qq1478
   have qq1480 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1475 qq1472 qq1479
   have qq1481 := RankCircuits.Cash.Proof.heqMul _ _ _ qq1471 qq1480
   have qq1482 := And.right (And.right (RankCircuits.Cash.L.Rules.inv qq116))
   have qq1483 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq1070 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1484 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Real.log qq116) qq1071 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq1070) qq1066 qq1483
   have qq1485 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq210 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1486 := RankCircuits.Cash.Proof.normNeg _ _ _ qq119 qq1485
   have qq1487 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq1070) qq215
   have qq1488 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq1484 qq1486 qq1487
   have qq1489 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq1488 qq1482
   have qq1490 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq1070 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq1491 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq210
   have qq1492 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq1070) qq215 qq1071 qq1491 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq1490 qq211 qq22
   have qq1493 := RankCircuits.Cash.L.negD _ _ 4 qq1492 (RankCircuits.Cash.L.packD _ _ qq1489)
   have qq1494 := @RankCircuits.Cash.L.unpackD ℝ qq7 (RankCircuits.Cash.Proof.node qq1071 qq1491) RankCircuits.Cash.Proof.Kind.eq qq1493
   have qq1495 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq1070) rfl
   have qq1496 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq210) rfl
   let qq1497 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ qq1070
   let qq1498 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ qq210
   have qq1499 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1495 qq1496 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1497 qq1498)
   have qq1500 := RankCircuits.Cash.Proof.heqMul _ _ _ qq1494 qq1499
   have qq1501 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq1481 qq1500 (@RankCircuits.Cash.Proof.both ℝ _ _ qq1478 qq1497 qq1498 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ qq1476 qq1477 qq1497 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ qq1477 qq1497) (@RankCircuits.Cash.Proof.aj ℝ _ qq1476 _)) (@RankCircuits.Cash.Proof.aj ℝ _ qq1478 qq1498) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have qq1502 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq53 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1503 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq53 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1504 := @RankCircuits.Cash.Proof.left1 ℝ _ qq647 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq53) qq246 RankCircuits.Cash.Proof.z qq647 qq1503 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq647)
   have qq1505 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ qq60 qq649 qq270 qq1502 qq1504
   have qq1506 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ qq1505)
   have qq1507 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq55 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1508 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq55 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1509 := @RankCircuits.Cash.Proof.azr ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq858)
   have qq1510 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq1508 qq1509
   have qq1511 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ qq59 qq857 qq73 qq1507 qq1510
   have qq1512 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ qq1511)
   have qq1513 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq858) rfl
   have qq1514 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq55) rfl
   let qq1515 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ qq858
   let qq1516 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ qq55
   have qq1517 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq1513 qq1514 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1515 qq1516)
   have qq1518 := RankCircuits.Cash.Proof.heqMul _ _ _ qq1512 qq1517
   have qq1519 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq1506 qq1518 (@RankCircuits.Cash.Proof.both ℝ _ qq647 _ qq1515 qq1516 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ qq647 qq1515) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq1516)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let qq1520 := RankCircuits.Cash.Proof.node qq1477 qq1515
   have qq1521 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1477 qq1515) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1520 qq1497)
   let qq1522 := RankCircuits.Cash.Proof.node qq1476 qq647
   let qq1523 := RankCircuits.Cash.Proof.node qq1520 qq1497
   have qq1524 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1476 qq647) qq1521 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1522 qq1523)
   let qq1525 := RankCircuits.Cash.Proof.node qq1478 qq1498
   let qq1526 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq53) qq1516
   let qq1527 := RankCircuits.Cash.Proof.node qq1525 qq1526
   have qq1528 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq1522 qq1523) qq1527
   have qq1529 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1524 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1525 qq1526) qq1528
   have qq1530 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ qq1501 qq1519 qq1529
   let qq1531 := RankCircuits.Cash.Proof.node qq1386 qq1522
   have qq1532 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨0, 856663789128581102069643, 89284999999⟩ RankCircuits.Cash.Proof.eps) qq1531
   have qq1533 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1386 qq1522) qq1532
   let qq1534 := RankCircuits.Cash.Proof.node qq1422 qq1497
   have qq1535 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1422 qq1497) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1520 qq1534)
   let qq1536 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 856663789128581102069643, 89284999999⟩ RankCircuits.Cash.Proof.eps) qq1531
   let qq1537 := RankCircuits.Cash.Proof.node qq1520 qq1534
   have qq1538 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1533 qq1535 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1536 qq1537)
   let qq1539 := RankCircuits.Cash.Proof.node qq1387 qq1456
   have qq1540 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq1536 qq1537) (RankCircuits.Cash.Proof.node qq1539 qq1527)
   have qq1541 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1538 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1539 qq1527) qq1540
   have qq1542 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ qq1460 qq1530 qq1541
   have qq1543 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq388 (⟨0, 4484, 0⟩) (⟨640, 0, 0⟩) (⟨0, 3844, 0⟩) rfl
   have qq1544 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq1543 (@RankCircuits.Cash.Proof.aj ℝ _ qq498 _)
   let qq1545 := RankCircuits.Cash.Proof.node qq498 (RankCircuits.Cash.Proof.leaf ⟨0, 3844, 0⟩ qq388)
   have qq1546 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq1544 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1545 qq647)
   let qq1547 := RankCircuits.Cash.Proof.node qq1545 qq647
   have qq1548 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq1546 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1386 qq1547)
   have qq1549 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨0, 856663789128581102069643, 89284999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node qq1386 qq1547)
   have qq1550 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq1548 qq1549
   let qq1551 := RankCircuits.Cash.Proof.node qq1251 qq1515
   have qq1552 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1251 qq1515) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1477 qq1551)
   let qq1553 := RankCircuits.Cash.Proof.node qq1477 qq1551
   have qq1554 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq1552 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1277 qq1553)
   let qq1555 := RankCircuits.Cash.Proof.node qq1497 qq1099
   have qq1556 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq1099 qq1497) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1422 qq1555)
   have qq1557 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq1277 qq1553) (RankCircuits.Cash.Proof.node qq1422 qq1555)
   have qq1558 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1554 qq1556 qq1557
   have qq1559 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1550 qq1558 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq1560 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq1324 (⟨80, 0, 0⟩) (⟨0, 80, 0⟩) rfl
   have qq1561 := @RankCircuits.Cash.Proof.azl ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨20039, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have qq1562 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq1560 qq1561
   have qq1563 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨247180917764059638, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨20039, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have qq1564 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq1562 qq1563
   have qq1565 := @RankCircuits.Cash.Proof.aj ℝ qq7 qq1387 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨247180917764059638, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨20039, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have qq1566 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq1564 qq1565
   have qq1567 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq210 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   have qq1568 := @RankCircuits.Cash.Proof.right1 ℝ _ qq1478 qq1498 qq1354 RankCircuits.Cash.Proof.z qq1478 qq1567 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq1478)
   let qq1569 := RankCircuits.Cash.Proof.node qq1478 qq1526
   have qq1570 := @RankCircuits.Cash.Proof.right0 ℝ _ qq1525 qq1526 qq1354 qq1478 qq1569 qq1568 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1478 qq1526)
   let qq1571 := RankCircuits.Cash.Proof.node qq1387 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨247180917764059638, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨20039, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have qq1572 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1566 qq1570 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq1571 qq1569)
   have qq1573 := @RankCircuits.Cash.Proof.aj ℝ qq7 qq1365 (RankCircuits.Cash.Proof.node qq1571 qq1569)
   have qq1574 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq1572 qq1573
   have qq1575 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1559 qq1574 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq1576 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq1369 qq1542 qq1575
   have qq1577 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 RankCircuits.Cash.Proof.eps (⟨856663789128581102069643, 0, 89284999999⟩) (⟨0, 856663789128581102069643, 89284999999⟩) rfl
   have qq1578 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq300 (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
   have qq1579 := @RankCircuits.Cash.Proof.left0 ℝ _ qq307 qq11 qq1386 RankCircuits.Cash.Proof.z qq11 qq1578 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq11)
   have qq1580 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq388 (⟨3844, 0, 0⟩) (⟨0, 3844, 0⟩) rfl
   have qq1581 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq533 qq1580 qq22
   have qq1582 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1581 qq650 qq22
   have qq1583 := @RankCircuits.Cash.Proof.both ℝ _ qq448 qq1182 qq1386 qq1547 qq11 RankCircuits.Cash.Proof.z qq11 qq1579 qq1582 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq11)
   have qq1584 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1577 qq1583 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq11)
   have qq1585 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq738 (⟨0, 320, 0⟩) (⟨320, 0, 0⟩) rfl
   have qq1586 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq752 (⟨0, 640, 0⟩) (⟨640, 0, 0⟩) rfl
   have qq1587 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq847 (⟨10020, 0, 0⟩) (⟨0, 10020, 0⟩) rfl
   have qq1588 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq858 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have qq1589 := @RankCircuits.Cash.Proof.both ℝ _ qq854 qq867 qq1251 qq1515 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq1587 qq1588 qq22
   have qq1590 := @RankCircuits.Cash.Proof.both ℝ _ qq768 qq870 qq1477 qq1551 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq1586 qq1589 qq22
   have qq1591 := @RankCircuits.Cash.Proof.both ℝ _ qq745 qq1142 qq1277 qq1553 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq1585 qq1590 qq22
   have qq1592 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq903 (⟨0, 160, 0⟩) (⟨160, 0, 0⟩) rfl
   have qq1593 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq1070 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   have qq1594 := @RankCircuits.Cash.Proof.both ℝ _ qq1077 qq1092 qq1497 qq1099 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq1593 qq1104 qq22
   have qq1595 := @RankCircuits.Cash.Proof.both ℝ _ qq910 qq1196 qq1422 qq1555 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq1592 qq1594 qq22
   have qq1596 := @RankCircuits.Cash.Proof.both ℝ _ qq1144 (RankCircuits.Cash.Proof.node qq910 qq1196) (RankCircuits.Cash.Proof.node qq1277 qq1553)
     (RankCircuits.Cash.Proof.node qq1422 qq1555) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq1591 qq1595 qq22
   have qq1597 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1584 qq1596 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq11)
   have qq1598 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq544 (⟨0, 10020, 0⟩) (⟨10020, 0, 0⟩) rfl
   have qq1599 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq982 qq1598 qq22
   have qq1600 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq900 (⟨320, 0, 0⟩) (⟨0, 320, 0⟩) rfl
   have qq1601 := @RankCircuits.Cash.Proof.both ℝ _ qq1202 qq911 qq1289 qq1279 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq1599 qq1600 qq22
   have qq1602 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq297 (⟨80, 0, 0⟩) (⟨0, 80, 0⟩) rfl
   have qq1603 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq801 (⟨2568, 0, 0⟩) (⟨0, 2568, 0⟩) rfl
   have qq1604 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq212 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   have qq1605 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1603 qq1604 qq22
   have qq1606 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1605 qq1602 qq22
   have qq1607 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node qq1202 qq911)
     (RankCircuits.Cash.Proof.node qq1166 qq308) qq1290 qq1355 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq1601 qq1606 qq22
   have qq1608 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq735 (⟨640, 0, 0⟩) (⟨0, 640, 0⟩) rfl
   have qq1609 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq53 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq1610 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq55 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have qq1611 := @RankCircuits.Cash.Proof.both ℝ _ qq246 qq1214 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq53) qq1516 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq1609 qq1610 qq22
   have qq1612 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1608 qq1611 qq22
   have qq1613 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq1067 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
   have qq1614 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     (⟨0, 247180917764059638, 17856⟩) (⟨247180917764059638, 0, 17856⟩) rfl
   have qq1615 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 20039, 0⟩)
     (⟨20039, 0, 0⟩) rfl
   have qq1616 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1614 qq1615 qq22
   have qq1617 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1613 qq1616 qq22
   have qq1618 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1617 qq1612 qq22
   have qq1619 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1607 qq1618 qq22
   have qq1620 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq1597 qq1619 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq11)
   have qq1623 := fun (qq1 : ¬4 * qq3 < qq5) => have qq970 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq969 (RankCircuits.Cash.Proof.negLT _ _ _ qq1) :);
     have qq974 := (RankCircuits.Cash.L.posScaleD _ _ _ 5 qq963 qq973 (RankCircuits.Cash.L.packD _ _ qq970) :); have qq977 := (RankCircuits.Cash.L.posScaleD _ _ _ _ qq562 qq976 qq974 :); have qq986 := (fun
     (qq928 : RankCircuits.Cash.L.D qq934 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ qq935 qq979 qq981 qq984 _ _ _ _ qq937 (RankCircuits.Cash.L.refute _ _ qq962) qq977 qq928 (@Eq.refl Bool true) :);
     have qq987 := (@RankCircuits.Cash.L.unpackD ℝ qq7 qq934 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ qq986) :); have qq988 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _
     (RankCircuits.Cash.Proof.heqMul _ _ _ qq924 qq927) qq987 (@RankCircuits.Cash.Proof.right0 ℝ _ qq931 qq933 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq931) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq933)) :);
     have qq1007 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq988 (RankCircuits.Cash.Proof.heqMul _ _ _ qq993 qq998) qq1006 :);
     have qq1016 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq907 qq912) qq1007 qq1015 :);
     have qq1137 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ qq1016 qq1118 qq1136 :);
     have qq1174 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq897 qq1137 qq1173 :);
     have qq1222 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq732 qq1174 qq1221 :);
     have qq1621 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq1222 qq1576 qq1620 :);
     have qq1622 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq29 qq1621 qq320 :); (RankCircuits.Cash.Proof.hfalse qq1622 :)
   exact Classical.byContradiction qq1623)

theorem GoodBrick.disjoint (hb : GoodBrick e b) (v : e.Valid)
    {x : Cell e.d} (hx : GoodCell e x) :
    Disjoint (brickSector e b : Set (Slope (Axis e.d)))
      (cellSector e x : Set (Slope (Axis e.d))) := by
  rw [Set.disjoint_left]
  intro q hq hq'
  (set_option backward.isDefEq.respectTransparency false in
   have qq2 := @RankCircuits.Cash.Rules.natNonneg ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) e.d
   have qq3 : (0 : ℝ) ≤ (Nat.cast e.d) := qq2
   have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   have qq5 : ((4 * Nat.cast e.d) : ℝ) < (|q (Sum.inr b.active)|) := (far_slope hb v hq)
   have qq6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have qq7 : ((|q (Sum.inr b.active)|) : ℝ) ≤ (2 * Nat.cast e.d) := (GoodCell.slope_tag hx v hq' b.active)
   have qq8 := lt_irrefl _ (by linear_combination qq3 + (1 / 2) * qq5 + (1 / 2) * qq7 : (0 : ℝ) < 0)
   exact Classical.byContradiction (fun (qq1 : ¬False) => qq8))

end OAI.NumberTheory.EllipticRank.Housing
