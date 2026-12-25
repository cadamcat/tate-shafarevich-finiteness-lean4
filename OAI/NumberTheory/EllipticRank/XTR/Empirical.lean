-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.NSA.RAvg
public import OAI.NumberTheory.RankCircuits.NSA.Analytic
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

namespace FProb
open Finset Real

variable {I J : Type*}

private theorem exists_good (P : FProb J) {f : J → ℝ} {a : ℝ}
    (hf : P.eval f ≤ a) : ∃ j ∈ P.supp, f j ≤ a := by
  by_contra! h
  obtain ⟨j,hj⟩ := P.supp_nonempty
  exact (P.mono_on_strict (f:=fun _ => a) (fun j m => (h j m).le)
    ⟨j,hj,h j hj⟩).not_ge (by simpa)

private theorem greedy [Fintype I] (P : FProb J) (g : I → J → ℝ)
    (mgf : ∀ i, P.eval (fun j => exp (g i j)) ≤ 1) (n : ℕ) :
    ∃ x : Fin n → J, (∀ k, x k ∈ P.supp) ∧
      ∑ i, exp (∑ k, g i (x k)) ≤ Nat.card I := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun k => k.elim0, by simp [Nat.card_eq_fintype_card]⟩
  | succ n ih =>
    obtain ⟨x,m,h⟩ := ih
    let e i := exp (∑ k, g i (x k))
    have next : P.eval (fun j => ∑ i, e i * exp (g i j)) ≤ Nat.card I := by
      rw [FMeasure.eval_sum]
      refine le_trans (sum_le_sum fun i _ => ?_) h
      rw [FMeasure.eval_mul]
      exact mul_le_of_le_one_right (exp_pos _).le (mgf i)
    obtain ⟨j,mj,t⟩ := P.exists_good next
    exact ⟨Fin.snoc x j, fun k => by cases k using Fin.lastCases <;> simp [m,mj],
      by simpa [e,Fin.sum_univ_castSucc,exp_add] using t⟩

private theorem shift (P : FProb J) (f : J → ℝ) (z : P.eval f = 0)
    {b : ℝ} (hb : 10 ≤ b) (u : ∀ j ∈ P.supp, |f j| ≤ 2*b) :
    P.eval (fun j => exp ((b^5)⁻¹ * (f j - 1/(2*b)))) ≤ 1 := by
  have bp : 0 < b := by linarith
  have next j (m : j ∈ P.supp) :
      exp ((b^5)⁻¹ * (f j - 1/(2*b))) ≤ 1 + (b^5)⁻¹ * f j := by
    have sm : |(b^5)⁻¹ * (f j - 1/(2*b))| ≤ 3/b^4 := by
      rw [abs_le]
      constructor <;> field_simp <;> (first
                                      | (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                         let q5 := Cash.Proof.pre (f j) 1 Cash.Proof.eps
                                         have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (f j)) q6
                                         have q8 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         let q9 := Cash.Proof.pre |f j| 1 Cash.Proof.eps
                                         let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                         have q11 := @Cash.Proof.aj ℝ q4 q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                         have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|f j|)) (Cash.Proof.normNeg _ _ _ q7 q8) q11
                                         have q13 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 (f j)))
                                         have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (And.left q13)
                                         have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨199, 0, 19⟩) (⟨199, 0, 19⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                         have q16 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨199, 0, 19⟩) rfl) q15
                                         let q17 := Cash.Proof.pre b 1 Cash.Proof.eps
                                         have q18 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q17) rfl
                                         have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 b) q18
                                         have q20 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|f j|)) q20
                                         let q22 := Cash.Proof.leaf ⟨2, 0, 0⟩ q17
                                         let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                         have q24 := Cash.Proof.normSub _ _ _ _ _ q19 q21 (@Cash.Proof.ajs ℝ q4 q22 q23)
                                         have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 (u _ m)
                                         have q26 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q16 q25 (@Cash.Proof.right0 ℝ _ q23 q22 _ _ _ (@Cash.Proof.aj ℝ _ _ q23) (@Cash.Proof.aj ℝ _ _ q22))
                                         have q27 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                         have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 10) q27
                                         have q29 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                         have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q28 q29
                                         have q31 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q30 hb
                                         have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                         have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q4 q17) rfl
                                         have q34 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 9⟩ q17)
                                         have q35 := Cash.Proof.hmul _ _ _ _ _ q31 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q32 q33 q34)
                                         have q36 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q9)
                                         have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (⟨0, 1, 9⟩) q36 rfl
                                         have q38 := Cash.Proof.preB b _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                         have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨2, 0, 0⟩) (⟨1, 0, 4⟩) q38 rfl
                                         have q40 := Cash.Proof.mulR _ _ _ _ _ _ q37 q39 (@Cash.Proof.ajs ℝ _ _ _)
                                         have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q9) rfl
                                         have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q4 q17) rfl
                                         let q43 := Cash.Proof.leaf ⟨0, 2, 0⟩ q17
                                         have q44 := Cash.Proof.mulR _ _ _ _ _ _ q41 q42 (@Cash.Proof.aj ℝ q4 q10 q43)
                                         let q45 := Cash.Proof.pre b 2 Cash.Proof.eps
                                         have q46 := @Cash.Proof.aj ℝ q4 q10 (Cash.Proof.leaf ⟨1, 0, 4⟩ q45)
                                         let q47 := Cash.Proof.pre b 1 q9
                                         let q48 := Cash.Proof.leaf ⟨0, 1, 9⟩ q47
                                         let q49 := Cash.Proof.node q48 q43
                                         have q50 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q10 (Cash.Proof.leaf ⟨1, 0, 4⟩ q45)) q49
                                         have q51 := Cash.Proof.both _ _ _ _ _ _ _ q46 (@Cash.Proof.ajs ℝ q4 q43 q48) q50
                                         have q52 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q35 q25 (Cash.Proof.mulL _ _ _ _ _ _ q44 q40 q51)
                                         have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                         have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsL ℝ q4 q17) rfl
                                         have q55 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 9⟩ q17)
                                         have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨1, 0, 0⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q4 q17) rfl
                                         have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨0, 1, 9⟩) (⟨1, 0, 99⟩) q38 rfl
                                         have q58 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 9⟩ q17) (Cash.Proof.leaf ⟨1, 0, 99⟩ q45)
                                         have q59 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 99⟩ q45)
                                         have q60 := @Cash.Proof.aLeaf ℝ q4 q17 (⟨0, 1, 9⟩) (⟨0, 1, 9⟩) (⟨0, 1, 4⟩) rfl
                                         have q61 := Cash.Proof.both _ _ _ _ _ _ _ q59 q60 (@Cash.Proof.aj ℝ _ _ _)
                                         have q62 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q53 q54 q55) (Cash.Proof.mulR _ _ _ _ _ _ q56 q57 q58) q61
                                         have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 4⟩) (⟨10, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q17) rfl
                                         have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                         have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 99⟩) (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q4 q45) rfl
                                         have q66 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 9⟩ q45)
                                         have q67 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 9⟩ q45)) q43
                                         have q68 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q64 q65 q66) q63 q67
                                         have q69 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.hsq _ _ q62) (@Cash.Proof.hpos ℝ q4 (⟨10, 0, 0⟩) rfl) q68
                                         have q70 := @Cash.Proof.ajs ℝ q4 q10 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps)
                                         have q71 := @Cash.Proof.aLeaf ℝ q4 q45 (⟨1, 0, 4⟩) (⟨1, 0, 9⟩) (⟨3, 0, 9⟩) rfl
                                         have q72 := Cash.Proof.both _ _ _ _ _ _ _ q70 q71 (@Cash.Proof.aj ℝ _ _ _)
                                         have q73 := @Cash.Proof.aLeaf ℝ q4 q17 (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) rfl
                                         let q74 := Cash.Proof.leaf ⟨0, 4, 0⟩ q17
                                         let q75 := Cash.Proof.node q48 q74
                                         have q76 := @Cash.Proof.left1 ℝ _ q48 q43 q43 q74 q75 q73 (@Cash.Proof.aj ℝ q4 q48 q74)
                                         let q77 := Cash.Proof.leaf ⟨3, 0, 9⟩ q45
                                         have q78 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) q10) q77) q75
                                         have q79 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q52 q69 (Cash.Proof.both _ _ _ _ _ _ _ q72 q76 q78)
                                         have q80 := @Cash.Proof.aLeaf ℝ q4 q17 (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
                                         have q81 := @Cash.Proof.right1 ℝ _ q48 q74 q22 q43 q49 q80 (@Cash.Proof.aj ℝ q4 q48 q43)
                                         have q82 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨199, 0, 19⟩) (⟨10, 0, 0⟩) (⟨399, 0, 19⟩) rfl
                                         have q83 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q84 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨399, 0, 19⟩ Cash.Proof.eps)
                                         have q85 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨399, 0, 19⟩ Cash.Proof.eps) q77
                                         have q86 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q82 q83 q84) q85
                                         let q87 := Cash.Proof.node (Cash.Proof.leaf ⟨399, 0, 19⟩ Cash.Proof.eps) q77
                                         have q88 := Cash.Proof.both _ _ _ _ _ _ _ q86 q81 (@Cash.Proof.aj ℝ q4 q87 q49)
                                         have q89 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q26 q79 q88
                                         have q90 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 b)
                                         have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                                         have q92 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q45) rfl
                                         have q93 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 3) (Cash.Proof.powDouble _ _ _ _ q90 q91) q92
                                         have q94 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨2, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q45) rfl
                                         have q95 := Cash.Proof.normMul _ _ _ _ _ q93 (@Cash.Proof.normNat ℝ q4 2) q94
                                         have q96 := @Cash.Proof.cLeaf ℝ q4 q45 (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                         have q97 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
                                         have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
                                         have q99 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) (@Cash.Proof.normAtom ℝ q4 (f j)) q98
                                         let q100 := Cash.Proof.pre b 1 q5
                                         have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q100) rfl
                                         have q102 := Cash.Proof.normMul _ _ _ _ _ q99 (@Cash.Proof.normNat ℝ q4 2) q101
                                         have q103 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q104 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q103
                                         have q105 := Cash.Proof.normSub _ _ _ _ _ q102 q104 (@Cash.Proof.ajs ℝ _ _ _)
                                         have q106 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q107 := @Cash.Proof.cLeaf ℝ q4 q100 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                         have q108 := Cash.Proof.both _ _ _ _ _ _ _ q106 q107 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                         have q109 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q95 q96) (Cash.Proof.normNeg _ _ _ q105 q108) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                         have q111 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 19⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q4 q100) rfl
                                         have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                         have q113 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨1, 0, 19⟩) (⟨0, 3, 9⟩) (@Cash.Proof.epsR ℝ q4 q45) rfl
                                         let q114 := Cash.Proof.leaf ⟨0, 3, 9⟩ q45
                                         have q115 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 19⟩ Cash.Proof.eps) q114
                                         have q116 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 19⟩ Cash.Proof.eps) q114) (Cash.Proof.leaf ⟨0, 1, 9⟩ q100)
                                         have q117 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q112 q113 q115) q111 q116
                                         have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q9) rfl
                                         have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
                                         let q121 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
                                         have q122 := Cash.Proof.mulR _ _ _ _ _ _ q119 q120 (@Cash.Proof.aj ℝ q4 q23 q121)
                                         have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) q36 rfl
                                         have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) q97 rfl
                                         have q125 := Cash.Proof.mulR _ _ _ _ _ _ q123 q124 (@Cash.Proof.ajs ℝ _ _ _)
                                         let q126 := Cash.Proof.node q23 q121
                                         let q127 := Cash.Proof.leaf ⟨1, 0, 9⟩ q100
                                         let q128 := Cash.Proof.leaf ⟨1, 0, 9⟩ q47
                                         have q129 := @Cash.Proof.aj ℝ q4 q126 (Cash.Proof.node q127 q128)
                                         have q130 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q35 q14 (Cash.Proof.mulL _ _ _ _ _ _ q122 q125 q129)
                                         have q131 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨2, 0, 0⟩) (⟨0, 20, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                         have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q17) rfl
                                         have q133 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 20, 0⟩ Cash.Proof.eps) q22
                                         have q134 := Cash.Proof.hmul _ _ _ _ _ q31 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q131 q132 q133)
                                         have q135 := @Cash.Proof.ajs ℝ q4 q23 (Cash.Proof.leaf ⟨0, 20, 0⟩ Cash.Proof.eps)
                                         let q136 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 20, 0⟩ Cash.Proof.eps) q23
                                         have q137 := Cash.Proof.left0 _ _ _ _ _ q135 (@Cash.Proof.aj ℝ q4 q136 q121)
                                         let q138 := Cash.Proof.node q128 q22
                                         have q139 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q128 q22) (@Cash.Proof.aj ℝ q4 q127 q138)
                                         have q140 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q136 q121) (Cash.Proof.node q127 q138)
                                         have q141 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q130 q134 (Cash.Proof.both _ _ _ _ _ _ _ q137 q139 q140)
                                         have q142 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 19⟩) (⟨0, 20, 0⟩) (⟨0, 399, 19⟩) rfl
                                         have q143 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 399, 19⟩ Cash.Proof.eps) q23
                                         let q144 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 399, 19⟩ Cash.Proof.eps) q23
                                         let q145 := Cash.Proof.node q121 q114
                                         have q146 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q142 q143) (@Cash.Proof.ajs ℝ q4 q114 q121) (@Cash.Proof.aj ℝ q4 q144 q145)
                                         have q147 := @Cash.Proof.cLeaf ℝ q4 q100 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
                                         have q148 := @Cash.Proof.right0 ℝ _ q127 q138 (Cash.Proof.leaf ⟨0, 1, 9⟩ q100) Cash.Proof.z q138 q147 (@Cash.Proof.azl ℝ q4 q138)
                                         let q149 := Cash.Proof.node q144 q145
                                         have q150 := Cash.Proof.both _ _ _ _ _ _ _ q146 q148 (@Cash.Proof.aj ℝ q4 q149 q138)
                                         have q152 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨399, 0, 19⟩) (⟨0, 399, 19⟩) rfl
                                         have q153 := Cash.Proof.right0 _ _ _ _ _ q152 (@Cash.Proof.azl ℝ q4 q23)
                                         have q154 := @Cash.Proof.cLeaf ℝ q4 q45 (⟨3, 0, 9⟩) (⟨0, 3, 9⟩) rfl
                                         have q155 := Cash.Proof.right1 _ _ _ _ _ q154 (@Cash.Proof.azr ℝ q4 q121)
                                         have q156 := Cash.Proof.both _ _ _ _ _ _ _ q153 q155 (@Cash.Proof.aj ℝ q4 q23 q121)
                                         have q157 := @Cash.Proof.cLeaf ℝ q4 q47 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
                                         have q158 := @Cash.Proof.cLeaf ℝ q4 q17 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q159 := Cash.Proof.both _ _ _ _ _ _ _ q157 q158 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                         have q160 := @Cash.Proof.both ℝ _ q87 q49 q149 q138 q126 Cash.Proof.z q126 q156 q159 (@Cash.Proof.azr ℝ q4 q126)
                                         have q162 := Cash.Proof.both _ _ _ _ _ _ _ q20 q6 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                         have q164 := fun (q1 : ¬-(3 * b ^ 2 * 2) ≤ b * f j * 2 - 1) => have q110 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q109 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                           have q118 := (Cash.Proof.hmul _ _ _ _ _ q110 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 19⟩) rfl) q117 :); have q151 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q118 q141 q150 :);
                                           have q161 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q89 q151 q160 :); have q163 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q14 q161 q162 :); (Cash.Proof.hfalse q163 :)
                                         exact Classical.byContradiction q164)
                                      | (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                         let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                         have q5 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                         have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 10) q5
                                         let q7 := Cash.Proof.pre b 1 Cash.Proof.eps
                                         have q8 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                         have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q6 q8
                                         have q10 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q9 hb
                                         have q11 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                         have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                                         have q13 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 9⟩ q7)
                                         have q14 := Cash.Proof.hmul _ _ _ _ _ q10 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q11 q12 q13)
                                         have q15 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q7) rfl
                                         have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 b) q15
                                         let q17 := Cash.Proof.pre |f j| 1 Cash.Proof.eps
                                         have q18 := @Cash.Proof.cLeaf ℝ q4 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|f j|)) q18
                                         let q20 := Cash.Proof.leaf ⟨2, 0, 0⟩ q7
                                         let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
                                         have q22 := Cash.Proof.normSub _ _ _ _ _ q16 q19 (@Cash.Proof.ajs ℝ q4 q20 q21)
                                         have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (u _ m)
                                         have q24 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q17)
                                         have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (⟨0, 1, 9⟩) q24 rfl
                                         have q26 := Cash.Proof.preB b _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                         have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨2, 0, 0⟩) (⟨1, 0, 4⟩) q26 rfl
                                         have q28 := Cash.Proof.mulR _ _ _ _ _ _ q25 q27 (@Cash.Proof.ajs ℝ _ _ _)
                                         have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q17) rfl
                                         have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q4 q7) rfl
                                         let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                                         let q32 := Cash.Proof.leaf ⟨0, 2, 0⟩ q7
                                         have q33 := Cash.Proof.mulR _ _ _ _ _ _ q29 q30 (@Cash.Proof.aj ℝ q4 q31 q32)
                                         let q34 := Cash.Proof.pre b 2 Cash.Proof.eps
                                         have q35 := @Cash.Proof.aj ℝ q4 q31 (Cash.Proof.leaf ⟨1, 0, 4⟩ q34)
                                         let q36 := Cash.Proof.leaf ⟨0, 1, 9⟩ (Cash.Proof.pre b 1 q17)
                                         have q37 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q31 (Cash.Proof.leaf ⟨1, 0, 4⟩ q34)) (Cash.Proof.node q36 q32)
                                         have q38 := Cash.Proof.both _ _ _ _ _ _ _ q35 (@Cash.Proof.ajs ℝ q4 q32 q36) q37
                                         have q39 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q14 q23 (Cash.Proof.mulL _ _ _ _ _ _ q33 q28 q38)
                                         have q40 := And.left (And.right (@Cash.Rules.abs_rule ℝ q4 (f j)))
                                         let q41 := Cash.Proof.pre (f j) 1 Cash.Proof.eps
                                         have q42 := @Cash.Proof.cLeaf ℝ q4 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (f j)) q42
                                         have q44 := @Cash.Proof.aj ℝ q4 q31 (Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
                                         have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|f j|)) q43 q44
                                         have q46 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q45 q40
                                         have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                         have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsL ℝ q4 q7) rfl
                                         have q49 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 9⟩ q7)
                                         have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨1, 0, 0⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                                         have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨0, 1, 9⟩) (⟨1, 0, 99⟩) q26 rfl
                                         have q52 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 9⟩ q7) (Cash.Proof.leaf ⟨1, 0, 99⟩ q34)
                                         have q53 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 99⟩ q34)
                                         have q54 := @Cash.Proof.aLeaf ℝ q4 q7 (⟨0, 1, 9⟩) (⟨0, 1, 9⟩) (⟨0, 1, 4⟩) rfl
                                         have q55 := Cash.Proof.both _ _ _ _ _ _ _ q53 q54 (@Cash.Proof.aj ℝ _ _ _)
                                         have q56 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q47 q48 q49) (Cash.Proof.mulR _ _ _ _ _ _ q50 q51 q52) q55
                                         have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 4⟩) (⟨10, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                                         have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                         have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 99⟩) (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q4 q34) rfl
                                         let q60 := Cash.Proof.leaf ⟨1, 0, 9⟩ q34
                                         have q61 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) q60
                                         have q62 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) q60) q32
                                         have q63 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q58 q59 q61) q57 q62
                                         have q64 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.hsq _ _ q56) (@Cash.Proof.hpos ℝ q4 (⟨10, 0, 0⟩) rfl) q63
                                         have q65 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q46 q64 (@Cash.Proof.right0 ℝ _ _ q32 _ _ _ (@Cash.Proof.both ℝ _ q31 _ _ q60 _ _ _ (@Cash.Proof.ajs ℝ _ q31 _) (@Cash.Proof.aj ℝ _ _ q60)
                                           (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q32))
                                         have q66 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                         have q67 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨201, 0, 19⟩) (⟨10, 0, 0⟩) (⟨401, 0, 19⟩) rfl
                                         have q68 := @Cash.Proof.cLeaf ℝ q4 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q69 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨401, 0, 19⟩ Cash.Proof.eps)
                                         let q70 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q41) q60
                                         have q71 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨401, 0, 19⟩ Cash.Proof.eps) q70
                                         have q72 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q67 q68 q69) q71
                                         have q73 := @Cash.Proof.azr ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨401, 0, 19⟩ Cash.Proof.eps) q70)
                                         have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨201, 0, 19⟩) (⟨201, 0, 19⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                         have q75 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨201, 0, 19⟩) rfl) q74
                                         have q76 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q75 q23 (@Cash.Proof.right0 ℝ _ q21 q20 _ _ _ (@Cash.Proof.aj ℝ _ _ q21) (@Cash.Proof.aj ℝ _ _ q20))
                                         have q77 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q76 q65 (Cash.Proof.both _ _ _ _ _ _ _ q72 q66 q73)
                                         have q78 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q41)
                                         have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 rfl
                                         have q80 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) (@Cash.Proof.normAtom ℝ q4 (f j)) q79
                                         let q81 := Cash.Proof.pre b 1 q41
                                         have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q81) rfl
                                         have q83 := Cash.Proof.normMul _ _ _ _ _ q80 (@Cash.Proof.normNat ℝ q4 2) q82
                                         have q84 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q85 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q84
                                         have q86 := Cash.Proof.normSub _ _ _ _ _ q83 q85 (@Cash.Proof.ajs ℝ _ _ _)
                                         have q87 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 b)
                                         have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                                         have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q34) rfl
                                         have q90 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q87 q88) (@Cash.Proof.normNat ℝ q4 2) q89
                                         have q91 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q34) rfl
                                         have q92 := Cash.Proof.normMul _ _ _ _ _ q90 (@Cash.Proof.normNat ℝ q4 3) q91
                                         have q93 := @Cash.Proof.cLeaf ℝ q4 q34 (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                         have q94 := Cash.Proof.normSub _ _ _ _ _ q86 (Cash.Proof.normNeg _ _ _ q92 q93) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                         have q96 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q4 q81) rfl
                                         have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                         have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨1, 0, 19⟩) (⟨0, 3, 9⟩) (@Cash.Proof.epsR ℝ q4 q34) rfl
                                         let q99 := Cash.Proof.leaf ⟨0, 3, 9⟩ q34
                                         have q100 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 19⟩ Cash.Proof.eps) q99
                                         have q101 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 19⟩ Cash.Proof.eps) q99) (Cash.Proof.leaf ⟨1, 0, 9⟩ q81)
                                         have q102 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q97 q98 q100) q96 q101
                                         have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q17) rfl
                                         have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q41) rfl
                                         let q106 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
                                         have q107 := Cash.Proof.mulR _ _ _ _ _ _ q104 q105 (@Cash.Proof.aj ℝ q4 q21 q106)
                                         have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) q24 rfl
                                         have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (⟨0, 1, 9⟩) q78 rfl
                                         have q110 := Cash.Proof.mulR _ _ _ _ _ _ q108 q109 (@Cash.Proof.ajs ℝ _ _ _)
                                         let q111 := Cash.Proof.leaf ⟨0, 1, 9⟩ q81
                                         let q112 := Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre b 1 q17)
                                         have q113 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q21 q106) (Cash.Proof.node q111 q112)
                                         have q114 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q14 q46 (Cash.Proof.mulL _ _ _ _ _ _ q107 q110 q113)
                                         have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨2, 0, 0⟩) (⟨0, 20, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                         have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                                         have q117 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 20, 0⟩ Cash.Proof.eps) q20
                                         have q118 := Cash.Proof.hmul _ _ _ _ _ q10 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q115 q116 q117)
                                         have q119 := @Cash.Proof.ajs ℝ q4 q21 (Cash.Proof.leaf ⟨0, 20, 0⟩ Cash.Proof.eps)
                                         let q120 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 20, 0⟩ Cash.Proof.eps) q21
                                         have q121 := Cash.Proof.left0 _ _ _ _ _ q119 (@Cash.Proof.aj ℝ q4 q120 q106)
                                         let q122 := Cash.Proof.node q112 q20
                                         have q123 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q112 q20) (@Cash.Proof.aj ℝ q4 q111 q122)
                                         have q124 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q120 q106) (Cash.Proof.node q111 q122)
                                         have q125 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q114 q118 (Cash.Proof.both _ _ _ _ _ _ _ q121 q123 q124)
                                         have q126 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 19⟩) (⟨0, 20, 0⟩) (⟨0, 401, 19⟩) rfl
                                         have q127 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 401, 19⟩ Cash.Proof.eps) q21
                                         let q128 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 401, 19⟩ Cash.Proof.eps) q21
                                         let q129 := Cash.Proof.node q106 q99
                                         have q130 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q126 q127) (@Cash.Proof.ajs ℝ q4 q99 q106) (@Cash.Proof.aj ℝ q4 q128 q129)
                                         have q131 := @Cash.Proof.cLeaf ℝ q4 q81 (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) rfl
                                         have q132 := @Cash.Proof.right0 ℝ _ q111 q122 (Cash.Proof.leaf ⟨1, 0, 9⟩ q81) Cash.Proof.z q122 q131 (@Cash.Proof.azl ℝ q4 q122)
                                         have q133 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q128 q129) q122
                                         have q135 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨401, 0, 19⟩) (⟨0, 401, 19⟩) rfl
                                         have q136 := Cash.Proof.right0 _ _ _ _ _ q135 (@Cash.Proof.azl ℝ q4 q21)
                                         have q137 := @Cash.Proof.cLeaf ℝ q4 q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q138 := @Cash.Proof.aLeaf ℝ q4 q34 (⟨1, 0, 9⟩) (⟨0, 3, 9⟩) (⟨0, 1, 4⟩) rfl
                                         let q139 := Cash.Proof.leaf ⟨0, 1, 4⟩ q34
                                         have q140 := Cash.Proof.both _ _ _ _ _ _ _ q137 q138 (@Cash.Proof.azl ℝ q4 q139)
                                         have q141 := Cash.Proof.both _ _ _ _ _ _ _ q136 q140 (@Cash.Proof.aj ℝ q4 q21 q139)
                                         have q142 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q21 q139) q122
                                         have q145 := fun (q1 : ¬b * f j * 2 - 1 ≤ b ^ 2 * 2 * 3) => have q95 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q94 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q103 := (Cash.Proof.hmul _ _ _ _ _ q95
                                           (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 19⟩) rfl) q102 :); have q134 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q103 q125 (Cash.Proof.both _ _ _ _ _ _ _ q130 q132 q133) :);
                                           have q143 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q77 q134 (Cash.Proof.right0 _ _ _ _ _ q141 q142) :);
                                           have q144 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q39 q143 (@Cash.Proof.both ℝ _ _ _ _ q122 _ _ _ (@Cash.Proof.both ℝ _ q31 _ q21 q139 _ _ _ q18
                                           (@Cash.Proof.cLeaf ℝ _ q34 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.both ℝ _ q36 q32 q112 q20 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q7 _ _ rfl)
                                           (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q144 :)
                                         exact Classical.byContradiction q145))
    have a := (abs_le.mp (abs_exp_sub_one_sub_id_le (sm.trans (by
      field_simp
      exact (by linarith : 3 ≤ b).trans (le_self_pow₀ (by linarith) (by decide)))))).2
    have c := a.trans (sq_le_sq.mpr (sm.trans (le_abs_self _)))
    have e := c.trans (show (3/b^4)^2 ≤ (b^5)⁻¹ * (1/(2*b)) by field_simp; (set_option backward.isDefEq.respectTransparency false in
                                                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                                            have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                            let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                            have q5 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 3)
                                                                            have q6 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨9, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                            have q7 := Cash.Proof.mLeaf _ _ _ (⟨9, 0, 0⟩) (⟨2, 0, 0⟩) (⟨18, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                            have q8 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q5 q6) (@Cash.Proof.normNat ℝ q4 2) q7
                                                                            have q9 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 b)
                                                                            have q10 := Cash.Proof.preB b _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                                            have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                                                            let q12 := Cash.Proof.pre b 2 Cash.Proof.eps
                                                                            have q13 := @Cash.Proof.cLeaf ℝ q4 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have q14 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q9 q11) q13
                                                                            have q15 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨18, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                                                                            have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                            let q18 := Cash.Proof.pre b 1 Cash.Proof.eps
                                                                            have q19 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18)
                                                                            have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q17 q19
                                                                            have q21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 bp
                                                                            let q23 := 2 * b
                                                                            let q24 := q23⁻¹
                                                                            have q26 := fun (q22 : 0 < q24) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q24 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q24)
                                                                              (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q22
                                                                            have q28 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q18) rfl
                                                                            have q29 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 b) q28
                                                                            have q30 := @Cash.Proof.cLeaf ℝ q4 q18 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                            let q31 := Cash.Proof.leaf ⟨0, 2, 0⟩ q18
                                                                            have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (Cash.Proof.normNeg _ _ _ q29 q30) (@Cash.Proof.azl ℝ q4 q31)
                                                                            have q34 := fun (q27 : q23 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 q27
                                                                            have q35 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q23))
                                                                            have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q18) rfl
                                                                            have q38 := Cash.Proof.hmul _ _ _ _ _ q21 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q37
                                                                            have q39 := @Cash.Proof.cLeaf ℝ q4 q18 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have q41 := fun (q36 : Cash.Proof.Holds Cash.Proof.Kind.ge q31) => have q40 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q36 q38 q39 :); (Cash.Proof.hfalse q40 :)
                                                                            have q42 := Or.resolve_right (Or.imp q26 q34 (And.left q35)) q41
                                                                            let q43 := Cash.Proof.pre q24 1 Cash.Proof.eps
                                                                            have q44 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q43)
                                                                            have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
                                                                            let q46 := Cash.Proof.pre b 1 q43
                                                                            have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨144, 0, 0⟩) (⟨144, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q46) (@Eq.refl Bool true)
                                                                            have q48 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q21 q42 q45) (@Cash.Proof.hpos ℝ q4 (⟨144, 0, 0⟩) rfl) q47
                                                                            have q51 := fun (q49 : q23 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q32 q49
                                                                            have q53 := @Cash.Proof.cLeaf ℝ q4 q46 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                            have q54 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q44 rfl
                                                                            have q55 := @Cash.Proof.normMul ℝ _ q23 q24 (Cash.Proof.leaf ⟨2, 0, 0⟩ q18) (Cash.Proof.leaf ⟨1, 0, 0⟩ q43) (Cash.Proof.leaf ⟨2, 0, 0⟩ q46) q29
                                                                              (@Cash.Proof.normAtom ℝ q4 q24) q54
                                                                            have q56 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q46)
                                                                            have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q55 q53) q56
                                                                            have q59 := fun (q52 : q23 * q24 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q57 q52
                                                                            have q62 := fun (q60 : Cash.Proof.Holds Cash.Proof.Kind.eq q31) => have q61 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q60 q38 q39 :); (Cash.Proof.hfalse q61 :)
                                                                            have q63 := Or.resolve_left (Or.imp q51 q59 (And.right (And.right q35))) q62
                                                                            have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8⟩) (⟨1, 0, 8⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                            have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 8⟩) (⟨0, 2, 8⟩) (@Cash.Proof.epsR ℝ q4 q46) rfl
                                                                            let q66 := Cash.Proof.leaf ⟨0, 2, 8⟩ q46
                                                                            have q67 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 8⟩ Cash.Proof.eps) q66
                                                                            have q68 := Cash.Proof.heqMul _ _ _ q63 (Cash.Proof.mulL _ _ _ _ _ _ q64 q65 q67)
                                                                            have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 8⟩) (⟨2, 0, 8⟩) (@Cash.Proof.epsR ℝ q4 q46) rfl
                                                                            let q70 := Cash.Proof.leaf ⟨2, 0, 8⟩ q46
                                                                            have q71 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q46) (Cash.Proof.leaf ⟨2, 0, 8⟩ Cash.Proof.eps) q70
                                                                              (Cash.Proof.hmul _ _ _ _ _ q21 q42 q45) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 8⟩) rfl) q69
                                                                            have q72 := @Cash.Proof.cLeaf ℝ q4 q46 (⟨2, 0, 8⟩) (⟨0, 2, 8⟩) rfl
                                                                            have q73 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 8⟩ Cash.Proof.eps)
                                                                            have q74 := @Cash.Proof.right1 ℝ _ (Cash.Proof.leaf ⟨1, 0, 8⟩ Cash.Proof.eps) q66 q70 Cash.Proof.z (Cash.Proof.leaf ⟨1, 0, 8⟩ Cash.Proof.eps) q72 q73
                                                                            have q75 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q71 q68 q74
                                                                            have q76 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                                            have q77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 10) q76
                                                                            have q78 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                                                            have q79 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q77 q78
                                                                            have q80 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q79 hb
                                                                            have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 8⟩) (⟨0, 10, 8⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                            have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8⟩) (⟨1, 0, 8⟩) (@Cash.Proof.epsR ℝ q4 q18) rfl
                                                                            have q83 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 10, 8⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 8⟩ q18)
                                                                            have q84 := Cash.Proof.hmul _ _ _ _ _ q80 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 8⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q81 q82 q83)
                                                                            have q85 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 8⟩) (⟨0, 10, 8⟩) (⟨0, 1, 0⟩) rfl
                                                                            have q86 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 8⟩ q18)
                                                                            have q87 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q75 q84 (Cash.Proof.right0 _ _ _ _ _ q85 q86)
                                                                            have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q18) rfl
                                                                            have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 8⟩) (⟨1, 0, 0⟩) (⟨1, 0, 8⟩) q10 rfl
                                                                            have q90 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q18) (Cash.Proof.leaf ⟨1, 0, 8⟩ q12)
                                                                            have q91 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q87 q21 (Cash.Proof.mulL _ _ _ _ _ _ q88 q89 q90)
                                                                            have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 8⟩) (⟨9, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q12) rfl
                                                                            have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9, 0, 0⟩) (⟨0, 9, 0⟩) (@Cash.Proof.epsR ℝ q4 q18) rfl
                                                                            let q94 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                                                            let q95 := Cash.Proof.leaf ⟨0, 9, 0⟩ q18
                                                                            have q96 := Cash.Proof.mulL _ _ _ _ _ _ q92 q93 (@Cash.Proof.aj ℝ q4 q94 q95)
                                                                            have q97 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q91 (@Cash.Proof.hpos ℝ q4 (⟨9, 0, 0⟩) rfl) q96
                                                                            have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨72, 0, 0⟩) (⟨72, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                            have q99 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨72, 0, 0⟩) (⟨0, 144, 0⟩) (@Cash.Proof.epsR ℝ q4 q46) rfl
                                                                            let q100 := Cash.Proof.leaf ⟨0, 144, 0⟩ q46
                                                                            have q101 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨72, 0, 0⟩ Cash.Proof.eps) q100
                                                                            have q102 := Cash.Proof.heqMul _ _ _ q63 (Cash.Proof.mulL _ _ _ _ _ _ q98 q99 q101)
                                                                            let q103 := Cash.Proof.node q94 q100
                                                                            have q104 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨72, 0, 0⟩ Cash.Proof.eps) q103
                                                                            have q105 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q94 q100) q104
                                                                            have q106 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨72, 0, 0⟩ Cash.Proof.eps) q103) q95
                                                                            have q107 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q97 q102 (Cash.Proof.left0 _ _ _ _ _ q105 q106)
                                                                            have q108 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨72, 0, 0⟩ Cash.Proof.eps) q94
                                                                            have q109 := @Cash.Proof.cLeaf ℝ q4 q46 (⟨144, 0, 0⟩) (⟨0, 144, 0⟩) rfl
                                                                            have q110 := @Cash.Proof.right1 ℝ _ q94 q100 (Cash.Proof.leaf ⟨144, 0, 0⟩ q46) Cash.Proof.z q94 q109 (@Cash.Proof.azr ℝ q4 q94)
                                                                            have q111 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨72, 0, 0⟩ Cash.Proof.eps) q94) q95
                                                                            have q112 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q110 q108) q111
                                                                            have q113 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q48 q107 q112
                                                                            have q114 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨9, 0, 0⟩) (⟨0, 90, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                            have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9, 0, 0⟩) (⟨9, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q18) rfl
                                                                            have q116 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 90, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨9, 0, 0⟩ q18)
                                                                            have q117 := Cash.Proof.hmul _ _ _ _ _ q80 (@Cash.Proof.hpos ℝ q4 (⟨9, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q114 q115 q116)
                                                                            have q118 := @Cash.Proof.cLeaf ℝ q4 q18 (⟨0, 9, 0⟩) (⟨9, 0, 0⟩) rfl
                                                                            have q119 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨72, 0, 0⟩) (⟨0, 90, 0⟩) (⟨0, 18, 0⟩) rfl
                                                                            have q120 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 18, 0⟩ Cash.Proof.eps) q94
                                                                            have q121 := @Cash.Proof.azr ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 18, 0⟩ Cash.Proof.eps) q94)
                                                                            have q122 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q119 q120) q118 q121
                                                                            have q123 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q113 q117 q122
                                                                            have q124 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨18, 0, 0⟩) (⟨0, 18, 0⟩) rfl
                                                                            have q125 := @Cash.Proof.cLeaf ℝ q4 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have q126 := Cash.Proof.both _ _ _ _ _ _ _ q124 q125 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                            have q128 := fun (q1 : ¬3 ^ 2 * 2 ≤ b ^ 2) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q8 q14 q15)
                                                                              (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q127 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q16 q123 q126 :); (Cash.Proof.hfalse q127 :)
                                                                            exact Classical.byContradiction q128))
    linarith only [e]
  exact (P.mono_on next).trans (by rw [FMeasure.eval_add,eval_const,FMeasure.eval_mul,z]; simp)

/-- Empirical approximation via the exponential potential. -/
theorem empirical [Finite I] (P : FProb J) (f : I → J → ℝ)
    {b : ℝ} (hb : 10 ≤ b) (u : ∀ i j, j ∈ P.supp → |f i j| ≤ b)
    (hc : log (Nat.card I) ≤ b) {n : ℕ} (hn : b^8 ≤ n) :
    ∃ x : Fin n → J, (∀ k, x k ∈ P.supp) ∧
      ∀ i, |(∑ k, f i (x k)) / n - P.eval (f i)| ≤ 1/b := by
  let := Fintype.ofFinite I
  have bp : 0 < b := by linarith
  have np : 0 < (n:ℝ) := (pow_pos bp _).trans_le hn
  let f' (p : I × Bool) (j : J) := if p.2 then f p.1 j else -f p.1 j
  have ub p j (m : j ∈ P.supp) : |f' p j| ≤ b := by
    unfold f'; split <;> simpa using u p.1 j m
  let g p j := (b^5)⁻¹ * (f' p j - P.eval (f' p) - 1/(2*b))
  have sh p : P.eval (fun j => exp (g p j)) ≤ 1 := by
    apply shift P (fun j => f' p j - P.eval (f' p)) _ hb
    · have l : -b ≤ P.eval (f' p) := by
        rw [← P.eval_const (-b)]
        exact P.mono_on (fun j m => (abs_le.mp (ub p j m)).1)
      have r : P.eval (f' p) ≤ b :=
        (P.mono_on (fun j m => (abs_le.mp (ub p j m)).2)).trans (P.eval_const _).le
      intro j m; (set_option backward.isDefEq.respectTransparency false in
                  let q2 := f' p j - P.eval (f' p)
                  let q3 := |q2|
                  have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                  let q7 := |q2|
                  let q8 := if p.2 = true then f p.1 j else -f p.1 j
                  let q9 := P.eval fun j => if p.2 = true then f p.1 j else -f p.1 j
                  let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
                  have q11 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q9) q11
                  let q13 := Cash.Proof.pre q8 1 Cash.Proof.eps
                  let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                  let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                  have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q8) q12 (@Cash.Proof.aj ℝ q6 q14 q15)
                  let q17 := Cash.Proof.pre q3 1 Cash.Proof.eps
                  have q18 := @Cash.Proof.cLeaf ℝ q6 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q18
                  let q20 := Cash.Proof.node q14 q15
                  let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
                  have q22 := Cash.Proof.normSub _ _ _ _ _ q16 q19 (@Cash.Proof.ajs ℝ q6 q20 q21)
                  have q24 := fun (q5 : q7 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q22 q5
                  have q26 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q27 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q28 := Cash.Proof.both _ _ _ _ _ _ _ q26 q27 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                  let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                  let q30 := Cash.Proof.node q29 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                  have q31 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q16 q28) q19 (@Cash.Proof.ajs ℝ q6 q30 q21)
                  have q33 := fun (q25 : q7 = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q31 q25
                  have q34 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q2))
                  let q36 := |q8|
                  let q37 := Cash.Proof.pre q36 1 Cash.Proof.eps
                  have q38 := @Cash.Proof.cLeaf ℝ q6 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q36) q38
                  let q40 := Cash.Proof.pre b 1 Cash.Proof.eps
                  let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                  have q42 := @Cash.Proof.ajs ℝ q6 q41 (Cash.Proof.leaf ⟨0, 1, 0⟩ q37)
                  have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 b) q39 q42
                  have q44 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q43 (ub p _ m)
                  have q45 := @And.right (0 ≤ |q8|) (q8 ≤ |q8| ∧ -q8 ≤ |q8| ∧ (|q8| = q8 ∨ |q8| = -q8)) (@Cash.Rules.abs_rule ℝ q6 q8)
                  have q46 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q36 q8 _ q29 _ (@Cash.Proof.normAtom ℝ q6 q36) (@Cash.Proof.normNeg ℝ _ q8 q14 q29 (@Cash.Proof.normAtom ℝ q6 q8) q26)
                    (@Cash.Proof.aj ℝ _ _ q29)) (And.left q45)
                  have q47 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q40) rfl
                  have q48 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 b) q47
                  have q49 := @Cash.Proof.cLeaf ℝ q6 q40 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                  have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (Cash.Proof.normNeg _ _ _ q48 q49) (@Cash.Proof.aj ℝ _ _ _)
                  have q53 := @Cash.Proof.cLeaf ℝ q6 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q54 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 b) q53
                  have q55 := @Cash.Proof.cLeaf ℝ q6 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q56 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q9) (Cash.Proof.normNeg _ _ _ q54 q55) (@Cash.Proof.ajs ℝ _ _ q41)
                  have q57 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q56 l
                  have q58 := Cash.Proof.left1 _ _ _ _ _ q11 (@Cash.Proof.azr ℝ q6 q41)
                  have q59 := Cash.Proof.right1 _ _ _ _ _ q58 (@Cash.Proof.aj ℝ q6 q14 q41)
                  have q60 := @Cash.Proof.aj ℝ q6 q21 (Cash.Proof.node q14 q41)
                  have q62 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q63 := @Cash.Proof.aLeaf ℝ q6 q40 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q64 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
                  let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
                  have q66 := Cash.Proof.left1 _ _ _ _ _ q18 (@Cash.Proof.azr ℝ q6 q65)
                  have q67 := @Cash.Proof.aj ℝ q6 q65 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
                  have q68 := Cash.Proof.both _ _ _ _ _ _ _ q66 (Cash.Proof.both _ _ _ _ _ _ _ q62 q63 q64) q67
                  have q73 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q36 _ q65 q14 _ (@Cash.Proof.normAtom ℝ q6 q36) (@Cash.Proof.normNeg ℝ _ _ q29 q14 (@Cash.Proof.normNeg ℝ _ q8 q14 q29
                    (@Cash.Proof.normAtom ℝ q6 q8) q26) q62) (@Cash.Proof.aj ℝ _ q65 q14)) (And.left (And.right q45))
                  have q75 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ b q9 q41 q15 _ (@Cash.Proof.normAtom ℝ q6 b) q12 (@Cash.Proof.aj ℝ _ q41 q15)) r
                  have q76 := Cash.Proof.left1 _ _ _ _ _ q27 (@Cash.Proof.azr ℝ q6 q41)
                  have q77 := Cash.Proof.right1 _ _ _ _ _ q76 (@Cash.Proof.aj ℝ q6 q29 q41)
                  have q78 := @Cash.Proof.aj ℝ q6 q21 (Cash.Proof.node q29 q41)
                  have q83 := fun (q1 : ¬q3 ≤ 2 * b) => have q51 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q50 (Cash.Proof.negLE _ _ _ q1) :); have q52 := (Cash.Proof.hadd _ _ _ _ _ q46 q51 (@Cash.Proof.both ℝ _ _ q29 _ _ _ _ _
                    (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q29 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q71 := (fun (q35 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q21 q20)) => have q61 := (Cash.Proof.hadd _ _ _ _ _ q57 q35
                    (Cash.Proof.right1 _ _ _ _ _ q59 q60) :); have q69 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q52 q61 q68 :); have q70 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q44 q69
                    (@Cash.Proof.both ℝ _ _ q41 q65 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q37 _ _ rfl) q53 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q70 :) :); have q74 := (Cash.Proof.hadd _ _ _ _ _ q73 q51
                    (@Cash.Proof.both ℝ _ q65 q14 _ _ _ _ _ (@Cash.Proof.aj ℝ _ q65 _) (@Cash.Proof.aj ℝ _ q14 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q82 := (fun (q72 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q21 q30)) =>
                    have q79 := (Cash.Proof.hadd _ _ _ _ _ q75 q72 (Cash.Proof.right1 _ _ _ _ _ q77 q78) :); have q80 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q74 q79 (@Cash.Proof.both ℝ _ _ _ q21 _ q65 _ _ q66
                    (@Cash.Proof.both ℝ _ q14 _ q29 q41 _ _ _ q26 q63 q64) q67) :); have q81 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q44 q80 (@Cash.Proof.both ℝ _ _ q41 q65 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q37 _ _ rfl) q53
                    (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q81 :) :); (Or.elim (Or.imp q24 q33 (And.right q34)) q71 q82 :)
                  exact Classical.byContradiction q83)
    · simp [FMeasure.eval_sub]
  obtain ⟨x,m,t⟩ := P.greedy g sh n
  refine ⟨x,m,fun i => ?_⟩
  have step p : (∑ k, f' p (x k)) / n - P.eval (f' p) ≤ 1/b := by
    let : Nonempty I := ⟨i⟩
    have cp : 0 < (Nat.card I : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have h : ∑ k, g p (x k) ≤ 2*b := by
      have w := (single_le_sum (f := fun p => exp (∑ k, g p (x k))) (fun _ _ => (exp_pos _).le)
        (mem_univ p)).trans t
      rw [Nat.card_prod,show Nat.card Bool = 2 by simp,Nat.cast_mul,Nat.cast_ofNat,
        ← le_log_iff_exp_le (by positivity),log_mul cp.ne' (by norm_num)] at w
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    unfold g at h
    rw [← Finset.mul_sum, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_univ,
      Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at h
    field_simp at h ⊢
    have : 4*b^7 ≤ n := le_trans (by
      rw [pow_succ' b 7]
      gcongr; linarith) hn
    linarith only [h,this]
  refine abs_le.mpr ⟨?_,step (i,true)⟩
  have l := step (i,false)
  simp [f',FMeasure.eval_neg,neg_div] at l
  rw [one_div]
  linarith

end FProb

namespace Scale
open Growth HMeasure
variable {D G : Scale} {I J : Obj} [Testable I] [Testable J]

set_option maxHeartbeats 4000000 in
/-- Empirical compression through d-moderate precision. -/
theorem empirical (h : D ≤ G) (hI : D.Mod (hlog (hcard I)))
    (P : HDist J) (f : I → J → G.R) (lf : Legal f)
    (hf : ∀ i j, D.Mod (f i j).val)
    (δ : G.R) (p : 0 < δ) (m : D.Mod δ.val⁻¹) :
    ∃ (K : Obj.{0}) (_ : D.Small K) (_ : G.Small K) (_ : HFinite K) (_ : Nonempty K)
      (x : K ⟶ᵢ J), ∀ i, |ravg (fun k => f i (x k)) - rexpect P (f i)| ≤ δ := by
  obtain ⟨a,u⟩ := (show Legal (fun z : I ×ᵢ J => f (ifst z) (isnd z)) by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (lf J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × ρ.1.2 × ρ.2)
                                                                           (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
                                                                           ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard
                                                                           (Type u_1)) Transfer.Prog.empty I) J) J_1) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2)
    (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2) (GermKit.U.standard (Type u_2))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) J) J_1) ‹Plot x›))).approxRes
  have hg := le_def.mp h
  have am z : D.Mod (a z) := by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := ieval a z
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 let q5 := Tropic.Step.one q4
                                 let q6 := R.val (f (ifst z) (isnd z))
                                 have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (v G) q5 (q2 - q6)) (@Iff.refl _) (u z)
                                 let q9 := Tropic.Step.two q4
                                 have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - q6) fun h => q6) }) 2 (q2 - q6) 7 rfl rfl
                                 have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - q6) fun h => q6) }) 3 q6 7 rfl rfl
                                 have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - q6) fun h => q6) }) 1 q2 7 rfl rfl
                                 have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.subRow q4 q2 q6)
                                 have q14 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                 have q25 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - q6) fun h => q6) }) 0 q5 7 rfl rfl
                                 have q28 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - q6) fun h => q6) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                 have q30 := fun (q1 : ¬Mod D q2) => have q20 := (fun (q15 : Tropic.Cmp q4 q9 q2 q6) => have q16 := (Tropic.Step.cmp_link _ _ _ _ q15 (Tropic.Step.cmp_z q4 (v D) q2 q5 q1) :);
                                   have q17 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) (hf (ifst z) (isnd z)) q16 (Tropic.Mag.rootMark q4 (v D)) :); have q18 := (Tropic.Mag.plus _ _ _ _ q17 _
                                   (@Tropic.Mag.weak q4 _ _ q9 q2 _ q12 q6 _ q11 q15 (Tropic.Step.cmp_z q4 (v D) q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                   (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) _ _ q12 q1 (Tropic.Step.cmp_z _ _ _ _ q7) _ q18 (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q19 :) :); have q23 := (fun (q8 : ¬Tropic.Cmp q4 q9 q2
                                   (q2 - q6)) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q20) (Tropic.Pack.spot (Nat.pow 7 2))
                                   (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q8) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q21) 0
                                   (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q4 (v D) q2 q5 q1) :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) (Tropic.Step.cmp_z q4 (v D) q2 q5 q1) :);
                                   have q26 := (Tropic.Mag.strong _ _ (v D) _ _ _ q10 _ _ q25 q7 q24 :); have q27 := (Tropic.Mag.plus _ _ _ _ q26 _ (@Tropic.Mag.weak q4 _ _ q9 q2 _ q12 _ _ q10 (Classical.byContradiction q23)
                                   (Tropic.Step.cmp_z q4 (v D) q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q12 q1 (Tropic.Step.cmp_z _ _ _ _ q7) _ q27 q28 :); (Tropic.Mag.finish _ _ q29 :)
                                 exact Classical.byContradiction q30)
  obtain ⟨c,cm,_,ac⟩ := Legal.exists_mod_bound (by exact fun I_1 => legal_ieval_const a I_1) am
  let b := max (max 10 c) (max (hlog (hcard I)) δ.val⁻¹)
  have bm : D.Mod b := by unfold b; (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                     let q3 := max 10 c
                                     let q4 := hlog (hnatCast (hcard I))
                                     let q5 := max q4 (R.val δ)⁻¹
                                     let q6 := max q3 q5
                                     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q9 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                     let q10 := Tropic.Step.one q9
                                     have q12 := fun (q7 : Tropic.Good q9 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                     let q14 := Tropic.Op.sub q9 q6 q3
                                     let q15 := Tropic.Op.sub q9 q3 10
                                     let q16 : (Tropic.Basis q9) := { base := 39, env := Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q10) (Tropic.fork q9 1 (fun h => q6) fun h => (R.val δ)⁻¹)) (Tropic.fork q9 4
                                                                        (Tropic.fork q9 3 (fun h => q14) fun h => 10) (Tropic.fork q9 5 (fun h => q15) fun h => q3))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Tropic.Op.sub q9 q5
                                       (R.val δ)⁻¹) (Tropic.fork q9 8 (fun h => q5) fun h => Tropic.Op.sub q9 q6 q5)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Tropic.Op.sub q9 q5 q4) fun h => q4) (Tropic.fork q9 12 (fun h =>
                                       Tropic.Op.sub q9 q3 c) fun h => c))) }
                                     have q17 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q16 4 10 39 rfl rfl) _ _ (Tropic.spot_intro q9 q16 0 q10 39 rfl rfl) _ _ (Tropic.Op.castRow q9 10)
                                     have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q16 5 q15 39 rfl rfl) _ _ (Tropic.spot_intro q9 q16 4 10 39 rfl rfl) _ _ (Tropic.spot_intro q9 q16 6 q3 39 rfl rfl) (Tropic.Op.subRow q9 q3 10)
                                     have q19 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzNeg _ _ _ q18)
                                     have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 q14 _ (@Tropic.spot_intro q9 q16 3 q14 39 rfl rfl) q3 _ (Tropic.spot_intro q9 q16 6 q3 39 rfl rfl) q6 _
                                       (@Tropic.spot_intro q9 q16 1 q6 39 rfl rfl) (@Tropic.Op.subRow q9 q6 q3))) _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 9 _ 39 rfl rfl) q5 _
                                       (@Tropic.spot_intro q9 q16 8 q5 39 rfl rfl) q6 _ (@Tropic.spot_intro q9 q16 1 q6 39 rfl rfl) (@Tropic.Op.subRow q9 q6 q5))
                                     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 7 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 2 _ 39 rfl rfl) q5 _ (@Tropic.spot_intro q9 q16 8 q5 39 rfl rfl)
                                       (@Tropic.Op.subRow q9 q5 _)) _ q20
                                     have q22 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q21)
                                     have q25 := fun (q23 : ¬Tropic.Good q9 true false q10) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q23)
                                     have q26 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q16 0 q10 39 rfl rfl) (Classical.byContradiction q25)
                                     have q27 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 0)) q26 10
                                     have q28 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q9 q16 5 q15 39 rfl rfl) (Tropic.Op.maxX q9 10 c)
                                     have q29 := Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.spot (Nat.pow 39 5)) q28
                                     have q30 := Tropic.spot_intro q9 q16 2 ((R.val δ)⁻¹) 39 rfl rfl
                                     let q32 := Tropic.Step.two q9
                                     have q33 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rzPlus q9 q16 _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 10 _ 39 rfl rfl) q4 _ (@Tropic.spot_intro q9 q16 11 q4 39 rfl rfl) q5 _
                                       (@Tropic.spot_intro q9 q16 8 q5 39 rfl rfl) (@Tropic.Op.subRow q9 q5 q4)) _ q20)
                                     have q34 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q33) _ q29
                                     have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 q14 _ (Tropic.spot_intro q9 q16 3 q14 39 rfl rfl) q3 _
                                       (Tropic.spot_intro q9 q16 6 q3 39 rfl rfl) q6 _ (Tropic.spot_intro q9 q16 1 q6 39 rfl rfl) (@Tropic.Op.subRow q9 q6 q3)))
                                     have q38 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q37)
                                     have q46 := Tropic.Lin.rzPlus _ _ _ q17 _ (@Tropic.Lin.rzPlus q9 q16 _ (Tropic.Lin.rzNeg _ _ _ q18) _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 12 _ 39 rfl rfl) c _
                                       (Tropic.spot_intro q9 q16 13 c 39 rfl rfl) q3 _ (Tropic.spot_intro q9 q16 6 q3 39 rfl rfl) (@Tropic.Op.subRow q9 q3 c)))
                                     have q47 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q9 q16 0 q10 39 rfl rfl) (Classical.byContradiction q25)
                                     have q48 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 0)) q47 10
                                     have q49 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q46) _ q48
                                     have q80 := Tropic.spot_intro q9 q16 9 (Tropic.Op.sub q9 q6 q5) 39 rfl rfl
                                     have q101 := Tropic.checked q9 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 39 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3))))))) 39 rfl rfl
                                     have q103 := fun (q1 : ¬Mod D q6) => have q41 := (fun (q39 : Tropic.Cmp q9 q32 q6 q10) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q9 q16 _ _ q10 _ (Tropic.spot_intro q9 q16 0 q10 39 rfl rfl) q6 _
                                       (Tropic.spot_intro q9 q16 1 q6 39 rfl rfl) q1 q12 _ (@Tropic.Mag.weak q9 q16 _ q32 q6 _ (Tropic.spot_intro q9 q16 1 q6 39 rfl rfl) q10 _ (Tropic.spot_intro q9 q16 0 q10 39 rfl rfl) q39
                                       (@Tropic.Step.cmp_z q9 _ q6 q10 q1) (@Tropic.Mag.twoMark q9 _)) (@Tropic.checked q9 q16 _ 39 rfl rfl)) :); have q42 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                       (Tropic.spot_intro q9 q16 0 q10 39 rfl rfl) q41 :); have q43 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 0)) q42 10 :); have q65 := (fun (q44 : Tropic.Cmp q9 q32 q6 q15) =>
                                       have q51 := (Tropic.Step.cmp_link _ _ _ _ q44 (Tropic.Step.cmp_z q9 (v D) q6 q10 q1) :); have q52 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q9 10 c q51) :);
                                       have q53 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q9 q16 12 _ 39 rfl rfl) q52 :); have q58 := (fun (q55 : Tropic.Good q9 true true q15) => have q56 := (Tropic.Step.sign_zero _ _
                                       (Tropic.Op.maxX q9 10 c) q55 :); (Tropic.Step.cmp_link _ _ _ _ q44 (Tropic.Step.cmp_z q9 (v D) q6 q10 q1) q56 :) :); have q60 := (fun (q45 : ¬Tropic.Cmp q9 q32 q15 c) =>
                                       have q50 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q16 13 c 39 rfl rfl) q45 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))) q50
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))) q53 :); (Tropic.Lin.finish q9 q16 true q15 true (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.spot_intro q9 q16 5 q15 39 rfl rfl) (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 0)) 10)))
                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))))
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))))) (Tropic.Pack.times (Tropic.Pack.spot
                                       (Nat.pow 39 0)) 10)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q54) 0
                                       (@Tropic.checked q9 q16 _ 39 rfl rfl) q58 :) :); have q61 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) q51 :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _
                                       (Tropic.spot_intro q9 q16 13 c 39 rfl rfl) _ _ (Tropic.spot_intro q9 q16 0 q10 39 rfl rfl) cm q61 (Tropic.Mag.rootMark q9 (v D)) :); have q63 := (Tropic.Mag.plus _ _ _ _ q62 _
                                       (@Tropic.Mag.plus q9 q16 _ _ (@Tropic.Mag.weak q9 q16 _ q32 q6 _ (Tropic.spot_intro q9 q16 1 q6 39 rfl rfl) q15 _ (Tropic.spot_intro q9 q16 5 q15 39 rfl rfl) q44 (Tropic.Step.cmp_z q9 (v D) q6 q10 q1)
                                       (@Tropic.Mag.twoMark q9 _)) _ (@Tropic.Mag.weak q9 q16 _ q32 q15 _ (Tropic.spot_intro q9 q16 5 q15 39 rfl rfl) c _ (Tropic.spot_intro q9 q16 13 c 39 rfl rfl) (Classical.byContradiction q60) q51
                                       (@Tropic.Mag.twoMark q9 _))) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q16 0 q10 39 rfl rfl) _ _ (Tropic.spot_intro q9 q16 1 q6 39 rfl rfl) q1 q12 _ q63
                                       (@Tropic.checked q9 q16 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :) :); have q66 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q16 5 q15 39 rfl rfl) q65 :); have q71 := (fun
                                       (q36 : ¬Tropic.Cmp q9 q32 q6 q14) => have q67 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q16 3 q14 39 rfl rfl) q36 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                       (Nat.pow 39 5)) q66 (Tropic.Pack.spot (Nat.pow 39 3)) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q38 _ q43) _ q68 :); (Tropic.Lin.finish q9 q16 false q6 false
                                       (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.spot_intro q9 q16 1 q6 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                       (Nat.pow 39 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 0)) 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5))
                                       (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot
                                       (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 0)) 10)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot
                                       (Nat.pow 39 3)))) q69 0 (@Tropic.checked q9 q16 _ 39 rfl rfl) (Tropic.Step.cmp_z q9 (v D) q6 q10 q1) :) :); have q72 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71)
                                       (Tropic.Step.cmp_z q9 (v D) q6 q10 q1) :); have q77 := (fun (q35 : Tropic.Promo q9 true q14 q4) => have q73 := (Tropic.Step.cmp_link _ q32 _ _ (Tropic.Step.promo_cmp _ _ _ _ q35) q72 :);
                                       have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q16 11 q4 39 rfl rfl) _ _ (Tropic.spot_intro q9 q16 0 q10 39 rfl rfl) hI q73 (Tropic.Mag.rootMark q9 (v D)) :);
                                       have q75 := (Tropic.Mag.plus _ _ _ _ q74 _ (@Tropic.Mag.plus q9 q16 _ _ (@Tropic.Mag.weak q9 q16 _ q32 q6 _ (Tropic.spot_intro q9 q16 1 q6 39 rfl rfl) q14 _ (Tropic.spot_intro q9 q16 3 q14 39 rfl rfl)
                                       (Classical.byContradiction q71) (Tropic.Step.cmp_z q9 (v D) q6 q10 q1) (@Tropic.Mag.twoMark q9 _)) _ (@Tropic.Mag.weak q9 q16 _ q32 q14 _ (Tropic.spot_intro q9 q16 3 q14 39 rfl rfl) q4 _
                                       (Tropic.spot_intro q9 q16 11 q4 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q35) q72 (@Tropic.Mag.twoMark q9 _))) :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                       (Tropic.spot_intro q9 q16 0 q10 39 rfl rfl) _ _ (Tropic.spot_intro q9 q16 1 q6 39 rfl rfl) q1 q12 _ q75 (@Tropic.checked q9 q16 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :) :);
                                       have q78 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q16 11 q4 39 rfl rfl) q77 :); have q81 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q9 q3 q5 q72) :); have q87 := (fun
                                       (q84 : Tropic.Good q9 true true q14) => have q85 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX q9 q3 q5) q84 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) (Tropic.Step.cmp_z q9
                                       (v D) q6 q10 q1) q85 :) :); have q89 := (fun (q31 : ¬Tropic.Cmp q9 q32 q14 (Tropic.Op.sub q9 q5 q4)) => have q79 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                       (@Tropic.spot_intro q9 q16 10 _ 39 rfl rfl) q31 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))) q79 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9)))
                                       (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q80 q81) :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) q78 _ q82 :); (Tropic.Lin.finish q9 q16 true q14 true
                                       (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.spot_intro q9 q16 3 q14 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                       (Tropic.Pack.spot (Nat.pow 39 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 0)) 10))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5))
                                       (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.spot
                                       (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot
                                       (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 39 1))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 0)) 10) (Tropic.Pack.spot (Nat.pow 39 5)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))))
                                       (Tropic.Lin.plus _ _ _ _ _ q34 _ q83) 0 (@Tropic.checked q9 q16 _ 39 rfl rfl) q87 :) :); have q90 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q89) q72 :);
                                       have q91 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q9 q4 ((R.val δ)⁻¹) q90) :); have q92 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q9 q16 7 _ 39 rfl rfl) q91 :);
                                       have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) q92 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q80 q81) :);
                                       have q97 := (fun (q13 : ¬Tropic.Promo q9 true q14 (R.val δ)⁻¹) => have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))
                                       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q30 q13) _ q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q22 _ q29) _ q94 :); (Tropic.Lin.finish q9 q16 true q14 true (Tropic.Pack.spot
                                       (Nat.pow 39 3)) (@Tropic.spot_intro q9 _ 3 q14 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                       (Nat.pow 39 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 0)) 10))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot
                                       (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 2)))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 6)))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 39 1))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 0)) 10) (Tropic.Pack.spot (Nat.pow 39 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 39 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9)))))) q95 0 (@Tropic.checked q9 q16 _ 39 rfl rfl) q87 :) :);
                                       have q98 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q97) :); have q99 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q9 q16 0 q10 39 rfl rfl) m
                                       (Tropic.Step.cmp_link _ q32 _ _ q98 q72) (Tropic.Mag.rootMark q9 (v D)) :); have q100 := (Tropic.Mag.plus _ _ _ _ q99 _ (@Tropic.Mag.plus q9 q16 _ _ (@Tropic.Mag.weak q9 q16 _ q32 q6 _
                                       (Tropic.spot_intro q9 q16 1 q6 39 rfl rfl) q14 _ (Tropic.spot_intro q9 q16 3 q14 39 rfl rfl) (Classical.byContradiction q71) (Tropic.Step.cmp_z q9 (v D) q6 q10 q1) (@Tropic.Mag.twoMark q9 _)) _
                                       (@Tropic.Mag.weak q9 q16 _ q32 q14 _ (Tropic.spot_intro q9 q16 3 q14 39 rfl rfl) _ _ q30 q98 q72 (@Tropic.Mag.twoMark q9 _))) :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                       (Tropic.spot_intro q9 q16 0 q10 39 rfl rfl) _ _ (Tropic.spot_intro q9 q16 1 q6 39 rfl rfl) q1 q12 _ q100 q101 :); (Tropic.Mag.finish _ _ q102 :)
                                     exact Classical.byContradiction q103)
  have b10 : 10 ≤ b := le_trans (le_max_left ..) (le_max_left ..)
  have bl : hlog (hcard I) ≤ b := le_trans (le_max_left ..) (le_max_right ..)
  have d : 1 / b ≤ δ.val := by
    rw [one_div]
    exact (inv_le_of_inv_le₀ (by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                  have q4 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (R.val δ)
                                  have q5 := @Iff.mpr (0 < R.val δ) (¬Tropic.Good q3 true true (R.val δ)) q4 (@Iff.mp _ _ q4 (@Iff.mp _ _ (@RTrop.lt G _ δ) p))
                                  exact Classical.byContradiction (fun (q1 : ¬0 < R.val δ) => q1 q5))) (le_trans (le_max_right ..) (le_max_right ..)))
  have ab z : |a z| ≤ b := (ac z).trans ((le_max_right ..).trans (le_max_left ..))
  obtain ⟨n,l,r⟩ : ∃ n : ℕˢ, b^8 ≤ (n:ℝˢ) ∧ (n:ℝˢ) ≤ b^8 + 1 := by
    generalize b = x at b10 ⊢
    (suffices q0 : ∀ (x : ℝ), Nat.cast (nat_lit 10) ≤ x → ∃ (n : ℕ), x ^ OfNat.ofNat (nat_lit 8) ≤ Nat.cast n ∧ Nat.cast n ≤ x ^ OfNat.ofNat (nat_lit 8) + OfNat.ofNat (nat_lit 1) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
        have q14 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 8 x
        have q32 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 10 _ (fun i => Nat.cast 10) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 10)) :); have q30 := (fun
          (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6 :); have q29 := (fun
          (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), Nat.cast 10 ≤ q2 (q8.run i)) => have q25 := (fun (q10 : Obj.El (fixed ℕ)) (q11 : Reidx q8.stage) (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q11.stage q10 q12) =>
          have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q2 (q8.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q8) q11) :); have q16 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ (x ^ 8) _ (fun i => q2 (q8.run (q11.run i)) ^ 8) (@Transfer.Prog.models_empty q11.stage) (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q15) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q10 _ q12 (@Transfer.Prog.models_empty q11.stage) q13 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q10) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (hnatCast q10) _ (fun i => Nat.cast (q12 i)) q16 q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q10) _
          (fun i => Nat.cast (q12 i)) (@Transfer.Prog.models_empty q11.stage) q18 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (x ^ 8) 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q11.stage) (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q15)) (@Transfer.tr_std _ ℝ _)) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (x ^ 8 + 1) _ (fun i => q2 (q8.run (q11.run i)) ^ 8 + 1) q21 q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q23 :); (Transfer.tr_and _ _ _ _ q20 q24 :) :);
          have q26 := (@Transfer.tr_ex q8.stage (fixed ℕ) (fun i => ℕ) (fun n => x ^ 8 ≤ hnatCast n ∧ hnatCast n ≤ x ^ 8 + 1) (fun i n => q2 (q8.run i) ^ 8 ≤ Nat.cast n ∧ Nat.cast n ≤ q2 (q8.run i) ^ 8 + 1)
          (@Transfer.tr_std q8.stage Type ℕ) q25 :); have q28 := (Transfer.finish _ _ q26 (fun (q27 : ShelfModel.Sample) => q0 _ (q9 q27)) :); (Transfer.doneBase q8.stage _ q28 :) :); (Transfer.dischargeProof _ _ _ b10 _ q7 q29 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q30 :)
        exact Transfer.doneClose _ _ q32); clear x b10; intro x b10)
    exact ⟨_,Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity : 0 ≤ x^8)).le⟩
  have np : (0:ℝˢ) < n := by (set_option backward.isDefEq.respectTransparency false in
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q6 := b ^ 8
                              let q7 := Tropic.Op.sub q4 q6 (hnatCast n)
                              have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                              let q9 := Tropic.Step.one q4
                              let q10 := Tropic.Op.sub q4 10 b
                              let q11 : (Tropic.Basis q4) := { base := 27, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => hnatCast n) fun h => q6)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => 10)
                                fun h => q9) (Tropic.fork q4 5 (fun h => q10) fun h => b)) }
                              have q12 := Tropic.spot_intro q4 q11 1 (hnatCast n) 27 rfl rfl
                              have q14 := @Iff.mp _ (Tropic.Good q4 true true q7) (Tropic.Op.leSub q4 q6 (hnatCast n)) l
                              have q15 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q11 0 q7 27 rfl rfl) q14
                              have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 0 q7 27 rfl rfl) _ _ q12 _ _ (Tropic.spot_intro q4 q11 2 q6 27 rfl rfl) (Tropic.Op.subRow q4 q6 (hnatCast n))
                              have q21 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q4 q11 _ (@Tropic.Lin.rscale q4 q11 _ _ (@Tropic.spot_intro q4 q11 3 _ 27 rfl rfl) q9 _ (Tropic.spot_intro q4 q11 4 q9 27 rfl rfl) 1 10
                                (@Tropic.Op.castRow q4 10)) _ (@Tropic.Lin.radd q4 q11 q10 _ (@Tropic.spot_intro q4 q11 5 q10 27 rfl rfl) b _ (@Tropic.spot_intro q4 q11 6 b 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 3 _ 27 rfl rfl)
                                (@Tropic.Op.subRow q4 _ b)))
                              have q23 := @Iff.mp _ (Tropic.Good q4 true true q10) (Tropic.Op.leSub q4 10 b) b10
                              have q24 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q11 5 q10 27 rfl rfl) q23
                              have q27 := fun (q20 : ¬Tropic.Promo q4 true q9 b) => have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q11 6 b 27 rfl rfl) q20 :); have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 27 6))) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q24 :);
                                (Tropic.Lin.finish q4 q11 true q9 true (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.spot_intro q4 q11 4 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                   (Nat.pow 27 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 10))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))
                                   (Tropic.Lin.plus _ _ _ _ _ q21 _ q25) 9 (@Tropic.checked q4 q11 _ 27 rfl rfl) (Tropic.Step.pos_one q4) :)
                              have q28 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27)
                              have q31 := fun (q29 : Tropic.Good q4 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q29)
                              have q33 := fun (q19 : Tropic.Good q4 true true q6) => Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ q28 q31 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 b q6 7 rfl) (@Tropic.Step.sign_zero q4 q6
                                (@Tropic.Step.pow_even q4 b q6 4 rfl) q19))
                              have q35 := fun (q1 : @Not (@LT.lt (Obj.El (fixed ℝ)) _ 0 (hnatCast n))) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true (hnatCast n)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q2) :);
                                have q13 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q12 (Classical.byContradiction q5) :); have q16 := (Tropic.Lin.plus q4 q11 true q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) q13 (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 27 0))) q15 :); have q18 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q17) _ q16 :);
                                (Tropic.Lin.finish q4 q11 true q6 true (Tropic.Pack.spot (Nat.pow 27 2)) (@Tropic.spot_intro _ _ 2 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                                   (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 27 0))))) q18 0 (@Tropic.checked q4 q11 _ 27 rfl rfl) q33 :)
                              exact Classical.byContradiction q35)
  have ne : Nonempty (HFin n) := by (suffices q0 : ∀ (x34 : ℕ), (@LT.lt ℝ _ 0 (Nat.cast x34)) → Nonempty (Fin x34) from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q18 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                          have q16 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                          have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast
                                          (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q15 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2
                                          (q9.run i)))) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                                          have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q14 := (Transfer.finish _ _ (Transfer.tr_nonempty (HFin n) _ q12) (fun (q13 : ShelfModel.Sample) => q0 _ (q10 q13)) :);
                                          (Transfer.doneBase q9.stage _ q14 :) :); (Transfer.dischargeProof _ _ _ np _ q8 q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
                                        exact Transfer.doneClose _ _ q18); clear n l r np; intro n np); exact ⟨⟨0,by exact_mod_cast np⟩⟩
  have ks : D.Small (HFin n) := ⟨inferInstance,by rw [hcard_hFin]; (set_option backward.isDefEq.respectTransparency false in
                                                                    let q2 : (Hy ℝ) := hnatCast n
                                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                    let q6 := Tropic.Step.one q5
                                                                    have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                    have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                    let q10 := Tropic.Op.sub q5 10 b
                                                                    let q11 := Tropic.Op.sub q5 q2 (b ^ 8 + 1)
                                                                    let q12 : (Tropic.Basis q5) := { base := 37, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => b) fun h =>
                                                                                                       b ^ 8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => 10) fun h => q10) (Tropic.fork q5 6 (fun h => b ^ 8 + 1) fun h => q11)) }
                                                                    have q13 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q12 0 q6 37 rfl rfl)
                                                                    have q14 := Tropic.Mag.ofUnit _ _ (v D) _ (Tropic.Mag.negUnit _ _ _ q13)
                                                                    have q16 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.rscale q5 q12 _ _ (@Tropic.spot_intro q5 q12 4 _ 37 rfl rfl) q6 _
                                                                      (Tropic.spot_intro q5 q12 0 q6 37 rfl rfl) 1 10 (@Tropic.Op.castRow q5 10)) _ (@Tropic.Lin.radd q5 q12 q10 _ (@Tropic.spot_intro q5 q12 5 q10 37 rfl rfl) b _
                                                                      (Tropic.spot_intro q5 q12 2 b 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 4 _ 37 rfl rfl) (@Tropic.Op.subRow q5 _ b)))
                                                                    have q18 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 10 b) b10
                                                                    have q19 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q12 5 q10 37 rfl rfl) q18
                                                                    have q22 := fun (q15 : ¬Tropic.Promo q5 true q6 b) => have q17 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q12 2 b 37 rfl rfl) q15 :);
                                                                      have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))) q19 :);
                                                                      (Tropic.Lin.finish q5 q12 true q6 true (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.spot_intro q5 q12 0 q6 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 0)) 10))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q20) 9
                                                                         (@Tropic.checked q5 q12 _ 37 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                                    have q23 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q22)
                                                                    let q24 := Tropic.Step.two q5
                                                                    have q25 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 2 b 37 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q6 37 rfl rfl) bm (Tropic.Step.cmp_link _ q24 _ _ q23 q8)
                                                                      (Tropic.Mag.rootMark q5 (v D))
                                                                    have q26 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q14 7) _ (Tropic.Mag.times _ _ _ _ q25 8)
                                                                    have q28 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (Tropic.spot_intro q5 q12 3 (b ^ 8) 37 rfl rfl) q6 _
                                                                      (Tropic.spot_intro q5 q12 0 q6 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 6 _ 37 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q12 q11 _
                                                                      (@Tropic.spot_intro q5 q12 7 q11 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 6 _ 37 rfl rfl) q2 _ (Tropic.spot_intro q5 q12 1 q2 37 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
                                                                    have q32 := fun (q30 : Tropic.Good q5 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) np
                                                                      (Tropic.Step.of_zero q5 q2 true q30)
                                                                    have q39 := @Iff.mp _ (Tropic.Good q5 true true q11) (Tropic.Op.leSub q5 q2 (b ^ 8 + 1)) r
                                                                    have q40 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q12 7 q11 37 rfl rfl) q39
                                                                    have q46 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) 7) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                                      (Nat.pow 37 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) 8)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 2)) 8)
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 37 1))))))) 37 rfl rfl
                                                                    have q48 := fun (q1 : ¬Mod D q2) => have q35 := (fun (q29 : Tropic.Cmp q5 q24 q2 q6) => have q33 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                      (Tropic.spot_intro q5 q12 1 q2 37 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q6 37 rfl rfl) q29 q32 (Tropic.Mag.twoMark q5 (v D)) :);
                                                                      have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 37 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q2 37 rfl rfl) q1 q8 _ q33
                                                                      (@Tropic.checked q5 q12 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q34 :) :); have q36 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                      (Tropic.spot_intro q5 q12 0 q6 37 rfl rfl) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) q36 :);
                                                                      have q43 := (fun (q27 : ¬Tropic.Cmp q5 q24 q2 (b ^ 8)) => have q38 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 3 (b ^ 8) 37 rfl rfl) q27 :);
                                                                      have q41 := (Tropic.Lin.plus q5 q12 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7))) q40 :);
                                                                      (Tropic.Lin.finish q5 q12 true q2 true (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.spot_intro q5 q12 1 q2 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 37 7))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q41) 0 (@Tropic.checked q5 q12 _ 37 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) np) :) :);
                                                                      have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q2 37 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 (b ^ 8) 37 rfl rfl)
                                                                      (Classical.byContradiction q43) q32 (Tropic.Mag.twoMark q5 (v D)) :); have q45 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q12 _ _ (@Tropic.Mag.ofPow q5 q12 b _
                                                                      (Tropic.spot_intro q5 q12 2 b 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 3 _ 37 rfl rfl) 8 rfl (Tropic.Step.cmp_link _ q24 _ _ q23 q8))) _ q44 :);
                                                                      have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 37 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q2 37 rfl rfl) q1 q8 _
                                                                      (Tropic.Mag.plus _ _ _ _ q26 _ q45) q46 :); (Tropic.Mag.finish _ _ q47 :)
                                                                    exact Classical.byContradiction q48)⟩
  have ks' : G.Small (HFin n) := ⟨inferInstance, (D.small_mod _).mono h⟩
  obtain ⟨x,k⟩ : ∃ x : HFin n ⟶ᵢ J, ∀ i,
      |hexpect (HDist.unif (HFin n)) (fun k => a (ipair i (x k)))
        - hexpect P (fun j => a (ipair i j))| ≤ 1 / b := by
    have fi : HFinite I := Testable.finite
    generalize b = q at ab b10 bl l ⊢
    (suffices qqq0 : ∀ {I : Type u_1}, Finite I → ∀ {J : Type u_2} (a : Prod I J → Real) (q : Real), (∀ (z : Prod I J), @LE.le Real Real.instLE (@abs Real (@DistribLattice.toLattice Real
       (@instDistribLatticeOfLinearOrder Real Real.linearOrder)) Real.instAddGroup (a z)) q) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (nat_lit 10)) q → @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast
       (Nat.card I))) q → ∀ (n : Nat), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) q (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
       (@Nat.cast Real Real.instNatCast n) → ∀ (capture : Finite (Fin n)) (capture_1 : ∃ (i : Fin n), @Membership.mem (Fin n) (Finset (Fin n)) (@SetLike.instMembership (Finset (Fin n)) (Fin n) (@Finset.instSetLike (Fin n))) (@Finset.univ
       (Fin n) (@Fintype.ofFinite (Fin n) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
       Type) PUnit.unit (Fin n)) capture)))) i) (P : FProb J), ∃ (x : Fin n → J), ∀ (i : I), @LE.le Real Real.instLE (@abs Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)) Real.instAddGroup
       (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@FMeasure.eval (Fin n) (@FProb.toFMeasure (Fin n) (@FProb.uniform (Fin n) (@Finset.univ (Fin n) (@Fintype.ofFinite (Fin n) (HFinset.univ._proof_1 (@Subtype.mk
       (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin n)) capture)))) (HDist.uniform._proof_1
       (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun
       (ρ : PUnit.{1}) => Type) => Finset ρ.2) => ∃ (i : ρ.1.2), @Membership.mem ρ.1.2 (Finset ρ.1.2) (@SetLike.instMembership (Finset ρ.1.2) ρ.1.2 (@Finset.instSetLike ρ.1.2)) ρ.2 i) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
       Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin n)) (@Finset.univ (Fin n) (@Fintype.ofFinite (Fin n) (HFinset.univ._proof_1 (@Subtype.mk
       (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin n)) capture))))) capture_1)))) fun
       (k : Fin n) => a (@Prod.mk I J i (x k))) (@FMeasure.eval J (@FProb.toFMeasure J P) fun (j : J) => a (@Prod.mk I J i j)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real
       (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) from (by
        set_option backward.isDefEq.respectTransparency false in
        have qq55 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
        have qq73 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 8 q
        have qq89 := id (@HDist.unif._proof_1 _ (instHFiniteHFin n) ne)
        have qq102 := instHFiniteHFin n
        have qq146 := @HDist.measure._proof_1 (HFin n) (HDist.unif (HFin n))
        have qq147 := HDist.uniform._proof_2 _ (@HDist.unif._proof_1 _ (instHFiniteHFin n) ne)
        have qq217 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 q
        have qq253 := fun (qq1 : ShelfModel.Stage) => have qq251 := (fun (qq2 : ShelfModel.Sample → Type u_1) (qq3 : Rep qq1 I qq2) => have qq4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp qq1 _ _ _ _
          (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) :); have qq250 := (fun (qq5 : Reidx qq1) (qq6 : ∀ (i : ShelfModel.Sample), Finite (qq2 (qq5.run i))) =>
          have qq7 := (@Transfer.tr_std qq5.stage (Type (u_2 + 1)) (Type u_2) :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq5.run i))
          (@Transfer.Prog.models_empty qq5.stage) (Rep.reidx qq3 qq5) :); have qq249 := (fun (qq8 : ShelfModel.Sample → Type u_2) (qq9 : Rep qq5.stage J qq8) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
          (GermKit.U.standard (Type u_2)) _ J _ qq8 qq10 qq9 :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard
          (Type (max u_1 u_2))) _ (ProdObj I J) _ (fun i => qq2 (qq5.run i) × qq8 i) (@Transfer.Prog.models_empty qq5.stage) qq12 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _
          (fun i => ℝ) qq13 (@Transfer.tr_std qq5.stage Type ℝ) :); have qq15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq14 :); have qq247 := (fun (qq16 : Reidx qq5.stage) (qq17 : (i : ShelfModel.Sample) → qq2 (qq5.run
          (qq16.run i)) × qq8 (qq16.run i) → ℝ) (qq18 : Rep qq16.stage a qq17) => have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq5.run (qq16.run i)))
          (@Transfer.Prog.models_empty qq16.stage) (Rep.reidx (Rep.reidx qq3 qq5) qq16) :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => qq8 (qq16.run i)) qq21
          (Rep.reidx qq9 qq16) :); have qq23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq22 :); have qq245 := (fun (qq19 : ShelfModel.Sample → ℝ) (qq20 : Rep qq16.stage q qq19) => have qq51 := (fun (qq24 : Obj.El
          (ProdObj I J)) (qq25 : Reidx qq16.stage) (qq26 : (i : ShelfModel.Sample) → qq2 (qq5.run (qq16.run (qq25.run i))) × qq8 (qq16.run (qq25.run i))) (qq27 : Rep qq25.stage qq24 qq26) =>
          have qq28 := (@internal_abs ℝ Real.linearOrder Real.instAddGroup (ieval a qq24) :); have qq36 := (fun (qq29 : ShelfModel.Stage) => have qq34 := (fun (qq30 : ShelfModel.Sample → ℝ) (qq31 : Rep qq29 (ieval a qq24) qq30) =>
          have qq32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval a qq24) _ qq30 (@Transfer.Prog.models_empty qq29) qq31 :); have qq33 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ (fixed ℝ) _ qq32
          (@Transfer.tr_std qq29 Type ℝ) :); (Transfer.doneBase qq29 _ qq33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq29 Type ℝ) qq34 :) :); have qq37 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq5) qq16) qq25 :);
          have qq38 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq5.run (qq16.run (qq25.run i)))) (@Transfer.Prog.models_empty qq25.stage) qq37 :);
          have qq39 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => qq8 (qq16.run (qq25.run i))) qq38 (Rep.reidx (Rep.reidx qq9 qq16) qq25) :); have qq40 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 × ρ.2) _ _ qq39 :); have qq41 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard (Type (max u_1 u_2))) _ (ProdObj I J) _ (fun i => qq2 (qq5.run (qq16.run (qq25.run i))) × qq8
          (qq16.run (qq25.run i))) (@Transfer.Prog.models_empty qq25.stage) qq40 :); have qq42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) qq41
          (@Transfer.tr_std qq25.stage Type ℝ) :); have qq43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (ProdObj I J) (fixed ℝ)) _ a _ (fun i => qq17 (qq25.run i)) qq42 (@Rep.reidx _ _ _ a qq17 qq18 qq25) :);
          have qq44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (ProdObj I J) _ qq24 _ qq26 qq43 qq27 :); have qq45 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (ProdObj I J) (fixed ℝ) a qq24) _ qq44 :);
          have qq46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval a qq24) _ (fun i => qq17 (qq25.run i) (qq26 i)) (@Transfer.Prog.models_empty qq25.stage) qq45 :); have qq47 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ qq36) _ qq46 :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (|ieval a qq24|) _ (fun i => |qq17 (qq25.run i) (qq26 i)|) (@Transfer.Prog.models_empty qq25.stage)
          (Transfer.rep_rewrite _ _ _ qq28 _ _ qq47) :); have qq49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q _ (fun i => qq19 (qq25.run i)) qq48 (Rep.reidx qq20 qq25) :); (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ qq49 :) :); have qq52 := (@Transfer.tr_all qq16.stage (ProdObj I J) (fun i => qq2 (qq5.run (qq16.run i)) × qq8 (qq16.run i)) (fun z => |ieval a z| ≤ q) (fun i z => |qq17 i z| ≤ qq19 i) qq23 qq51 :);
          have qq244 := (fun (qq53 : Reidx qq16.stage) (qq54 : ∀ (i : ShelfModel.Sample) (z : qq2 (qq5.run (qq16.run (qq53.run i))) × qq8 (qq16.run (qq53.run i))), |qq17 (qq53.run i) z| ≤ qq19 (qq53.run i)) =>
          have qq56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 10 _ (fun i => Nat.cast 10) (@Transfer.Prog.models_empty qq53.stage) (@Transfer.tr_std qq53.stage ℝ (Nat.cast 10)) :); have qq57 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ q _ (fun i => qq19 (qq53.run i)) qq56 (Rep.reidx qq20 qq53) :); have qq58 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq57 :); have qq243 := (fun (qq59 : Reidx qq53.stage)
          (qq60 : ∀ (i : ShelfModel.Sample), Nat.cast 10 ≤ qq19 (qq53.run (qq59.run i))) => have qq61 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
          (@Transfer.Prog.models_empty qq59.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx qq3 qq5) qq16) qq53) qq59)) :); have qq62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i =>
          Nat.card (qq2 (qq5.run (qq16.run (qq53.run (qq59.run i)))))) (@Transfer.Prog.models_empty qq59.stage) qq61 :); have qq63 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ qq62 :);
          have qq64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard I)) _ (fun i => Nat.cast (Nat.card (qq2 (qq5.run (qq16.run (qq53.run (qq59.run i))))))) (@Transfer.Prog.models_empty qq59.stage) qq63 :);
          have qq65 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast (hcard I))) _ qq64 :); have qq66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog (hnatCast (hcard I))) _ (fun i => Real.log (Nat.cast (Nat.card
          (qq2 (qq5.run (qq16.run (qq53.run (qq59.run i)))))))) (@Transfer.Prog.models_empty qq59.stage) qq65 :); have qq67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q _ (fun i => qq19 (qq53.run (qq59.run i))) qq66 (Rep.reidx
          (Rep.reidx qq20 qq53) qq59) :); have qq68 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq67 :); have qq110 := (Rep.reidx (Rep.reidx (Rep.reidx qq9 qq16) qq53) qq59 :); have qq242 := (fun (qq69 : Reidx qq59.stage)
          (qq70 : ∀ (i : ShelfModel.Sample), Real.log (Nat.cast (Nat.card (qq2 (qq5.run (qq16.run (qq53.run (qq59.run (qq69.run i)))))))) ≤ qq19 (qq53.run (qq59.run (qq69.run i)))) => have qq74 := (Rep.reidx (Rep.reidx
          (Rep.reidx qq20 qq53) qq59) qq69 :); have qq75 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q _ (fun i => qq19 (qq53.run (qq59.run (qq69.run i)))) (@Transfer.Prog.models_empty qq69.stage) qq74 :);
          have qq76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q ^ 8) _ (fun i => qq19 (qq53.run (qq59.run (qq69.run i))) ^ 8) (@Transfer.Prog.models_empty qq69.stage) (Transfer.Prog.rep_read _ _ _ _ _ qq73 _ qq75) :);
          have qq240 := (fun (qq71 : ShelfModel.Sample → ℕ) (qq72 : Rep qq69.stage n qq71) => have qq77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ qq71 (@Transfer.Prog.models_empty qq69.stage) qq72 :);
          have qq78 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ qq77 :); have qq79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (qq71 i)) qq76 qq78 :);
          have qq80 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq79 :); have qq239 := (fun (qq81 : Reidx qq69.stage) (qq82 : ∀ (i : ShelfModel.Sample), qq19 (qq53.run (qq59.run (qq69.run (qq81.run i)))) ^ 8 ≤ Nat.cast (qq71
          (qq81.run i))) => have qq83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => qq71 (qq81.run i)) (@Transfer.Prog.models_empty qq81.stage) (Rep.reidx qq72 qq81) :); have qq84 := (Transfer.Prog.rep_readType _
          (fun ρ => Fin ρ.2) _ _ qq83 :); have qq85 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (qq71 (qq81.run i))) (@Transfer.Prog.models_empty qq81.stage) qq84 :);
          have qq86 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ qq85 :); have qq127 := (Rep.reidx (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx
          (Rep.reidx qq3 qq5) qq16) qq53) qq59) qq69) qq81 :); have qq170 := (Rep.reidx (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a qq17 qq18 qq53) qq59) qq69) qq81 :); have qq237 := (fun (qq87 : Reidx qq81.stage)
          (qq88 : ∀ (i : ShelfModel.Sample), Finite (Fin (qq71 (qq81.run (qq87.run i))))) => have qq106 := (fun (qq90 : Obj.El (HFin n)) (qq91 : Reidx qq87.stage) (qq92 : (i : ShelfModel.Sample) → Fin (qq71 (qq81.run (qq87.run
          (qq91.run i))))) (qq93 : Rep qq91.stage qq90 qq92) => have qq94 := (Rep.reidx (Rep.reidx (Rep.reidx qq72 qq81) qq87) qq91 :); have qq95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => qq71 (qq81.run
          (qq87.run (qq91.run i)))) (@Transfer.Prog.models_empty qq91.stage) qq94 :); have qq96 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq95 :); have qq97 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (qq71 (qq81.run (qq87.run (qq91.run i))))) (@Transfer.Prog.models_empty qq91.stage) qq96 :); have qq99 := (fun (qq98 : ShelfModel.Sample) => qq88 (qq91.run qq98) :);
          have qq100 := (@Transfer.Prog.models_assumeProof qq91.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin n)) (instHFiniteHFin n)
          (fun i => ⟨PUnit.unit, Fin (qq71 (qq81.run (qq87.run (qq91.run i))))⟩) qq99 qq97 :); have qq101 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ (instHFiniteHFin n)) _ qq100 :);
          have qq103 := (@Transfer.Prog.models_push qq91.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset (HFin n)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin n))
          (HFinset.univ (HFin n)) (fun i => ⟨PUnit.unit, Fin (qq71 (qq81.run (qq87.run (qq91.run i))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (Fin (qq71 (qq81.run (qq87.run (qq91.run i))))) (Fintype.ofFinite (Fin (qq71 (qq81.run
          (qq87.run (qq91.run i))))))) qq97 qq101 :); have qq104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (HFin n) _ qq90 _ qq92 qq103 qq93 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ qq104 :) :);
          have qq107 := (@Transfer.tr_ex qq87.stage (HFin n) (fun i => Fin (qq71 (qq81.run (qq87.run i)))) (fun i => i ∈ HFinset.univ (HFin n)) (fun (i : ShelfModel.Sample) => fun (x109 : Fin (qq71 (qq81.run (qq87.run i)))) =>
          @Membership.mem (Fin (qq71 (qq81.run (qq87.run i)))) (Finset (Fin (qq71 (qq81.run (qq87.run i))))) _ (@Finset.univ (Fin (qq71 (qq81.run (qq87.run i)))) (Fintype.ofFinite (Fin (qq71 (qq81.run (qq87.run i)))))) x109)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ n _ (Rep.reidx qq72 qq81) qq87))) qq106 :); have qq111 := (Rep.reidx (Rep.reidx
          (Rep.reidx qq110 qq69) qq81) qq87 :); have qq236 := (fun (qq108 : Reidx qq87.stage) (qq109 : ∀ (i : ShelfModel.Sample), @Exists (Fin (qq71 (qq81.run (qq87.run (qq108.run i))))) (fun (x111 : Fin (qq71 (qq81.run (qq87.run
          (qq108.run i))))) => @Membership.mem (Fin (qq71 (qq81.run (qq87.run (qq108.run i))))) (Finset (Fin (qq71 (qq81.run (qq87.run (qq108.run i)))))) _ (@Finset.univ (Fin (qq71 (qq81.run (qq87.run (qq108.run i))))) (Fintype.ofFinite
          (Fin (qq71 (qq81.run (qq87.run (qq108.run i))))))) x111)) => have qq112 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => qq8 (qq16.run (qq53.run (qq59.run (qq69.run (qq81.run
          (qq87.run (qq108.run i)))))))) (@Transfer.Prog.models_empty qq108.stage) (Rep.reidx qq111 qq108) :); have qq113 := (Transfer.Prog.rep_readType _ (fun ρ => FProb ρ.2) _ _ qq112 :); have qq117 := (Rep.reidx (Rep.reidx
          (Rep.reidx qq72 qq81) qq87) qq108 :); have qq235 := (fun (qq114 : Reidx qq108.stage) (qq115 : (i : ShelfModel.Sample) → FProb (qq8 (qq16.run (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run i))))))))))
          (qq116 : Rep qq114.stage P qq115) => have qq118 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => qq71 (qq81.run (qq87.run (qq108.run (qq114.run i))))) (@Transfer.Prog.models_empty qq114.stage)
          (Rep.reidx qq117 qq114) :); have qq119 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq118 :); have qq120 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (qq71
          (qq81.run (qq87.run (qq108.run (qq114.run i)))))) (@Transfer.Prog.models_empty qq114.stage) qq119 :); have qq121 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => qq8 (qq16.run
          (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run i))))))))) qq120 (@Rep.reidx _ _ _ J _ (Rep.reidx qq111 qq108) qq114) :); have qq122 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq121 :);
          have qq128 := (Rep.reidx (Rep.reidx (Rep.reidx qq127 qq87) qq108) qq114 :); have qq171 := (Rep.reidx (Rep.reidx (Rep.reidx qq170 qq87) qq108) qq114 :); have qq219 := (Rep.reidx (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q _
          (@Rep.reidx _ _ _ q _ qq74 qq81) qq87) qq108) qq114 :); have qq225 := (fun (qq123 : Obj.El (Arr (HFin n) J)) (qq124 : Reidx qq114.stage) (qq125 : (i : ShelfModel.Sample) → Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run
          (qq124.run i)))))) → qq8 (qq16.run (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run i)))))))))) (qq126 : Rep qq124.stage qq123 qq125) => have qq223 := (fun (qq129 : Obj.El I)
          (qq130 : Reidx qq124.stage) (qq131 : (i : ShelfModel.Sample) → qq2 (qq5.run (qq16.run (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i))))))))))))
          (qq132 : Rep qq130.stage qq129 qq131) => have qq140 := (fun (qq133 : ShelfModel.Stage) => have qq138 := (fun (qq134 : ShelfModel.Sample → ℝ) (qq135 : Rep qq133 ((hexpect (HDist.unif (HFin n)) fun k => ieval a (ipair qq129
          (ieval qq123 k))) - hexpect P fun j => ieval a (ipair qq129 j)) qq134) => have qq136 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((hexpect (HDist.unif (HFin n)) fun k => ieval a (ipair qq129
          (ieval qq123 k))) - hexpect P fun j => ieval a (ipair qq129 j)) _ qq134 (@Transfer.Prog.models_empty qq133) qq135 :); have qq137 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ (fixed ℝ) _ qq136
          (@Transfer.tr_std qq133 Type ℝ) :); (Transfer.doneBase qq133 _ qq137 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq133 Type ℝ) qq138 :) :); have qq141 := (@instSubHy._proof_1 ℝ Real.instSub (hexpect (HDist.unif
          (HFin n)) fun k => ieval a (ipair qq129 (ieval qq123 k))) (hexpect P fun j => ieval a (ipair qq129 j)) :); have qq142 := (@eval._proof_1 (HFin n) (HDist.measure (HDist.unif (HFin n))) (opackOn (HFinset.pred (supp (HDist.measure
          (HDist.unif (HFin n))))) fun k => ieval a (ipair qq129 (ieval qq123 k))) :); have qq143 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run
          (qq130.run i))))))) (@Transfer.Prog.models_empty qq130.stage) (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n _ (Rep.reidx qq117 qq114) qq124) qq130) :); have qq144 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq143 :);
          have qq145 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i))))))))
          (@Transfer.Prog.models_empty qq130.stage) qq144 :); have qq149 := (fun (qq148 : ShelfModel.Sample) => qq109 (qq114.run (qq124.run (qq130.run qq148))) :); have qq152 := (fun (qq150 : ShelfModel.Sample) => qq88 (qq108.run (qq114.run
          (qq124.run (qq130.run qq150)))) :); have qq153 := (@Transfer.Prog.models_assumeProof qq130.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty (HFin n)) qq102 (fun i => ⟨PUnit.unit, Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))⟩) qq152 qq145 :);
          have qq154 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ (instHFiniteHFin n)) _ qq153 :); have qq155 := (@Transfer.Prog.models_push qq130.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset (HFin n))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin n)) (HFinset.univ (HFin n)) (fun i => ⟨PUnit.unit, Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run
          (qq130.run i)))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))) (Fintype.ofFinite (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run
          (qq124.run (qq130.run i)))))))))) qq145 qq154 :); have qq156 := (@Transfer.Prog.models_assumeProof qq130.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (∃ i, i ∈ HFinset.univ (HFin n))
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset (HFin n)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin n)) (HFinset.univ (HFin n)))
          (@HDist.unif._proof_1 _ (instHFiniteHFin n) ne) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run
          (qq130.run i)))))))⟩) (@Finset.univ (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))) (Fintype.ofFinite (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run
          (qq130.run i))))))))))) qq149 qq155 :); have qq157 := (@Transfer.Prog.models_push qq130.stage ((_ : PUnit.{1}) × Type) (fun ρ => FProb ρ.2) (HDist (HFin n)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty (HFin n)) (HDist.unif (HFin n)) (fun i => ⟨PUnit.unit, Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))⟩) (fun (i : ShelfModel.Sample) =>
          @FProb.uniform (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))) (@Finset.univ (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))) (Fintype.ofFinite (Fin (qq71
          (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ =>
          Finset ρ.2) (⟨PUnit.unit, Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))⟩) (@Finset.univ (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))) (Fintype.ofFinite
          (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i))))))))))) (qq109 (qq114.run (qq124.run (qq130.run i))))))) qq145 (Transfer.Prog.rep_read _ _ _ _ _ qq147 _ qq156) :);
          have qq158 := (@Transfer.Prog.models_push qq130.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure (HFin n)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin n))
          (HDist.measure (HDist.unif (HFin n))) (fun i => ⟨PUnit.unit, Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))⟩) (fun (i : ShelfModel.Sample) => @FProb.toFMeasure (Fin (qq71 (qq81.run (qq87.run
          (qq108.run (qq114.run (qq124.run (qq130.run i)))))))) (@FProb.uniform (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))) (@Finset.univ (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run
          (qq124.run (qq130.run i)))))))) (Fintype.ofFinite (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ =>
          ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))⟩) (@Finset.univ (Fin (qq71 (qq81.run (qq87.run (qq108.run
          (qq114.run (qq124.run (qq130.run i)))))))) (Fintype.ofFinite (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i))))))))))) (qq109 (qq114.run (qq124.run (qq130.run i)))))))) qq145
          (Transfer.Prog.rep_read _ _ _ _ _ qq146 _ qq157) :); have qq185 := (fun (qq159 : Obj.El (HFin n)) (qq160 : Reidx qq130.stage) (qq161 : (i : ShelfModel.Sample) → Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run
          (qq130.run (qq160.run i))))))))) (qq162 : Rep qq160.stage qq159 qq161) => have qq163 := (@ieval._proof_1 (ProdObj I J) (fixed ℝ) a (ipair qq129 (ieval qq123 qq159)) :); have qq164 := (Rep.reidx (@Rep.reidx _ _ _ J _
          (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (Rep.reidx qq111 qq108) qq114) qq124) qq130) qq160 :); have qq165 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq5.run
          (qq16.run (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run (qq160.run i))))))))))))) (@Transfer.Prog.models_empty qq160.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _
          (Rep.reidx qq128 qq124) qq130) qq160) :); have qq166 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => qq8 (qq16.run (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run
          (qq114.run (qq124.run (qq130.run (qq160.run i)))))))))))) qq165 qq164 :); have qq167 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq166 :); have qq168 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2))
          (GermKit.U.standard (Type (max u_1 u_2))) _ (ProdObj I J) _ (fun i => qq2 (qq5.run (qq16.run (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run (qq160.run i)))))))))))) × qq8 (qq16.run
          (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run (qq160.run i)))))))))))) (@Transfer.Prog.models_empty qq160.stage) qq167 :); have qq169 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) qq168 (@Transfer.tr_std qq160.stage Type ℝ) :); have qq172 := (Rep.reidx (Rep.reidx (Rep.reidx qq171 qq124) qq130) qq160 :); have qq173 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) (Arr (ProdObj I J) (fixed ℝ)) _ a _ (fun i => qq17 (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run (qq160.run i))))))))))) qq169 qq172 :);
          have qq174 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run (qq160.run i)))))))) (@Transfer.Prog.models_empty qq160.stage)
          (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n _ (Rep.reidx qq117 qq114) qq124) qq130) qq160) :); have qq175 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq174 :);
          have qq176 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run (qq160.run i)))))))))
          (@Transfer.Prog.models_empty qq160.stage) qq175 :); have qq177 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => qq8 (qq16.run (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run
          (qq108.run (qq114.run (qq124.run (qq130.run (qq160.run i)))))))))))) qq176 qq164 :); have qq178 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin n) J) _ qq123 _ (fun i => qq125 (qq130.run (qq160.run i))) qq177
          (@Rep.reidx _ _ _ qq123 _ (@Rep.reidx _ _ _ qq123 qq125 qq126 qq130) qq160) :); have qq179 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin n) _ qq159 _ qq161 qq178 qq162 :); have qq180 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 (HFin n) J qq123 qq159) _ qq179 :); have qq181 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ qq129 _ (fun i => qq131 (qq160.run i)) qq166 (@Rep.reidx _ I _ qq129 qq131 qq132 qq160) :);
          have qq182 := (@Transfer.Prog.models_push qq160.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × ρ.1.2) (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) (fun ρ => ρ.1.2) I
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) J) qq129)
          (ieval qq123 qq159) (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq5.run (qq16.run (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run (qq160.run i))))))))))))⟩, qq8 (qq16.run (qq53.run (qq59.run
          (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run (qq160.run i)))))))))))⟩, qq131 (qq160.run i)⟩) (fun i => qq125 (qq130.run (qq160.run i)) (qq161 i)) qq181 qq180 :);
          have qq183 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I J qq129 (ieval qq123 qq159)) _ qq182 :); have qq184 := (@Transfer.Prog.models_push qq160.stage ((ρ : (_ : (_ : PUnit.{1}) × Type
          (max u_1 u_2)) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (ProdObj I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type (max u_1 u_2)) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (ProdObj I J) (fixed ℝ)) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type (max u_1 u_2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard (Type (max u_1 u_2))) Transfer.Prog.empty (ProdObj I J))
          (fixed ℝ)) a) (ipair qq129 (ieval qq123 qq159)) (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq5.run (qq16.run (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run (qq160.run i)))))))))))) × qq8 (qq16.run
          (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run (qq160.run i)))))))))))⟩, ℝ⟩, qq17 (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run
          (qq160.run i))))))))))⟩) (fun i => (qq131 (qq160.run i), qq125 (qq130.run (qq160.run i)) (qq161 i))) qq173 qq183 :); (Transfer.Prog.rep_read _ _ _ _ _ qq163 _ qq184 :) :); have qq186 := (opackOn_rep (HFin n) _ (fun k => ieval a
          (ipair qq129 (ieval qq123 k))) _ _ (fun i k => qq17 (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i))))))))) (qq131 i, qq125 (qq130.run i) k)) qq144
          (@Transfer.tr_std qq130.stage Type ℝ) qq185 (HFinset.pred (supp (HDist.measure (HDist.unif (HFin n))))) :); have qq187 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr (HFin n) (fixed ℝ)) _ (opackOn (HFinset.pred (supp
          (HDist.measure (HDist.unif (HFin n))))) fun k => ieval a (ipair qq129 (ieval qq123 k))) _ (fun i k => qq17 (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i))))))))) (qq131 i, qq125
          (qq130.run i) k)) qq158 qq186 :); have qq188 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexpect (HDist.unif (HFin n)) fun k => ieval a (ipair qq129 (ieval qq123 k))) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval
          (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))) (@FProb.toFMeasure (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))) (@FProb.uniform (Fin (qq71 (qq81.run
          (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))) (@Finset.univ (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))) (Fintype.ofFinite (Fin (qq71 (qq81.run (qq87.run (qq108.run
          (qq114.run (qq124.run (qq130.run i)))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin
          (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))⟩) (@Finset.univ (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))) (Fintype.ofFinite (Fin (qq71 (qq81.run (qq87.run
          (qq108.run (qq114.run (qq124.run (qq130.run i))))))))))) (qq109 (qq114.run (qq124.run (qq130.run i)))))))) (fun k => qq17 (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))))
          (qq131 i, qq125 (qq130.run i) k))) (@Transfer.Prog.models_empty qq130.stage) (Transfer.Prog.rep_read _ _ _ _ _ qq142 _ qq187) :); have qq189 := (@eval._proof_1 J (HDist.measure P) (opackOn (HFinset.pred (supp (HDist.measure P)))
          fun j => ieval a (ipair qq129 j)) :); have qq190 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => qq8 (qq16.run (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run
          (qq114.run (qq124.run (qq130.run i))))))))))) (@Transfer.Prog.models_empty qq130.stage) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (Rep.reidx qq111 qq108) qq114) qq124) qq130) :);
          have qq191 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 J P) _ (@Transfer.Prog.models_push _ _ _ _ _ P _ _ qq190 (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P qq115 qq116 qq124) qq130)) :);
          have qq192 := (@Transfer.Prog.models_push qq130.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => FMeasure ρ.2) (HMeasure J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty J)
          (HDist.measure P) (fun i => ⟨PUnit.unit, qq8 (qq16.run (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i))))))))))⟩) (fun i => (qq115 (qq124.run
          (qq130.run i))).toFMeasure) qq190 qq191 :); have qq209 := (fun (qq193 : Obj.El J) (qq194 : Reidx qq130.stage) (qq195 : (i : ShelfModel.Sample) → qq8 (qq16.run (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run
          (qq124.run (qq130.run (qq194.run i)))))))))))) (qq196 : Rep qq194.stage qq193 qq195) => have qq197 := (@ieval._proof_1 (ProdObj I J) (fixed ℝ) a (ipair qq129 qq193) :); have qq198 := (Rep.reidx (@Rep.reidx _ _ _ J _
          (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (Rep.reidx qq111 qq108) qq114) qq124) qq130) qq194 :); have qq199 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq5.run
          (qq16.run (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run (qq194.run i))))))))))))) (@Transfer.Prog.models_empty qq194.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _
          (Rep.reidx qq128 qq124) qq130) qq194) :); have qq200 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => qq8 (qq16.run (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run
          (qq114.run (qq124.run (qq130.run (qq194.run i)))))))))))) qq199 qq198 :); have qq201 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq200 :); have qq202 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2))
          (GermKit.U.standard (Type (max u_1 u_2))) _ (ProdObj I J) _ (fun i => qq2 (qq5.run (qq16.run (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run (qq194.run i)))))))))))) × qq8 (qq16.run
          (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run (qq194.run i)))))))))))) (@Transfer.Prog.models_empty qq194.stage) qq201 :); have qq203 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) qq202 (@Transfer.tr_std qq194.stage Type ℝ) :); have qq204 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (ProdObj I J) (fixed ℝ)) _ a _ (fun i => qq17 (qq53.run
          (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run (qq194.run i))))))))))) qq203 (@Rep.reidx _ _ _ a _ (Rep.reidx (Rep.reidx qq171 qq124) qq130) qq194) :);
          have qq205 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ qq129 _ (fun i => qq131 (qq194.run i)) qq200 (@Rep.reidx _ I _ qq129 qq131 qq132 qq194) :); have qq206 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2) J _ qq193 _ qq195 qq205 qq196 :); have qq207 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I J qq129 qq193) _ qq206 :); have qq208 := (@Transfer.Prog.models_push qq194.stage ((ρ : (_ : (_ : PUnit.{1}) × Type
          (max u_1 u_2)) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (ProdObj I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type (max u_1 u_2)) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (ProdObj I J) (fixed ℝ)) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type (max u_1 u_2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard (Type (max u_1 u_2))) Transfer.Prog.empty (ProdObj I J))
          (fixed ℝ)) a) (ipair qq129 qq193) (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq5.run (qq16.run (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run (qq194.run i)))))))))))) × qq8 (qq16.run (qq53.run
          (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run (qq194.run i)))))))))))⟩, ℝ⟩, qq17 (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run
          (qq194.run i))))))))))⟩) (fun i => (qq131 (qq194.run i), qq195 i)) qq204 qq207 :); (Transfer.Prog.rep_read _ _ _ _ _ qq197 _ qq208 :) :); have qq210 := (opackOn_rep _ _ (fun j => ieval a (ipair qq129 j)) _ _ (fun i j => qq17
          (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i))))))))) (qq131 i, j)) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (Rep.reidx qq111 qq108) qq114) qq124) qq130)
          (@Transfer.tr_std qq130.stage Type ℝ) qq209 (HFinset.pred (supp (HDist.measure P))) :); have qq211 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr J (fixed ℝ)) _ (opackOn (HFinset.pred (supp (HDist.measure P))) fun j =>
          ieval a (ipair qq129 j)) _ (fun i j => qq17 (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i))))))))) (qq131 i, j)) qq192 qq210 :); have qq212 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ (hexpect P fun j => ieval a (ipair qq129 j)) _ (fun i => (qq115 (qq124.run (qq130.run i))).eval fun j => qq17 (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run
          (qq130.run i))))))))) (qq131 i, j)) qq188 (Transfer.Prog.rep_read _ _ _ _ _ qq189 _ qq211) :); have qq213 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((hexpect (HDist.unif (HFin n)) fun k => ieval a (ipair qq129
          (ieval qq123 k))) - hexpect P fun j => ieval a (ipair qq129 j)) _ (fun (i : ShelfModel.Sample) => @HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i))))))))
          (@FProb.toFMeasure (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))) (@FProb.uniform (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))) (@Finset.univ (Fin (qq71
          (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))) (Fintype.ofFinite (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))))) (@HDist.uniform._proof_1 (@Subtype.mk
          ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))⟩)
          (@Finset.univ (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))) (Fintype.ofFinite (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i))))))))))) (qq109 (qq114.run
          (qq124.run (qq130.run i)))))))) (fun k => qq17 (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i))))))))) (qq131 i, qq125 (qq130.run i) k))) ((qq115 (qq124.run (qq130.run i))).eval
          fun j => qq17 (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i))))))))) (qq131 i, j))) (@Transfer.Prog.models_empty qq130.stage) (Transfer.Prog.rep_read _ _ _ _ _ qq141 _ qq212) :);
          have qq214 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq140) _ qq213 :); have qq215 := (Transfer.rep_rewrite _ _ _ (@internal_abs ℝ _ _ _) _ _ qq214 :); have qq216 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (|(hexpect (HDist.unif (HFin n)) fun k => ieval a (ipair qq129 (ieval qq123 k))) - hexpect P fun j => ieval a (ipair qq129 j)|) _ (fun (i : ShelfModel.Sample) => @abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (Fin
          (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))) (@FProb.toFMeasure (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))) (@FProb.uniform (Fin (qq71 (qq81.run (qq87.run
          (qq108.run (qq114.run (qq124.run (qq130.run i)))))))) (@Finset.univ (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))) (Fintype.ofFinite (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run
          (qq124.run (qq130.run i)))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (qq71
          (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))⟩) (@Finset.univ (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))) (Fintype.ofFinite (Fin (qq71 (qq81.run (qq87.run
          (qq108.run (qq114.run (qq124.run (qq130.run i))))))))))) (qq109 (qq114.run (qq124.run (qq130.run i)))))))) (fun k => qq17 (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))))
          (qq131 i, qq125 (qq130.run i) k))) ((qq115 (qq124.run (qq130.run i))).eval fun j => qq17 (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i))))))))) (qq131 i, j))))
          (@Transfer.Prog.models_empty qq130.stage) qq215 :); have qq218 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty qq130.stage) (@Transfer.tr_std qq130.stage ℝ 1) :);
          have qq220 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q _ (fun i => qq19 (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run (qq130.run i)))))))))) qq218 (Rep.reidx
          (Rep.reidx qq219 qq124) qq130) :); have qq221 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (1 / q) _ (fun i => 1 / qq19 (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run
          (qq130.run i)))))))))) qq216 (Transfer.Prog.rep_read _ _ _ _ _ qq217 _ qq220) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq221 :) :); (@Transfer.tr_all qq124.stage I (fun i => qq2 (qq5.run (qq16.run (qq53.run
          (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run i))))))))))) (fun i => |(hexpect (HDist.unif (HFin n)) fun k => ieval a (ipair i (ieval qq123 k))) - hexpect P fun j => ieval a (ipair i j)| ≤ 1 / q) (fun
          (i : ShelfModel.Sample) => fun (x138 : qq2 (qq5.run (qq16.run (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run i))))))))))) => @LE.le ℝ _ (@abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (Fin (qq71
          (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run i))))))) (@FProb.toFMeasure (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run i))))))) (@FProb.uniform (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run
          (qq124.run i))))))) (@Finset.univ (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run i))))))) (Fintype.ofFinite (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run i))))))))) (@HDist.uniform._proof_1
          (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run i))))))⟩)
          (@Finset.univ (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run i))))))) (Fintype.ofFinite (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run i)))))))))) (qq109 (qq114.run (qq124.run i))))))) (fun k =>
          qq17 (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run i)))))))) (x138, qq125 i k))) ((qq115 (qq124.run i)).eval fun j => qq17 (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run
          (qq114.run (qq124.run i)))))))) (x138, j)))) (1 / qq19 (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run (qq124.run i)))))))))) (Rep.reidx qq128 qq124) qq223 :) :); have qq226 := (Transfer.tr_ex (Arr
          (HFin n) J) _ (fun x => ∀ (i : Obj.El I), |(hexpect (HDist.unif (HFin n)) fun k => ieval a (ipair i (ieval x k))) - hexpect P fun j => ieval a (ipair i j)| ≤ 1 / q) (fun (i : ShelfModel.Sample) => fun (x : Fin (qq71 (qq81.run
          (qq87.run (qq108.run (qq114.run i))))) → qq8 (qq16.run (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run i))))))))) => ∀ (x135 : qq2 (qq5.run (qq16.run (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run
          (qq108.run (qq114.run i)))))))))), @LE.le ℝ _ (@abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run i)))))) (@FProb.toFMeasure (Fin (qq71 (qq81.run (qq87.run (qq108.run
          (qq114.run i)))))) (@FProb.uniform (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run i)))))) (@Finset.univ (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run i)))))) (Fintype.ofFinite (Fin (qq71 (qq81.run (qq87.run (qq108.run
          (qq114.run i)))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (qq71 (qq81.run (qq87.run
          (qq108.run (qq114.run i)))))⟩) (@Finset.univ (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run i)))))) (Fintype.ofFinite (Fin (qq71 (qq81.run (qq87.run (qq108.run (qq114.run i))))))))) (qq109 (qq114.run i)))))) (fun k => qq17
          (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run i))))))) (x135, x k))) ((qq115 i).eval fun j => qq17 (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run i))))))) (x135, j)))) (1 / qq19
          (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run i))))))))) qq122 qq225 :); have qq233 := (fun (qq227 : ShelfModel.Sample) => have qq228 := (qq6 (qq16.run (qq53.run (qq59.run (qq69.run (qq81.run (qq87.run
          (qq108.run (qq114.run qq227)))))))) :); have qq229 := (qq54 (qq59.run (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run qq227)))))) :); have qq230 := (qq60 (qq69.run (qq81.run (qq87.run (qq108.run (qq114.run qq227))))) :);
          have qq231 := (qq70 (qq81.run (qq87.run (qq108.run (qq114.run qq227)))) :); (qqq0 qq228 _ _ qq229 qq230 qq231 _ (qq82 (qq87.run (qq108.run (qq114.run qq227)))) (qq88 (qq108.run (qq114.run qq227))) (qq109 (qq114.run qq227))
          (qq115 qq227) :) :); (Transfer.doneBase qq114.stage _ (Transfer.finish _ _ qq226 qq233) :) :); (Transfer.discharge _ _ (HDist J) _ _ qq113 qq235 :) :); (Transfer.dischargeProof _ _ _ qq89 _ qq107 qq236 :) :);
          (Transfer.dischargeProof _ _ _ (id (instHFiniteHFin n)) _ (Transfer.tr_fact (IsHFinite (HFin n)) _ qq86) qq237 :) :); (Transfer.dischargeProof _ _ _ l _ qq80 qq239 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std qq69.stage Type ℕ) qq240 :) :); (Transfer.dischargeProof _ _ _ bl _ qq68 qq242 :) :); (Transfer.dischargeProof _ _ _ b10 _ qq58 qq243 :) :); (Transfer.dischargeProof _ _ _ ab _ qq52 qq244 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq16.stage Type ℝ) qq245 :) :); (Transfer.discharge _ _ (Arr (ProdObj I J) (fixed ℝ)) _ _ qq15 qq247 :) :); (Transfer.dischargeFixed _ _ _ _ _ qq7 qq249 :) :);
          (Transfer.dischargeProof _ _ _ fi _ qq4 qq250 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_1 + 1)) (Type u_1)) qq251 :)
        exact Transfer.doneClose _ _ qq253); rename_i qqc2 qqc1 _; clear I J qqc2 qqc1 empirical hI P f lf hf a u am ac b bm d n r np ne ks ks' fi q ab b10 bl l; intro I fi J a q ab b10 bl n l capture capture P)
    obtain ⟨x,_,g⟩ := P.empirical (fun i j => a (i,j)) b10 (fun i j _ => ab _) bl l
    refine ⟨x,fun i => ?_⟩
    rw [FProb.eval_uniform]
    rw [show Fintype.ofFinite (Fin n) = (inferInstance : Fintype (Fin n)) from Subsingleton.elim ..]
    simpa using g i
  refine ⟨_,ks,ks',inferInstance,ne,x,fun i => ?_⟩
  have e j : a (ipair i j) =ₐ[G.v] (f i j).val := by simpa using u (ipair i j)
  have ap : hexpect P (fun j => a (ipair i j)) =ₐ[G.v] (rexpect P (f i)).val :=
    reval_approx _ (by exact fun I_1 => plot_fun fun J_1 r x a_1 => Plot.app (legal_ieval_const a J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2)
      (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) (fun ρ => ρ.1.2) I
      (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) J) i) J_1) ‹Plot x›))) e
  have ax : hexpect (HDist.unif (HFin n)) (fun k => a (ipair i (x k)))
      =ₐ[G.v] (ravg fun k => f i (x k)).val :=
    reval_approx _ (by exact fun I_1 => plot_fun fun J_1 r x_1 a_1 => Plot.app (legal_ieval_const a J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2)
      (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) (fun ρ => ρ.1.2) I
      (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) J) i) J_1) (Plot.app
      (legal_ieval_const x J_1) ‹Plot x_1›)))) (fun _ => e _)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @inferInstance _ (instHFiniteHFin n)
   let q3 := (ravg fun k => f i (ieval x k)) - rexpect P (f i)
   let q4 := |q3|
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := |R.val q3|
   let q9 := Tropic.Op.sub q7 q8 (R.val δ)
   let q10 := R.val (rexpect P (f i))
   let q11 := (hexpect P fun j => ieval a (ipair i j)) - q10
   let q12 := R.val (ravg fun k => f i (ieval x k))
   let q13 := q12 - q10
   let q14 := Tropic.Op.neg q7 q13
   have q15 := instHFiniteHFin n
   let q16 := hexpect (HDist.unif (HFin n)) fun k => ieval a (ipair i (ieval x k))
   let q17 := q16 - R.val (ravg fun k => f i (ieval x k))
   let q18 := Tropic.Op.sub q7 q8 q13
   let q19 := Tropic.Step.one q7
   let q20 : (Tropic.Basis q7) := { base := 37, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q10) (Tropic.fork q7 2 (fun h => q12) (Tropic.fork q7 3 (fun h => q14) fun h =>
                                      Tropic.Step.zero q7))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Op.sub q7 q8 q14) fun h => q8) (Tropic.fork q7 7 (fun h => q9) (Tropic.fork q7 8 (fun h => R.val δ) fun h => q17))))
                                      (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q16) fun h => q11) (Tropic.fork q7 12 (fun h => hexpect P fun j => ieval a (ipair i j)) (Tropic.fork q7 13 (fun h => q16 - hexpect P
     fun j => ieval a (ipair i j)) fun h => Tropic.Op.neg q7 (q16 - hexpect P fun j => ieval a (ipair i j))))) (Tropic.fork q7 17 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 |q16 - hexpect P fun j => ieval a (ipair i j)| (Tropic.Op.neg q7
     (q16 - hexpect P fun j => ieval a (ipair i j)))) (Tropic.fork q7 16 (fun h => |q16 - hexpect P fun j => ieval a (ipair i j)|) fun h => Tropic.Op.sub q7 |q16 - hexpect P fun j => ieval a (ipair i j)| (R.val δ))) (Tropic.fork q7 18
     (fun h => q18) (Tropic.fork q7 19 (fun h => Tropic.Op.sub q7 |q16 - hexpect P fun j => ieval a (ipair i j)| (q16 - hexpect P fun j => ieval a (ipair i j))) fun h => q19)))) }
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q20 0 q13 37 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 q10 37 rfl rfl) _ _ (Tropic.spot_intro q7 q20 2 q12 37 rfl rfl) (Tropic.Op.subRow q7 q12 q10)
   have q22 := Tropic.spot_intro q7 q20 4 (Tropic.Step.zero q7) 37 rfl rfl
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q20 3 q14 37 rfl rfl) _ _ (Tropic.spot_intro q7 q20 0 q13 37 rfl rfl) _ _ q22 (Tropic.Op.negRow q7 q13)
   have q24 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzNeg _ _ _ q23)
   have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q20 9 q17 37 rfl rfl) _ _ (Tropic.spot_intro q7 q20 2 q12 37 rfl rfl) _ _ (Tropic.spot_intro q7 q20 10 q16 37 rfl rfl) (Tropic.Op.subRow q7 q16 q12)
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q9 _ (@Tropic.spot_intro q7 q20 7 q9 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 8 _ 37 rfl rfl) q8 _ (@Tropic.spot_intro q7 q20 6 q8 37 rfl rfl)
     (@Tropic.Op.subRow q7 q8 _))) _ q25
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 5 _ 37 rfl rfl) q14 _ (Tropic.spot_intro q7 q20 3 q14 37 rfl rfl) q8 _ (@Tropic.spot_intro q7 q20 6 q8 37 rfl rfl)
     (@Tropic.Op.subRow q7 q8 q14)) _ q26
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q11 _ (@Tropic.spot_intro q7 q20 11 q11 37 rfl rfl) q10 _ (Tropic.spot_intro q7 q20 1 q10 37 rfl rfl) _ _
     (@Tropic.spot_intro q7 q20 12 _ 37 rfl rfl) (@Tropic.Op.subRow q7 _ q10))) _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 13 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 12 _ 37 rfl rfl) q16 _
     (Tropic.spot_intro q7 q20 10 q16 37 rfl rfl) (@Tropic.Op.subRow q7 q16 _)))
   have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 15 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 14 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 16 _ 37 rfl rfl)
     (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 17 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 8 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 16 _ 37 rfl rfl) (@Tropic.Op.subRow q7 _ _))
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 14 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 13 _ 37 rfl rfl) _ _ q22 (@Tropic.Op.negRow q7 _)) _ q29
   have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q24 _ q27) _ (Tropic.Lin.rzPlus _ _ _ q28 _ q30)
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q9 _ (Tropic.spot_intro q7 q20 7 q9 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 8 _ 37 rfl rfl) q8 _ (@Tropic.spot_intro q7 q20 6 q8 37 rfl rfl)
     (@Tropic.Op.subRow q7 q8 _))) _ (@Tropic.Lin.rzNeg q7 q20 _ q25)
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q20 _ (@Tropic.Lin.rzNeg q7 q20 _ q21) _ (@Tropic.Lin.radd q7 q20 q18 _ (@Tropic.spot_intro q7 q20 18 q18 37 rfl rfl) q13 _ (Tropic.spot_intro q7 q20 0 q13 37 rfl rfl) q8 _
     (@Tropic.spot_intro q7 q20 6 q8 37 rfl rfl) (@Tropic.Op.subRow q7 q8 q13))) _ q33
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 19 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 13 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 16 _ 37 rfl rfl)
     (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 17 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 8 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 16 _ 37 rfl rfl) (@Tropic.Op.subRow q7 _ _))
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q20 _ (@Tropic.Lin.radd q7 q20 q11 _ (@Tropic.spot_intro q7 q20 11 q11 37 rfl rfl) q10 _ (Tropic.spot_intro q7 q20 1 q10 37 rfl rfl) _ _
     (@Tropic.spot_intro q7 q20 12 _ 37 rfl rfl) (@Tropic.Op.subRow q7 _ q10)) _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 13 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 12 _ 37 rfl rfl) q16 _
     (Tropic.spot_intro q7 q20 10 q16 37 rfl rfl) (@Tropic.Op.subRow q7 q16 _))) _ q35
   have q37 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q34 _ q36)
   let q41 := R.val q4
   let q44 := Tropic.Step.two q7
   have q54 := @Iff.mp _ (¬Tropic.Cmp q7 (v G) q19 q11) (@Iff.refl _) ap
   have q66 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 |q16 - hexpect P fun j => ieval a (ipair i j)| (R.val δ))) (@Tropic.Op.leSub q7 _ _) (LE.le.trans (k i) d)
   have q67 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q7 q20 17 _ 37 rfl rfl) q66
   have q68 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q7 q20 19 _ 37 rfl rfl) (@Tropic.Op.maxX q7 _ _)
   have q69 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 19)) q68 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) q67
   have q87 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q7 q20 15 _ 37 rfl rfl) (@Tropic.Op.maxY q7 _ _)
   have q88 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 15)) q87 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) q67
   have q94 := Tropic.checked q7 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7)))))) 37 rfl rfl
   have q96 := fun (q1 : ¬q4 ≤ δ) => have q43 := (fun (q40 : Tropic.Good q7 false false q9) => have q42 := (@Iff.mpr (q41 ≤ R.val δ) (Tropic.Good q7 true true q9) (Tropic.Op.leSub q7 q8 (R.val δ)) (Tropic.Step.of_zero _ _ true q40) :); (q1
     (Iff.mpr (@RTrop.le G q4 δ) q42) :) :); have q50 := (fun (q47 : q41 = R.val δ) => have q48 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q8 _) q47) :); have q49 := (@Iff.mpr (q41 ≤ R.val δ)
     (Tropic.Good q7 true true q9) (Tropic.Op.leSub q7 q8 (R.val δ)) q48 :); (q1 (Iff.mpr (@RTrop.le G q4 δ) q49) :) :); have q51 := (Tropic.Op.impApp _ _ (@R.gap G q4 δ) (Iff.mpr (@Iff.refl _) q50) :); have q53 := (fun
     (q46 : ¬Tropic.Cmp q7 (v G) q19 q9) => @Iff.mp _ (¬¬Grow (v G) 1 (q41 - R.val δ)) (@Iff.refl _) q51 (@Iff.mpr _ _ (@Iff.refl _) q46) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 20 q19 37 rfl rfl) _ _
     (Tropic.spot_intro q7 q20 7 q9 37 rfl rfl) (Classical.byContradiction q53) (Tropic.Step.cmp_z _ _ _ _ q54) (Tropic.Mag.rootMark q7 (v G)) :); have q58 := (fun (q39 : Tropic.Promo q7 false q9 q17) =>
     have q45 := (Tropic.Step.cmp_link _ q44 _ _ (Tropic.Step.promo_cmp _ _ _ _ q39) q43 :); have q56 := (Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q7 q20 7 q9 37 rfl rfl) _ _ (Tropic.spot_intro q7 q20 9 q17 37 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q39) q43 (Tropic.Mag.twoMark q7 (v G)) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 9 q17 37 rfl rfl) _ _ (Tropic.spot_intro q7 q20 20 q19 37 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) ax) q45 _ (Tropic.Mag.plus _ _ _ _ q55 _ q56) (@Tropic.checked q7 q20 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :); have q59 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 9 q17 37 rfl rfl) q58 :);
     have q64 := (fun (q61 : Tropic.Promo q7 true q9 q11) => have q62 := (Tropic.Step.cmp_link _ q44 _ _ (Tropic.Step.promo_cmp _ _ _ _ q61) q43 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q20 11 q11 37 rfl rfl) _ _ (Tropic.spot_intro q7 q20 20 q19 37 rfl rfl) q54 q62 _ (@Tropic.Mag.plus q7 q20 _ _ q55 _ (@Tropic.Mag.weak q7 q20 _ q44 q9 _ (Tropic.spot_intro q7 q20 7 q9 37 rfl rfl) q11 _
     (Tropic.spot_intro q7 q20 11 q11 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q61) q43 (Tropic.Mag.twoMark q7 (v G)))) (@Tropic.checked q7 q20 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :) :);
     have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 11 q11 37 rfl rfl) q64 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))) q65 _ q69 :); have q74 := (fun
     (q72 : Tropic.Good q7 true true q9) => q1 (@Iff.mpr _ _ (@RTrop.le G q4 δ) (@Iff.mpr _ _ (Tropic.Op.leSub q7 q8 (R.val δ)) q72)) :); have q76 := (fun (q32 : Tropic.Good q7 false false q18) =>
     have q38 := (Tropic.Lin.ofGood q7 q20 true q9 true q18 (Tropic.Pack.spot (Nat.pow 37 18)) (Tropic.spot_intro q7 q20 18 q18 37 rfl rfl) (Tropic.Step.of_zero _ _ true q32) :); have q60 := (Tropic.Lin.plus q7 q20 true q9 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 18))) q38 (Tropic.Pack.spot (Nat.pow 37 9)) q59 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q37 _ q60) _ q70 :); (Tropic.Lin.finish q7 q20 true q9 true (Tropic.Pack.spot
     (Nat.pow 37 7)) (Tropic.spot_intro q7 q20 7 q9 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 18)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot
     (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 19)) (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.spot (Nat.pow 37 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 19)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 17)))))) q71 0 (@Tropic.checked q7 q20 _ 37 rfl rfl) q74 :) :); have q77 := (Tropic.Step.of_zero _ (Tropic.Op.sub q7 q8 q14) true (Tropic.Op.maxComp q7 q13 q14 q76) :);
     have q78 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q7 q20 5 _ 37 rfl rfl) q77 :); have q82 := (fun (q79 : Tropic.Promo q7 true q9 q17) => have q80 := (Tropic.Step.cmp_link _ q44 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q79) q43 :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 9 q17 37 rfl rfl) _ _ (Tropic.spot_intro q7 q20 20 q19 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) ax) q80 _
     (@Tropic.Mag.plus q7 q20 _ _ q55 _ (@Tropic.Mag.weak q7 q20 _ q44 q9 _ (Tropic.spot_intro q7 q20 7 q9 37 rfl rfl) q17 _ (Tropic.spot_intro q7 q20 9 q17 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q79) q43 (Tropic.Mag.twoMark q7 (v G))))
     (@Tropic.checked q7 q20 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q81 :) :); have q83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 9 q17 37 rfl rfl) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 5))) q78 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q31) _ q84 :); have q91 := (fun
     (q5 : ¬Tropic.Promo q7 false q9 q11) => have q86 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 11 q11 37 rfl rfl) q5 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 11)) q86 _ q88 :);
     (Tropic.Lin.finish q7 q20 true q9 true (Tropic.Pack.spot (Nat.pow 37 7)) (@Tropic.spot_intro q7 _ 7 q9 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3))
     (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13))
     (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))))))
     (Tropic.Lin.plus _ _ _ _ _ q85 _ q89) 0 (@Tropic.checked q7 q20 _ 37 rfl rfl) q74 :) :); have q92 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q91) :); have q93 := (Tropic.Mag.weak _ _ _ q44 _ _
     (Tropic.spot_intro q7 q20 7 q9 37 rfl rfl) _ _ (Tropic.spot_intro q7 q20 11 q11 37 rfl rfl) q92 q43 (Tropic.Mag.twoMark q7 (v G)) :); have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 11 q11 37 rfl rfl) _ _
     (Tropic.spot_intro q7 q20 20 q19 37 rfl rfl) q54 (Tropic.Step.cmp_link _ q44 _ _ q92 q43) _ (Tropic.Mag.plus _ _ _ _ q55 _ q93) q94 :); (Tropic.Mag.finish _ _ q95 :)
   exact Classical.byContradiction q96)

end Scale
