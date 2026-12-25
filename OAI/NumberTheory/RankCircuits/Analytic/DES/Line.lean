-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Landau
public import OAI.NumberTheory.RankCircuits.Analytic.DES.Shadow

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Zeta PoleTest

private lemma find_disk (z : ℂ) (h : 1/2 < z.re) :
    ∃ x : ℝ, 1 < x ∧ ‖x - z‖ < x - 1/2 := by
  obtain ⟨x,hx,far⟩ := exists_gt (max (1:ℝ) (‖z‖^2 / (2*z.re-1))) |>.imp
    (fun _ hx => max_lt_iff.mp hx)
  rw [div_lt_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                       let q4 := Cash.Proof.pre z.re 1 Cash.Proof.eps
                       have q5 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q4) rfl
                       have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 z.re) q5
                       have q7 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q7
                       have q9 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ q4) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                       have q10 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q11 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                       have q12 := Cash.Proof.both _ _ _ _ _ _ _ q10 q11 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                       have q13 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ q6 q8 q9) q12
                       have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q13 (@Cash.Proof.azl ℝ _ _)
                       have q16 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                       have q17 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q16
                       have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                       have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q17 q18
                       have q20 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                       have q21 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 2) q19) q20
                       have q22 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps)
                       have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 z.re) q21 q22
                       have q24 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 h
                       have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                       have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                       have q27 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q4)
                       have q28 := Cash.Proof.hmul _ _ _ _ _ q24 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q25 q26 q27)
                       have q29 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                       have q30 := Cash.Proof.both _ _ _ _ _ _ _ q7 q29 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                       have q32 := fun (q1 : ¬0 < 2 * z.re - 1) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (@Cash.Proof.negLT ℝ _ _ _ q1) :); have q31 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q28 q30 :);
                         (Cash.Proof.hfalse q31 :)
                       exact Classical.byContradiction q32))] at far
  refine ⟨x,hx,(sq_lt_sq₀ (norm_nonneg _) (by (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                               have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q4
                                               have q6 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                               have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q5 q6
                                               have q8 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ q7 hx
                                               have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                               have q10 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q9
                                               have q11 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                               have q12 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q11
                                               have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q12 q9
                                               have q14 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                               have q15 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 2) q13) q14
                                               have q16 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps)
                                               have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q15 q16
                                               have q18 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                               have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                               have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q17 q20) (@Cash.Proof.azl ℝ _ _)
                                               have q23 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                                               have q24 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                                               have q26 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q27 := Cash.Proof.both _ _ _ _ _ _ _ q26 q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                               have q29 := fun (q1 : ¬0 ≤ x - 1 / 2) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 (Cash.Proof.negLE _ _ _ q1) :);
                                                 have q25 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q10 q22 (Cash.Proof.right0 _ _ _ _ _ q23 q24) :); have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q25 q27 :);
                                                 (Cash.Proof.hfalse q28 :)
                                               exact Classical.byContradiction q29))).mp ?_⟩
  rw [Complex.sq_norm,Complex.normSq_apply] at far ⊢
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.re
   let q3 := z.im
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q6 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q7 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q6) rfl
   have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 q2) q7
   have q9 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q9
   have q11 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   let q12 := Cash.Proof.pre x 1 Cash.Proof.eps
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q12) rfl
   have q14 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q6)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q14 rfl
   have q16 := Cash.Proof.mulR _ _ _ _ _ _ q13 q15 (@Cash.Proof.ajs ℝ _ _ _)
   have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 x) (Cash.Proof.normSub _ _ _ _ _ q8 q10 q11) q16
   have q18 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
   have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 q2) q19
   have q21 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
   have q23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 q3) q22
   let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 2 Cash.Proof.eps)
   let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 2 Cash.Proof.eps)
   have q26 := Cash.Proof.normAdd _ _ _ _ _ q20 q23 (@Cash.Proof.ajs ℝ q5 q24 q25)
   have q27 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q2 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := Cash.Proof.both _ _ _ _ _ _ _ q27 q28 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q30 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg _ _ _ q26 q29) (@Cash.Proof.ajs ℝ _ _ _)
   have q31 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 far
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q33 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) q32
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q18 rfl
   have q35 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q6)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q35 rfl
   have q37 := Cash.Proof.mulR _ _ _ _ _ _ q34 q36 (@Cash.Proof.aj ℝ _ q24 _)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q14 rfl
   have q39 := Cash.Proof.preB x _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
   have q41 := Cash.Proof.mulR _ _ _ _ _ _ q38 q40 (@Cash.Proof.ajs ℝ _ _ _)
   let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 2 Cash.Proof.eps)
   have q43 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre x 1 q6) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q44 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q24 q42) q43 (@Cash.Proof.aj ℝ _ _ _)
   have q45 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ x q2 _ _ _ (@Cash.Proof.normAtom ℝ q5 x) (@Cash.Proof.normNeg ℝ _ q2 _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.cLeaf ℝ _ q6 _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _))
     (@Cash.Proof.normSub ℝ _ x q2 _ _ _ (@Cash.Proof.normAtom ℝ q5 x) (@Cash.Proof.normNeg ℝ _ q2 _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.cLeaf ℝ _ q6 _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.mulL _ _ _ _ _ _ q37 q41 q44)
   have q46 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q46
   have q48 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
   have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q47 q48
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q21 rfl
   have q51 := Cash.Proof.normAdd _ _ _ _ _ q45 (Cash.Proof.normMul _ _ _ _ _ q49 q49 q50) (@Cash.Proof.left0 ℝ _ _ _ q25 _ _ (@Cash.Proof.left0 ℝ _ q24 q42 q25 _ _ (@Cash.Proof.ajs ℝ q5 q24 q25) (@Cash.Proof.aj ℝ _ _ q42))
     (@Cash.Proof.aj ℝ _ _ _))
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q53 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q52
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q53 q54
   have q56 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q57 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 2) q55) q56
   let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   have q59 := @Cash.Proof.ajs ℝ q5 q58 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps)
   have q60 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 x) q57 q59
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q5 q12) rfl
   have q63 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 3⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q12)
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q12) rfl
   have q65 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 1⟩ q12) q42
   have q66 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 3⟩ Cash.Proof.eps) q42
   have q67 := @Cash.Proof.aLeaf ℝ q5 q12 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
   have q68 := Cash.Proof.both _ _ _ _ _ _ _ q66 q67 (@Cash.Proof.aj ℝ _ _ _)
   have q69 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q61 q62 q63) (Cash.Proof.mulR _ _ _ _ _ _ q64 q40 q65) q68
   have q70 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q60) q69
   have q71 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
   have q72 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre x 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q73 := Cash.Proof.both _ _ _ _ _ _ _ q71 q72 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q74 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q75 := Cash.Proof.both _ _ _ _ _ _ _ q73 q74 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q76 := @Cash.Proof.ajs ℝ q5 q25 (Cash.Proof.leaf ⟨0, 1, 3⟩ Cash.Proof.eps)
   let q77 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 3⟩ Cash.Proof.eps) q25
   have q78 := Cash.Proof.left0 _ _ _ _ _ q76 (@Cash.Proof.aj ℝ q5 q77 q24)
   let q79 := Cash.Proof.node q77 q24
   have q80 := Cash.Proof.both _ _ _ _ _ _ _ q78 q72 (@Cash.Proof.azr ℝ q5 q79)
   let q81 := Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre x 1 q6)
   let q82 := Cash.Proof.node q81 q58
   have q83 := Cash.Proof.both _ _ _ _ _ _ _ q80 (@Cash.Proof.aj ℝ q5 q81 q58) (@Cash.Proof.aj ℝ q5 q79 q82)
   have q84 := Cash.Proof.normSub _ _ _ _ _ q51 (Cash.Proof.normNeg _ _ _ q70 q75) q83
   have q86 := Cash.Proof.right0 _ _ _ _ _ q71 (@Cash.Proof.azl ℝ q5 q25)
   have q87 := Cash.Proof.right0 _ _ _ _ _ q86 (@Cash.Proof.aj ℝ q5 q25 q24)
   have q88 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q25 q24) q82
   have q91 := fun (q1 : ¬(x - q2) * (x - q2) + (0 - q3) * (0 - q3) < (x - 1 / 2) ^ 2) => have q85 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q84 (@Cash.Proof.negLT ℝ _ _ _ q1) :);
     have q89 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q33 q85 (Cash.Proof.right0 _ _ _ _ _ q87 q88) :); have q90 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q31 q89 (@Cash.Proof.both ℝ _ _ _ _ q82 _ _ _
     (@Cash.Proof.both ℝ _ _ _ q25 q24 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.both ℝ _ _ _ q81 q58 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q74
     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q90 :)
   exact Classical.byContradiction q91)

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

private lemma finite_disk (x : ℝ) :
    Set.Finite {w : Spectrum K | ‖x - w.z‖ < x - 1/2} := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (‖(x:ℂ)‖ + (x - 1/2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                      let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                      have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                      have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
                                                                      have q6 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q5 q6
                                                                      have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                      have q11 := fun (q1 : @Not (@LT.lt ℝ _ 1 2)) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :);
                                                                        have q10 := (Cash.Proof.hadd _ _ _ _ _ q8 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q9 :); (Cash.Proof.hfalse q10 :)
                                                                      exact Classical.byContradiction q11) : (1:ℝ)<2)
  refine (spectrum_finite K j).subset ?_
  intro w hw
  have h := norm_sub_le (x:ℂ) (x - w.z)
  rw [sub_sub_cancel] at h
  exact h.trans ((add_le_add le_rfl (le_of_lt hw)).trans hj.le)

private lemma violator (h : ¬ RH K) :
    ∃ (x : ℝ) (i : Spectrum K), 1 < x ∧ ‖x - i.z‖ < x - 1/2 ∧ ∀ w : Spectrum K, ‖x - i.z‖ ≤ ‖x - w.z‖ := by
  obtain ⟨w,right⟩ : ∃ w : Spectrum K, 1/2 < w.z.re := by
    obtain ⟨w,ne⟩ := not_forall.mp h
    rcases lt_or_gt_of_ne ne with l|r
    · exact ⟨reflect K w,by rw [reflect_z,Complex.sub_re,Complex.one_re]; (set_option backward.isDefEq.respectTransparency false in
                                                                           rename_i qi1 qi2 _
                                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                           let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                           have q4 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                           have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
                                                                           have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                           have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q5 q6
                                                                           have q8 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Spectrum.z w).re 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                           have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 ((Spectrum.z w).re)) q8
                                                                           have q10 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Spectrum.z w).re 1 Cash.Proof.eps))
                                                                           have q11 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 2) q7) q9 q10
                                                                           have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 l
                                                                           have q13 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
                                                                           have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q13 q6
                                                                           have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q9 (@Cash.Proof.aj ℝ _ _ _)
                                                                           have q16 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                           have q17 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Spectrum.z w).re 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                           have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                           have q19 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                                                           have q20 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Spectrum.z w).re 1 Cash.Proof.eps))
                                                                           have q21 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 2) q14) (Cash.Proof.normNeg _ _ _ q15 q18) (Cash.Proof.right0 _ _ _ _ _ q19 q20)
                                                                           have q24 := fun (q1 : ¬1 / 2 < 1 - (Spectrum.z w).re) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 (Cash.Proof.negLT _ _ _ q1) :);
                                                                             have q23 := (Cash.Proof.hadd _ _ _ _ _ q12 q22 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q17 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :);
                                                                             (Cash.Proof.hfalse q23 :)
                                                                           exact Classical.byContradiction q24)⟩
    · exact ⟨w,r⟩
  obtain ⟨x,hx,gap⟩ := find_disk _ right
  obtain ⟨i,hi,min⟩ := Set.exists_min_image _ (fun w : Spectrum K => ‖x - w.z‖) (finite_disk K x) ⟨w,gap⟩
  refine ⟨x,i,hx,hi,fun u => ?_⟩
  rcases lt_or_ge ‖x - u.z‖ (x - 1/2) with inside|outside
  · exact min u inside
  · exact (le_of_lt hi).trans outside

private lemma damp (A B : Band) (x r t : ℝ) :
    echo (fun w : Spectrum K => toll A B w.z) (fun w => x - w.z) r 0 t =
      (↑(kernel K A B 0 t * exp (-(t*(x-1/2)))) : ℂ) := by
  rw [Complex.ofReal_mul,Complex.ofReal_exp]
  refine HasSum.tsum_eq (((kernel_sum K A B 0 t).mul_right _).congr_fun (fun w => ?_))
  rw [sample,pow_zero,mul_one,mul_assoc,carrier, ← Complex.exp_add,pulse]
  congr 2
  push_cast
  ring

set_option maxHeartbeats 4000000 in
lemma line_test (A B : Band) (σ C : ℝ)
    (obs : ∀ᶠ t in atTop, |kernel K A B 0 t| ≤ σ * kernel K A B 0 t + C * t)
    (mode : σ = 0 ∨ ∀ w : Spectrum K, w.z.im ≠ 0) :
    RH K := by
  by_contra bad
  obtain ⟨x,i,hx,gap,min⟩ := violator K bad
  let c (w : Spectrum K) := toll A B w.z
  let z (w : Spectrum K) := x - w.z
  have stable (w : Spectrum K) : 0 < (z w).re := by
    rw [Complex.sub_re,Complex.ofReal_re]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3
     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Spectrum.z w).re 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 ((Spectrum.z w).re)) q3
     have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Spectrum.z w).re 1 Cash.Proof.eps))
     have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q4 q5
     have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q6 (And.right (@Zeta.Spectrum.strip _ _ qi2 qi3 w))
     have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q4 (@Cash.Proof.ajs ℝ _ _ _)
     have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Spectrum.z w).re 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q12 := @Cash.Proof.azl ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Spectrum.z w).re 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)))
     have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q8 q11) q12
     have q15 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q15
     have q17 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q16 q17
     have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 hx
     have q22 := fun (q1 : ¬0 < x - (Spectrum.z w).re) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (Cash.Proof.negLT _ _ _ q1) :); have q20 := (Cash.Proof.hadd _ _ _ _ _ q14 q19 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
       (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :); have q21 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q20 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q15 q9
       (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q21 :)
     exact Classical.byContradiction q22)
  let r := ‖z i‖
  have hr : 0 < r := (stable i).trans_le (Complex.re_le_norm _)
  have basis : PoleTest.Basis c z r := ⟨(corners_sum K A B).summable.norm, hr,stable,min⟩

  obtain ⟨b,hb,bl⟩ := exists_between gap
  let δ := x - 1/2 - b
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and obs)
  refine basis.impossible (σ := σ) (M := |C| / δ) (hT T le_rfl).1 hb ?_ ?_
    (i := i) rfl (toll_ne K A B i) ?_ ?_
  · intro t ht
    obtain ⟨tp,le⟩ := hT _ ht
    have bound : C*t ≤ |C| / δ * exp (t*δ) := by
      (set_option backward.isDefEq.respectTransparency false in
       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q4 := x - 1 / 2 - b
       let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       have q6 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
       have q7 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q6
       have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
       have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q7 q8
       have q10 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       have q11 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 2) q9) q10
       let q12 := Cash.Proof.pre x 1 Cash.Proof.eps
       have q13 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps)
       have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 x) q11 q13
       let q15 := Cash.Proof.pre b 1 Cash.Proof.eps
       have q16 := @Cash.Proof.cLeaf ℝ q5 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 b) q16
       have q18 := Cash.Proof.normSub _ _ _ _ _ q14 q17 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       have q19 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
       have q20 := @Cash.Proof.cLeaf ℝ q5 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q22 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (Cash.Proof.normNeg _ _ _ q18 q23) (@Cash.Proof.azl ℝ _ _)
       have q26 := fun (q2 : q4 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q24 q2
       let q28 := q4⁻¹
       let q29 := Cash.Proof.pre q28 1 Cash.Proof.eps
       have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q5 q29) (@Eq.refl Bool true)
       have q31 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q29)
       have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q31 rfl
       let q33 := Cash.Proof.leaf ⟨0, 1, 1⟩ q29
       let q34 := Cash.Proof.pre b 1 q29
       let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
       have q36 := Cash.Proof.mulL _ _ _ _ _ _ q30 q32 (@Cash.Proof.ajs ℝ q5 q33 q35)
       have q37 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q29)
       have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
       let q39 := Cash.Proof.pre x 1 q29
       have q40 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node q35 q33) (Cash.Proof.leaf ⟨1, 0, 0⟩ q39)
       have q41 := Cash.Proof.normMul _ _ _ _ _ q18 (@Cash.Proof.normAtom ℝ q5 q28) (Cash.Proof.mulL _ _ _ _ _ _ q36 q38 q40)
       have q42 := @Cash.Proof.cLeaf ℝ q5 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q43 := @Cash.Proof.cLeaf ℝ q5 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q44 := @Cash.Proof.cLeaf ℝ q5 q29 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
       have q45 := @Cash.Proof.both ℝ _ q35 q33 (Cash.Proof.leaf ⟨1, 0, 0⟩ q34) (Cash.Proof.leaf ⟨1, 0, 1⟩ q29) Cash.Proof.z Cash.Proof.z Cash.Proof.z q43 q44 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q46 := Cash.Proof.both _ _ _ _ _ _ _ q42 q45 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q41 q46) (@Cash.Proof.aj ℝ _ _ _)
       have q49 := fun (q27 : q4 * q28 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q47 q27
       have q50 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q4))
       let q52 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
       have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q12) rfl
       have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
       have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q15) rfl
       have q56 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q15)
       have q57 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q15)) (Cash.Proof.leaf ⟨2, 0, 0⟩ q12)
       have q58 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q54 q55 q56) q53 q57
       have q59 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 bl
       have q60 := Cash.Proof.hmul _ _ _ _ _ q59 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q58
       have q61 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q12) rfl
       have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
       have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q15) rfl
       have q64 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
       have q65 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
       have q66 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q62 q63 q64) q61 q65
       have q67 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q60 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q66
       have q69 := fun (q51 : Cash.Proof.Holds Cash.Proof.Kind.eq q52) => have q68 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q51 q67 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q10 q16
         (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q12 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q68 :)
       have q70 := Or.resolve_left (Or.imp q26 q49 (And.right (And.right q50))) q69
       let q71 := Cash.Proof.pre t 1 Cash.Proof.eps
       let q72 := Cash.Proof.pre |C| 1 q71
       have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q72) rfl
       have q74 := Cash.Proof.preL q28 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q71)
       have q75 := Cash.Proof.preR (|C|) _ _ _ 1 (Cash.Proof.preL x _ _ _ 1 q74)
       have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q75 rfl
       have q77 := Cash.Proof.preR (|C|) _ _ _ 1 (@Cash.Proof.preL ℝ _ b q29 q71 _ 1 q74)
       have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 (@Eq.refl Bool true)
       have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preR (|C|) _ _ _ 1 q74) (@Eq.refl Bool true)
       let q80 := Cash.Proof.pre q28 1 q71
       let q81 := Cash.Proof.pre |C| 1 (Cash.Proof.pre b 1 q80)
       let q82 := Cash.Proof.leaf ⟨1, 0, 0⟩ q81
       let q83 := Cash.Proof.pre |C| 1 q80
       let q84 := Cash.Proof.leaf ⟨1, 0, 1⟩ q83
       have q85 := Cash.Proof.mulL _ _ _ _ _ _ q78 q79 (@Cash.Proof.ajs ℝ q5 q82 q84)
       have q86 := Cash.Proof.mulL _ _ _ _ _ _ q76 q85 (@Cash.Proof.ajs ℝ _ _ _)
       have q87 := Cash.Proof.mulL _ _ _ _ _ _ q73 q86 (@Cash.Proof.aj ℝ _ _ _)
       have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q72) rfl
       have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q83) (@Eq.refl Bool true)
       have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q81) (@Eq.refl Bool true)
       let q91 := Cash.Proof.leaf ⟨0, 1, 1⟩ q83
       let q92 := Cash.Proof.leaf ⟨0, 1, 0⟩ q81
       have q93 := Cash.Proof.mulL _ _ _ _ _ _ q89 q90 (@Cash.Proof.aj ℝ q5 q91 q92)
       let q94 := Cash.Proof.pre |C| 1 (Cash.Proof.pre x 1 q80)
       have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q94) (@Eq.refl Bool true)
       have q96 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q91 q92) (Cash.Proof.leaf ⟨1, 0, 0⟩ q94)
       have q97 := Cash.Proof.mulL _ _ _ _ _ _ q88 (Cash.Proof.mulL _ _ _ _ _ _ q93 q95 q96) (@Cash.Proof.aj ℝ _ _ _)
       have q98 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q70 q87) q97
       have q99 := And.left (And.right (@Cash.Rules.abs_rule ℝ q5 C))
       have q100 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre C 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q101 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 C) q100
       have q102 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |C| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps))
       have q103 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (|C|)) q101 q102
       have q104 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q103 q99
       have q105 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q106 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q71)
       have q107 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q105 q106
       have q108 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q107 tp
       have q109 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q71)
       have q110 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q109 rfl
       have q111 := Cash.Proof.preL (|C|) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q71)
       have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q111 rfl
       have q113 := Cash.Proof.mulL _ _ _ _ _ _ q110 q112 (@Cash.Proof.ajs ℝ _ _ _)
       have q114 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q115 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |C| 1 Cash.Proof.eps))
       have q116 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (|C|)) q114 q115
       have q117 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q116 (And.left (@Cash.Rules.abs_rule ℝ q5 C))
       have q120 := fun (q118 : 0 < q28) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q28 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q28) q114 (@Cash.Proof.azr ℝ _ _)) q118
       have q123 := fun (q121 : q4 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 q121
       have q126 := fun (q124 : Cash.Proof.Holds Cash.Proof.Kind.ge q52) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q52 _ _ q124 q67 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q10 q16
         (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q12 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)))
       have q127 := Or.resolve_right (Or.imp q120 q123 (And.left q50)) q126
       have q128 := Cash.Proof.preL (|C|) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q29)
       have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q128 (@Eq.refl Bool true)
       have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q71) rfl
       have q131 := Cash.Proof.preR b _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q71)
       have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q131 rfl
       have q133 := Cash.Proof.mulR _ _ _ _ _ _ q130 q132 (@Cash.Proof.aj ℝ _ _ _)
       have q134 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q71)
       have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q134 rfl
       have q136 := Cash.Proof.mulR _ _ _ _ _ _ q133 q135 (@Cash.Proof.ajs ℝ _ _ _)
       have q137 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q18 q136
       have q138 := Cash.Proof.normAdd _ _ _ _ _ q137 (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.ajs ℝ _ _ _)
       have q139 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q140 := Cash.Proof.pre x 1 q71
       have q141 := @Cash.Proof.cLeaf ℝ q5 q140 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q142 := @Cash.Proof.cLeaf ℝ q5 q71 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
       let q143 := Cash.Proof.pre b 1 q71
       have q144 := @Cash.Proof.cLeaf ℝ q5 q143 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q145 := Cash.Proof.both _ _ _ _ _ _ _ q142 q144 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q146 := Cash.Proof.both _ _ _ _ _ _ _ q141 q145 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q147 := Cash.Proof.both _ _ _ _ _ _ _ q139 q146 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       let q148 := Cash.Proof.pre (rexp (t * δ)) 1 Cash.Proof.eps
       let q149 := Cash.Proof.leaf ⟨1, 0, 0⟩ q148
       have q150 := @Cash.Proof.aj ℝ q5 q149 (Cash.Proof.leaf ⟨1, 0, 0⟩ q143)
       let q151 := Cash.Proof.node q149 (Cash.Proof.leaf ⟨1, 0, 0⟩ q143)
       have q152 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ q71) q151
       let q153 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q71) q151
       have q154 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q140) q153
       have q155 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q150 q152) q154
       have q156 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q140) q153)
       have q157 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp (t * δ))) (Cash.Proof.normNeg _ _ _ q138 q147) (Cash.Proof.right1 _ _ _ _ _ q155 q156)
       have q158 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q157 (add_one_le_exp (t * δ))
       have q159 := Cash.Proof.preL q28 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q148)
       have q160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (|C|) _ _ _ 1 q159) (@Eq.refl Bool true)
       have q161 := Cash.Proof.preL (|C|) _ _ _ 1 (Cash.Proof.preR b _ _ _ 1 q74)
       have q162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q161 (@Eq.refl Bool true)
       let q163 := Cash.Proof.pre |C| 1 (Cash.Proof.pre q28 1 q148)
       let q164 := Cash.Proof.leaf ⟨1, 0, 0⟩ q163
       have q165 := Cash.Proof.mulR _ _ _ _ _ _ q160 q162 (@Cash.Proof.aj ℝ q5 q164 q82)
       have q166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL (|C|) _ _ _ 1 q74) (@Eq.refl Bool true)
       let q167 := Cash.Proof.node q164 q82
       have q168 := Cash.Proof.mulR _ _ _ _ _ _ q166 q165 (@Cash.Proof.aj ℝ q5 q84 q167)
       have q169 := Cash.Proof.preL (|C|) _ _ _ 1 (Cash.Proof.preR x _ _ _ 1 q74)
       have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q169 (@Eq.refl Bool true)
       let q171 := Cash.Proof.leaf ⟨0, 1, 0⟩ q94
       let q172 := Cash.Proof.node q84 q167
       have q173 := Cash.Proof.mulR _ _ _ _ _ _ q170 q168 (@Cash.Proof.ajs ℝ q5 q171 q172)
       let q174 := Cash.Proof.pre |C| 1 q29
       have q175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q174) (@Eq.refl Bool true)
       let q176 := Cash.Proof.leaf ⟨0, 1, 0⟩ q174
       have q177 := @Cash.Proof.aj ℝ q5 q176 (Cash.Proof.node q172 q171)
       have q178 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q117 q127 q129) q158 (Cash.Proof.mulR _ _ _ _ _ _ q175 q173 q177)
       let q179 := Cash.Proof.pre C 1 q71
       have q180 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q179) q164
       let q181 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q179) q164
       have q182 := Cash.Proof.right0 _ _ _ _ _ q180 (@Cash.Proof.aj ℝ q5 q181 q82)
       let q183 := Cash.Proof.node q181 q82
       have q184 := Cash.Proof.right1 _ _ _ _ _ q182 (@Cash.Proof.aj ℝ q5 q84 q183)
       let q185 := Cash.Proof.node q84 q183
       have q186 := Cash.Proof.right0 _ _ _ _ _ q184 (@Cash.Proof.aj ℝ q5 q185 q171)
       let q187 := Cash.Proof.leaf ⟨1, 0, 0⟩ q72
       have q188 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q187 q176) (Cash.Proof.node q185 q171)
       have q189 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q187 q176) q186 q188
       have q190 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q104 q108 q113) q178 q189
       have q191 := @Cash.Proof.cLeaf ℝ q5 q163 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q192 := Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ _ q4) (@Cash.Proof.normMul ℝ _ _ q28 _ _ _ (@Cash.Proof.normAtom ℝ q5 (|C|)) (@Cash.Proof.normAtom ℝ q5 q28) q129)) (@Cash.Proof.normAtom ℝ q5
         (rexp (t * δ))) q160
       have q193 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 rfl
       have q194 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 C) (@Cash.Proof.normAtom ℝ q5 t) q193
       have q195 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q179) (Cash.Proof.leaf ⟨0, 1, 0⟩ q163)
       have q196 := Cash.Proof.normSub _ _ _ _ _ q194 (Cash.Proof.normNeg _ _ _ q192 q191) q195
       have q199 := @Cash.Proof.cLeaf ℝ q5 q179 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q200 := Cash.Proof.both _ _ _ _ _ _ _ q199 q191 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q201 := Cash.Proof.left0 _ _ _ _ _ q200 (@Cash.Proof.azl ℝ q5 q82)
       have q202 := Cash.Proof.left1 _ _ _ _ _ q201 (@Cash.Proof.aj ℝ q5 q84 q82)
       let q203 := Cash.Proof.node q84 q82
       have q204 := Cash.Proof.left0 _ _ _ _ _ q202 (@Cash.Proof.aj ℝ q5 q203 q171)
       have q205 := @Cash.Proof.cLeaf ℝ q5 q174 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q206 := @Cash.Proof.left1 ℝ _ q187 q176 (Cash.Proof.leaf ⟨1, 0, 0⟩ q174) Cash.Proof.z q187 q205 (@Cash.Proof.azr ℝ q5 q187)
       have q207 := @Cash.Proof.aj ℝ q5 q187 (Cash.Proof.node q203 q171)
       have q209 := @Cash.Proof.cLeaf ℝ q5 q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q210 := @Cash.Proof.cLeaf ℝ q5 q83 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
       have q211 := @Cash.Proof.cLeaf ℝ q5 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q212 := @Cash.Proof.both ℝ _ q91 q92 q84 q82 Cash.Proof.z Cash.Proof.z Cash.Proof.z q210 q211 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q213 := @Cash.Proof.cLeaf ℝ q5 q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q214 := @Cash.Proof.both ℝ _ (Cash.Proof.node q91 q92) (Cash.Proof.leaf ⟨1, 0, 0⟩ q94) q203 q171 Cash.Proof.z Cash.Proof.z Cash.Proof.z q212 q213 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q215 := Cash.Proof.both _ _ _ _ _ _ _ q209 q214 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q217 := fun (q1 : ¬C * t ≤ |C| / δ * rexp (t * δ)) => have q197 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q196 (Cash.Proof.negLE _ _ _ q1) :); have q198 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q197
         (Cash.Proof.hmul _ _ _ _ _ q117 q127 q129) (@Cash.Proof.ajs ℝ _ _ _) :); have q208 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q190 q198 (Cash.Proof.both _ _ _ _ _ _ _ q206 q204 q207) :);
         have q216 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q98 q208 q215 :); (Cash.Proof.hfalse q216 :)
       exact Classical.byContradiction q217)
    unfold c z
    rw [damp, Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),Complex.ofReal_re,
      show -(t*b) = t*δ + -(t*(x-1/2)) by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q3 := t * δ + -(t * (x - 1 / 2))
                                           let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                           have q6 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q7 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q6
                                           have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q7 q8
                                           have q10 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                           have q11 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 2) q9) q10
                                           have q12 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps)
                                           have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 x) q11 q12
                                           have q14 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 b) q14
                                           have q16 := Cash.Proof.normSub _ _ _ _ _ q13 q15 (@Cash.Proof.aj ℝ _ _ _)
                                           have q17 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre t 1 Cash.Proof.eps)
                                           have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q17 rfl
                                           have q19 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre x 1 Cash.Proof.eps)
                                           have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q19) rfl
                                           have q21 := Cash.Proof.mulR _ _ _ _ _ _ q18 q20 (@Cash.Proof.ajs ℝ _ _ _)
                                           have q22 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre b 1 Cash.Proof.eps)
                                           have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 q22) rfl
                                           have q24 := Cash.Proof.mulR _ _ _ _ _ _ q21 q23 (@Cash.Proof.ajs ℝ _ _ _)
                                           have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q16 q24
                                           have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q13 q21
                                           have q27 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre t 1 (Cash.Proof.pre x 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q28 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                           have q29 := Cash.Proof.both _ _ _ _ _ _ _ q27 q28 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           let q30 := Cash.Proof.pre t 1 (Cash.Proof.pre b 1 Cash.Proof.eps)
                                           have q31 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
                                           have q32 := Cash.Proof.normAdd _ _ _ _ _ q25 (Cash.Proof.normNeg _ _ _ q26 q29) (Cash.Proof.left1 _ _ _ _ _ q29 q31)
                                           have q33 := @Cash.Proof.cLeaf ℝ q5 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q34 := @Cash.Proof.cLeaf ℝ q5 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ t b _ _ _ (@Cash.Proof.normAtom ℝ q5 t) (@Cash.Proof.normAtom ℝ q5 b) (@Cash.Proof.mLeaf ℝ _ _ _ q30 _ _ _
                                             (Cash.Proof.preL t _ _ _ 1 q22) rfl)) q34
                                           have q36 := Cash.Proof.normSub _ _ _ _ _ q32 (Cash.Proof.normNeg _ _ _ q35 q33) q33
                                           have q37 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt (-(t * b)) q3) => Cash.Proof.certify _ _ _ _ q36 q4
                                           have q40 := fun (q38 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 (-(t * b))) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ _ _ q35 (@Cash.Proof.normNeg ℝ _ q3 _ _ q32 q33) q33) q38
                                           have q42 := @Cash.Proof.mzl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                           have q43 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q5) q42
                                           have q45 := fun (q41 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q44 := (Cash.Proof.hadd _ _ _ _ _ q41 q43 (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :); (Cash.Proof.hfalse q44 :)
                                           have q48 := fun (q1 : ¬-(t * b) = q3) => have q46 := (Or.resolve_left (Or.imp q37 q40 (Cash.Proof.neCases _ _ _ q1)) q45 :); have q47 := (Cash.Proof.hadd _ _ _ _ _ q46 (@Cash.Proof.hz ℝ q5)
                                             (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :); (Cash.Proof.hfalse q47 :)
                                           exact Classical.byContradiction q48),exp_add,
      ← mul_assoc (|C| / δ), ← mul_assoc σ,← add_mul]
    exact mul_le_mul_of_nonneg_right (le.trans (by gcongr)) (exp_pos _).le
  · refine mode.imp_right (fun h w e => h w ?_)
    have := congrArg Complex.im e
    simp [z] at this
    exact this
  · exact (finite_disk K x).subset (fun w (e : z w = z i) =>
      (congrArg (‖·‖) e).trans_lt gap)
  · intro w e
    exact congrArg (toll A B) (sub_right_inj.mp e)

lemma pairs_two {i : ℝ} (hi : 0 < i) : pairs {0,i} = {(0,i)} := by
  ext ⟨x,y⟩
  simp [mem_pairs]
  constructor
  · rintro ⟨hx,hy,lt⟩; constructor <;> (first
                                        | (set_option backward.isDefEq.respectTransparency false in
                                           let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                           let q4 := Cash.Proof.pre x 1 Cash.Proof.eps
                                           have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q5
                                           let q7 := Cash.Proof.leaf ⟨0, 1, 0⟩ q4
                                           have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q6 (@Cash.Proof.azl ℝ q3 q7)
                                           have q9 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt x 0) => Cash.Proof.certify _ _ _ _ q8 q2
                                           have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                           let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                           have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q11 (@Cash.Proof.azr ℝ q3 q12)
                                           have q14 := fun (q10 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 x) => Cash.Proof.certify _ _ _ _ q13 q10
                                           have q18 := fun (q16 : x = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q8 q16
                                           have q21 := fun (q19 : x = i) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ i x _ q7 _ (@Cash.Proof.normAtom ℝ _ i) q6 (@Cash.Proof.aj ℝ _ _ q7)) q19
                                           have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                                           let q26 := Cash.Proof.pre i 1 Cash.Proof.eps
                                           have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q26) rfl
                                           have q28 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26) q12
                                           have q30 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26)
                                           have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 i) q11 q30
                                           have q32 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 hi
                                           have q33 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) q7
                                           have q34 := @Cash.Proof.cLeaf ℝ q3 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q35 := Cash.Proof.both _ _ _ _ _ _ _ q34 q5 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                           have q37 := fun (q15 : Cash.Proof.Holds Cash.Proof.Kind.gt q7) => have q25 := (fun (q22 : Cash.Proof.Holds Cash.Proof.Kind.eq q7) => have q24 := (Cash.Proof.hadd _ _ _ _ _
                                             (Cash.Proof.heqMul _ _ _ q22 q23) q15 q5 :); (Cash.Proof.hfalse q24 :) :); have q29 := (Cash.Proof.heqMul _ _ _ (Or.resolve_left (Or.imp q18 q21 hx) q25)
                                             (Cash.Proof.mulL _ _ _ _ _ _ q27 q23 q28) :); have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q29 (Cash.Proof.hadd _ _ _ _ _ q32 q15 q33) q35 :); (Cash.Proof.hfalse q36 :)
                                           have q40 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           let q45 := Cash.Proof.pre y 1 Cash.Proof.eps
                                           have q46 := @Cash.Proof.cLeaf ℝ q3 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 y) q46
                                           have q48 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q45)
                                           have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q47 q48
                                           have q51 := fun (q44 : y = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q49 q44
                                           have q54 := fun (q52 : y = i) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ i y _ _ _ (@Cash.Proof.normAtom ℝ q3 i) q47 (@Cash.Proof.aj ℝ _ _ _)) q52
                                           have q56 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q45)
                                           have q57 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ y x _ q7 _ (@Cash.Proof.normAtom ℝ q3 y) q6 (@Cash.Proof.aj ℝ _ _ q7)) lt
                                           have q59 := @Cash.Proof.cLeaf ℝ q3 q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q64 := fun (q38 : Cash.Proof.Holds Cash.Proof.Kind.gt q12) => have q42 := (fun (q39 : Cash.Proof.Holds Cash.Proof.Kind.eq q7) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q39 q38 q40) :);
                                             have q43 := (Cash.Proof.heqMul _ _ _ (Or.resolve_left (Or.imp q18 q21 hx) q42) (Cash.Proof.mulL _ _ _ _ _ _ q27 q23 q28) :); have q58 := (Cash.Proof.hadd _ _ _ _ _ q57 q38
                                             (Cash.Proof.left1 _ _ _ _ _ q40 q56) :); have q61 := (fun (q55 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q45)) =>
                                             have q60 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q55 q58 q59 :); (Cash.Proof.hfalse q60 :) :); have q62 := (Cash.Proof.hadd _ _ _ _ _ (Or.resolve_left (Or.imp q51 q54 hy) q61) q57
                                             (@Cash.Proof.right0 ℝ _ _ q7 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q59 q30) q33) :); have q63 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q43 q62 q35 :); (Cash.Proof.hfalse q63 :)
                                           have q66 := fun (q1 : ¬x = 0) => Or.elim (Or.imp q9 q14 (Cash.Proof.neCases _ _ _ q1)) q37 q64
                                           exact Classical.byContradiction q66)
                                        | (set_option backward.isDefEq.respectTransparency false in
                                           let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                           let q4 := Cash.Proof.pre y 1 Cash.Proof.eps
                                           have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 y) q5
                                           let q7 := Cash.Proof.pre i 1 Cash.Proof.eps
                                           let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                           let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q4
                                           have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 i) q6 (@Cash.Proof.aj ℝ q3 q8 q9)
                                           have q11 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt y i) => @Cash.Proof.certify _ q3 _ _ _ _ q10 q2
                                           have q13 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 i) q13
                                           let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                           let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                           have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 y) q14 (@Cash.Proof.ajs ℝ q3 q15 q16)
                                           have q18 := fun (q12 : Cash.Proof.cmp Cash.Proof.Kind.gt i y) => Cash.Proof.certify _ _ _ _ q17 q12
                                           let q20 := Cash.Proof.node q8 q9
                                           have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q6 (@Cash.Proof.azl ℝ q3 q9)
                                           have q24 := fun (q21 : y = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q22 q21
                                           have q27 := fun (q25 : y = i) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 q25
                                           have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
                                           have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                                           have q31 := Cash.Proof.mulL _ _ _ _ _ _ q29 q30 (@Cash.Proof.aj ℝ q3 q16 q15)
                                           have q32 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q33 := Cash.Proof.both _ _ _ _ _ _ _ q32 q5 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                           have q37 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q37
                                           let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)
                                           have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q38 (@Cash.Proof.azl ℝ q3 q39)
                                           have q42 := fun (q36 : x = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q40 q36
                                           have q45 := fun (q43 : x = i) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ i x q8 q39 _ (@Cash.Proof.normAtom ℝ q3 i) q38 (@Cash.Proof.ajs ℝ _ q8 q39)) q43
                                           have q47 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre x 1 Cash.Proof.eps)
                                           have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                                           have q49 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) q16
                                           have q51 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ y x q15 q39 _ (@Cash.Proof.normAtom ℝ q3 y) q38 (@Cash.Proof.ajs ℝ _ q15 q39)) lt
                                           have q52 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q53 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q8 q39) q52 (@Cash.Proof.azr ℝ _ _)
                                           have q54 := Cash.Proof.both _ _ _ _ _ _ _ q37 q32 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                           have q58 := Cash.Proof.right0 _ _ _ _ _ q37 (@Cash.Proof.azl ℝ q3 q15)
                                           have q60 := fun (q19 : Cash.Proof.Holds Cash.Proof.Kind.gt q20) => have q35 := (fun (q28 : Cash.Proof.Holds Cash.Proof.Kind.eq q20) => have q34 := (Cash.Proof.hadd _ _ _ _ _
                                             (Cash.Proof.heqMul _ _ _ q28 q31) q19 q33 :); (Cash.Proof.hfalse q34 :) :); have q56 := (fun (q46 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q39 q8)) =>
                                             have q50 := (Cash.Proof.heqMul _ _ _ q46 (Cash.Proof.mulL _ _ _ _ _ _ q48 q29 q49) :); have q55 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q50 (Cash.Proof.hadd _ _ _ _ _ q19 q51 q53) q54 :);
                                             (Cash.Proof.hfalse q55 :) :); have q57 := (Cash.Proof.heqMul _ _ _ (Or.resolve_right (Or.imp q42 q45 hx) q56) q48 :); have q59 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_right
                                             (Or.imp q24 q27 hy) q35) (Cash.Proof.hadd _ _ _ _ _ q57 q51 q58) q52 :); (Cash.Proof.hfalse q59 :)
                                           have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                           have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 i) q65 (@Cash.Proof.azr ℝ q3 q8)
                                           have q67 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q66 hi
                                           have q68 := Cash.Proof.left0 _ _ _ _ _ q32 (@Cash.Proof.azl ℝ q3 q15)
                                           have q70 := fun (q61 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q16 q15)) => have q64 := (fun (q62 : Cash.Proof.Holds Cash.Proof.Kind.eq q20) => Cash.Proof.hfalse
                                             (@Cash.Proof.hadd ℝ _ _ _ q20 _ _ q62 q61 (@Cash.Proof.both ℝ _ q8 q9 q16 q15 _ _ _ q13 q52 (@Cash.Proof.azl ℝ q3 Cash.Proof.z))) :); have q69 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                             (Or.resolve_right (Or.imp q24 q27 hy) q64) (Cash.Proof.hadd _ _ _ _ _ q61 q67 q68) q52 :); (Cash.Proof.hfalse q69 :)
                                           have q72 := fun (q1 : ¬y = i) => Or.elim (Or.imp q11 q18 (Cash.Proof.neCases _ _ _ q1)) q60 q70
                                           exact Classical.byContradiction q72))
  · rintro ⟨rfl,rfl⟩
    exact ⟨Or.inl rfl,Or.inr rfl,hi⟩

variable {K} {D H : ℝ} {A : Band} {m : ℕ}

omit [IsGalois ℚ K] in
set_option maxHeartbeats 4000000 in
lemma Shadow.listen (h : Shadow K D A m H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, ∀ c, Hue K c →
      -(B*t) ≤ blend c (kernel ℚ A refBand 0 t) (kernel K A refBand 0 t) := by
  obtain ⟨C,L,hc,hl,test⟩ := h.law (m+1) 1 (by (set_option backward.isDefEq.respectTransparency false in
                                                let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps))
                                                have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast m)) q3 q4
                                                have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 (@Cash.Rules.natNonneg ℝ q2 m)
                                                have q7 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q9 := Cash.Proof.both _ _ _ _ _ _ _ q7 q8 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast m)) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q9
                                                have q11 := @Cash.Proof.azl ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)))
                                                have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q10 q11
                                                have q14 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps))
                                                have q17 := fun (q1 : @Not (@LE.le ℝ _ 0 (Nat.cast m + 1))) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :);
                                                  have q15 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q13 (Cash.Proof.right0 _ _ _ _ _ q7 q14) :);
                                                  have q16 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q6 q15 q8 :); (Cash.Proof.hfalse q16 :)
                                                exact Classical.byContradiction q17)) zero_lt_one
  refine ⟨C+|down K A m + H + 1|,by (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1 qi2
                                     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                     have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                     have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps))
                                     have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C) q3 q4
                                     have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 hc
                                     have q7 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps))
                                     have q8 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C) (@Cash.Proof.normAtom ℝ q2 (|down K A m + H + 1|)) q7
                                     have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre C 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q11 := Cash.Proof.both _ _ _ _ _ _ _ q10 q9 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                     have q12 := @Cash.Proof.azl ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps)))
                                     have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q8 q11) q12
                                     have q15 := And.left (@Cash.Rules.abs_rule ℝ q2 (down K A m + H + 1))
                                     have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|down K A m + H + 1|)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2)
                                       (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q15
                                     have q19 := fun (q1 : ¬0 ≤ C + |down K A m + H + 1|) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q17 := (Cash.Proof.hadd _ _ _ _ _ q14 q16
                                       (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); have q18 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q6 q17 q9 :); (Cash.Proof.hfalse q18 :)
                                     exact Classical.byContradiction q19),?_⟩
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop 10] with t gt high c hue
  have pos : 0 < t := by (set_option backward.isDefEq.respectTransparency false in
                          let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                          have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q3
                          have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                          have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q4 q5
                          have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                          have q9 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) q8
                          have q10 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                          have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 10) q10
                          have q12 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                          have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q11 q12
                          have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 high
                          have q15 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                          have q16 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q9 q14 (Cash.Proof.right0 _ _ _ _ _ q10 q15)
                          have q17 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q19 := fun (q1 : ¬0 < t) => have q7 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (Cash.Proof.negLT _ _ _ q1) :); have q18 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q16 q17 :);
                            (Cash.Proof.hfalse q18 :)
                          exact Classical.byContradiction q19)
  have g : Gaps L {t} := by
    constructor
    · simpa
    · intro i hi j hj lt
      simp at hi hj; (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      let q3 := Cash.Proof.pre L 1 Cash.Proof.eps
                      have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 L) q4
                      let q6 := Cash.Proof.pre t 1 Cash.Proof.eps
                      let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                      have q8 := @Cash.Proof.ajs ℝ q2 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                      have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q5 q8
                      have q10 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q9 gt
                      let q12 := Cash.Proof.pre i 1 Cash.Proof.eps
                      have q13 := @Cash.Proof.cLeaf ℝ q2 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 i) q13
                      let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                      have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q14 (@Cash.Proof.azl ℝ q2 q15)
                      have q18 := fun (q11 : i = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q16 q11
                      have q21 := fun (q19 : i = t) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ t i q7 q15 _ (@Cash.Proof.normAtom ℝ q2 t) q14 (@Cash.Proof.ajs ℝ _ q7 q15)) q19
                      have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q12) rfl
                      have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q6) rfl
                      let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                      have q26 := @Cash.Proof.aj ℝ q2 q25 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                      let q28 := Cash.Proof.pre j 1 Cash.Proof.eps
                      have q29 := @Cash.Proof.cLeaf ℝ q2 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 j) q29
                      have q31 := @Cash.Proof.ajs ℝ q2 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q28)
                      have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q30 q31
                      have q33 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q32 hj
                      have q34 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ j i _ q15 _ (@Cash.Proof.normAtom ℝ q2 j) q14 (@Cash.Proof.ajs ℝ _ _ q15)) lt
                      have q35 := Cash.Proof.right0 _ _ _ _ _ q29 (@Cash.Proof.azl ℝ q2 q7)
                      have q36 := Cash.Proof.left1 _ _ _ _ _ q35 (@Cash.Proof.aj ℝ q2 q15 q7)
                      have q37 := @Cash.Proof.cLeaf ℝ q2 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q38 := Cash.Proof.both _ _ _ _ _ _ _ q13 q37 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q40 := fun (q22 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q15 q7)) => have q27 := (Cash.Proof.heqMul _ _ _ q22 (Cash.Proof.mulL _ _ _ _ _ _ q23 q24 q26) :);
                        have q39 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 (Cash.Proof.hadd _ _ _ _ _ q34 q33 q36) q38 :); (Cash.Proof.hfalse q39 :)
                      have q41 := @Cash.Proof.cLeaf ℝ q2 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q42 := Cash.Proof.both _ _ _ _ _ _ _ q41 q29 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ j i _ q15 _ (@Cash.Proof.normAtom ℝ q2 j) q14 (@Cash.Proof.ajs ℝ _ _ q15)) q42
                      have q44 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) q25
                      have q45 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) q25) (Cash.Proof.leaf ⟨0, 1, 0⟩ q28)
                      have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 L) q43 (Cash.Proof.right0 _ _ _ _ _ q44 q45)
                      have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q28) rfl
                      have q50 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                      have q51 := Cash.Proof.heqMul _ _ _ q33 (Cash.Proof.mulL _ _ _ _ _ _ q49 q24 q50)
                      have q53 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q54 := @Cash.Proof.cLeaf ℝ q2 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q55 := Cash.Proof.both _ _ _ _ _ _ _ q53 q54 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q57 := fun (q1 : ¬L ≤ j - i) => have q47 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q46 (Cash.Proof.negLE _ _ _ q1) :); have q48 := (Cash.Proof.hadd _ _ _ _ _ (Or.resolve_right (Or.imp q18 q21 hi) q40) q47
                        (@Cash.Proof.right0 ℝ _ _ _ q15 _ _ (@Cash.Proof.right1 ℝ _ _ q25 q15 _ _ q41 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q52 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q48 q51
                        (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q28 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                        have q56 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q10 q52 q55 :); (Cash.Proof.hfalse q56 :)
                      exact Classical.byContradiction q57)
  let f (i : ℝ) := if i = 0 then (m : ℝ) else 1
  have amount : Amount (m+1) {t} m f :=
    ⟨h.low, if_pos rfl, by simp [f,pos.ne', high_amt high], by simp [f,pos.ne,pos.ne']⟩

  specialize test g (Or.inl (by simp)) amount (fun i => if i = 0 then 1 else c)
    (fun _ _ => by split; exact hue_one K; exact hue)
  simp [energyFee,payPairs,pairs_two pos, f, pos.ne', ideal,ping,exactBand] at test
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps)
   have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q3) rfl
   have q5 := Cash.Proof.preL (|down K A m + H + 1|) _ _ _ 1 q3
   have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q5 (@Eq.refl Bool true)
   have q7 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 (Cash.Proof.pre t 1 Cash.Proof.eps)))
   have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ C _ _ _ _ (@Cash.Proof.normAtom ℝ _ C) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q2 t) (Cash.Proof.mulL _ _ _ _ _ _ q6 q4 q7)
   have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre C 1 (Cash.Proof.pre t 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q12 := @Cash.Proof.normAtom ℝ q2 (blend c (kernel ℚ A refBand 0 t) (kernel K A refBand 0 t))
   have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (blend c (kernel ℚ A refBand 0 t) (kernel K A refBand 0 t)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q14 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (blend c (kernel ℚ A refBand 0 t)
     (kernel K A refBand 0 t)) 1 Cash.Proof.eps))
   have q15 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre C 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (blend c (kernel ℚ A refBand 0 t) (kernel K A refBand 0 t)) 1 Cash.Proof.eps)))
   have q16 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q8 q11) (Cash.Proof.normNeg _ _ _ q12 q13) (Cash.Proof.left1 _ _ _ _ _ q14 q15)
   have q18 := And.left (@Cash.Rules.abs_rule ℝ q2 (down K A m + H + 1))
   have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q2 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) q18
   have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q21 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps))
   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C) q20 q21
   have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 hc
   have q24 := Cash.Proof.hadd _ _ _ _ _ q19 q23 (@Cash.Proof.aj ℝ _ _ _)
   have q25 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
   have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q20 q25
   have q27 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q26 pos
   have q28 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q24 q27 (Cash.Proof.mulL _ _ _ _ _ _ q6 q4 q7)
   have q30 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q31 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q2) (@Cash.Proof.normOne ℝ q2) q30
   have q32 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q33 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q31 q32
   have q34 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast m)) q33 q34
   have q36 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 0 m rfl (@low _ _ qi2 _ _ _ _ h)
   have q37 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (blend c (kernel ℚ A refBand 0 t) (kernel K A refBand 0 t)) 1 Cash.Proof.eps)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q37 (@Eq.refl Bool true)
   have q39 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)
   have q40 := Cash.Proof.preL (blend c (kernel ℚ A refBand 0 t) (kernel K A refBand 0 t)) _ _ _ 1 q39
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q40 (@Eq.refl Bool true)
   have q42 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (blend c (kernel ℚ A refBand 0 t) (kernel K A refBand 0 t)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (blend c (kernel ℚ A refBand 0 t)
     (kernel K A refBand 0 t)) 1 (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)))
   have q44 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)
   have q45 := Cash.Proof.preR (blend c (kernel ℚ A refBand 0 t) (kernel K A refBand 0 t)) _ _ _ 1 q44
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 (@Eq.refl Bool true)
   have q47 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast m)) q12 q46
   have q48 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (down K A m)) (@Cash.Proof.normAtom ℝ q2 H) (@Cash.Proof.aj ℝ _ _ _)
   have q49 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C) (@Cash.Proof.normAtom ℝ q2 t) q4
   have q50 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 (Cash.Proof.pre t 1 Cash.Proof.eps)))
   let q51 := Cash.Proof.pre (down K A m) 1 Cash.Proof.eps
   have q52 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q51) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 1 Cash.Proof.eps)))
   have q53 := Cash.Proof.normAdd _ _ _ _ _ q48 q49 (Cash.Proof.left1 _ _ _ _ _ q50 q52)
   have q54 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q51) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (blend c (kernel ℚ A refBand 0 t) (kernel K A refBand 0 t)) 1 (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)))
   have q55 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q51) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (blend c (kernel ℚ A refBand 0 t) (kernel K A refBand 0 t)) 1 (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps))))
     (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 1 Cash.Proof.eps)))
   have q56 := Cash.Proof.normAdd _ _ _ _ _ q53 q47 (Cash.Proof.left0 _ _ _ _ _ q54 q55)
   have q57 := Cash.Proof.normAdd _ _ _ _ _ q56 (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q58 := Cash.Proof.normSub _ _ _ _ _ q57 q20 (@Cash.Proof.azr ℝ _ _)
   have q59 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q58 test
   have q60 := Cash.Proof.normAdd _ _ _ _ _ q48 (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q61 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre H 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q62 := @Cash.Proof.cLeaf ℝ q2 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q63 := Cash.Proof.both _ _ _ _ _ _ _ q32 q62 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q64 := Cash.Proof.both _ _ _ _ _ _ _ q63 q61 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q65 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q66 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ q51)
   have q67 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ q51))
     (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre H 1 Cash.Proof.eps))
   have q68 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q65 q66) q67
   have q69 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|down K A m + H + 1|)) (Cash.Proof.normNeg _ _ _ q60 q64) q68
   have q70 := And.right (@Cash.Rules.abs_rule ℝ q2 (down K A m + H + 1))
   have q71 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q69 (And.left q70)
   have q72 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps))
   have q73 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (blend c (kernel ℚ A refBand 0 t) (kernel K A refBand 0 t)) 1 (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)))
   have q74 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (blend c (kernel ℚ A refBand 0 t) (kernel K A refBand 0 t)) 1 (Cash.Proof.pre
     (Nat.cast m) 1 Cash.Proof.eps)))
   have q75 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q32 q72) (Cash.Proof.left0 _ _ _ _ _ q62 q73) q74
   have q76 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 (Cash.Proof.pre t 1 Cash.Proof.eps)))
   have q77 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (blend c (kernel ℚ A refBand 0 t) (kernel K A refBand 0 t)) 1
     (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 (Cash.Proof.pre t 1 Cash.Proof.eps)))
   have q78 := Cash.Proof.both _ _ _ _ _ _ _ q75 (Cash.Proof.left1 _ _ _ _ _ q61 q76) q77
   have q79 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre H 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q80 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q81 := @Cash.Proof.cLeaf ℝ q2 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q82 := Cash.Proof.both _ _ _ _ _ _ _ q80 q81 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q83 := Cash.Proof.both _ _ _ _ _ _ _ q82 q79 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q84 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q60 q64) q83
   have q85 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|down K A m + H + 1|)) q84 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   have q86 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q85 (And.left (And.right q70))
   have q87 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q88 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 10) q87
   have q89 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
   have q90 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q88 q89
   have q91 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q90 high
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
   have q93 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps)
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) q93 rfl
   have q95 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
   have q96 := Cash.Proof.hmul _ _ _ _ _ q91 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q92 q94 q95)
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q51) rfl
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
   have q99 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps)
   have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q99 (@Eq.refl Bool true)
   have q101 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps))
   have q102 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ q51)
   have q103 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q98 q100 q101) q97 q102
   have q104 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q51)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) q104 rfl
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) q3 rfl
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) q5 rfl
   have q108 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps)))
   have q109 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨1, 0, 9⟩ (Cash.Proof.pre t 1 q51))
   have q110 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q106 q107 q108) q105 q109
   have q111 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ q51))
     (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre t 1 q51)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 9⟩
     (Cash.Proof.pre t 1 Cash.Proof.eps))))
   have q112 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre H 1 Cash.Proof.eps)
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q112 rfl
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (Cash.Proof.preR t _ _ _ 1 q112) rfl
   have q115 := Cash.Proof.mulR _ _ _ _ _ _ q113 q114 (@Cash.Proof.ajs ℝ _ _ _)
   have q116 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q51) (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre t 1 (Cash.Proof.pre H 1 Cash.Proof.eps)))
   have q117 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q51)
     (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre t 1 (Cash.Proof.pre H 1 Cash.Proof.eps))))
   have q118 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre H 1 Cash.Proof.eps))
   have q119 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre H 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨1, 0, 9⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
   have q120 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre t 1 q51)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre H 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)))
   have q121 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q118 q119) q120
   have q122 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ q51) (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre t 1 (Cash.Proof.pre H 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre t 1 q51)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 9⟩
     (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre H 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))))
   have q123 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q116 q117) q121 q122
   have q124 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q103 q110 q111) q115 q123
   have q125 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q86 q96 q124
   have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
   have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) q99 rfl
   have q128 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 5, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 5, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps))
   have q129 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsR ℝ q2 q51) rfl
   have q130 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre t 1 (Cash.Proof.pre H 1 Cash.Proof.eps))
   have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨5, 0, 0⟩) (⟨1, 0, 1⟩) q130 rfl
   have q132 := Cash.Proof.mulL _ _ _ _ _ _ q129 q131 (@Cash.Proof.aj ℝ _ _ _)
   have q133 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 5, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5, 0⟩ q51)
     (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre t 1 (Cash.Proof.pre H 1 Cash.Proof.eps))))
   have q134 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q126 q127 q128) q132 q133
   have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨5, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 (Cash.Proof.pre t 1 q51)) rfl
   have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨5, 0, 0⟩) (⟨1, 0, 1⟩) q93 rfl
   have q137 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) q112 rfl
   have q138 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps))
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨5, 0, 0⟩) (⟨1, 0, 1⟩) q138 (@Eq.refl Bool true)
   have q140 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 5, 0⟩ (Cash.Proof.pre H 1 Cash.Proof.eps))
   have q141 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 5, 0⟩ (Cash.Proof.pre H 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨1, 0, 1⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
   have q142 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q139 q137 q140) q136 q141
   have q143 := Cash.Proof.mulL _ _ _ _ _ _ q135 q142 (@Cash.Proof.aj ℝ _ _ _)
   have q144 := Cash.Proof.mulL _ _ _ _ _ _ q134 q143 (@Cash.Proof.aj ℝ _ _ _)
   have q145 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q125 (@Cash.Proof.hpos ℝ q2 (⟨5, 0, 0⟩) rfl) q144
   have q146 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q51) rfl
   have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
   have q148 := Cash.Proof.mulL _ _ _ _ _ _ q147 q100 (@Cash.Proof.aj ℝ _ _ _)
   have q149 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ q51)
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) q104 rfl
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) q3 rfl
   have q152 := Cash.Proof.mulL _ _ _ _ _ _ q151 q107 (@Cash.Proof.ajs ℝ _ _ _)
   have q153 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 9⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 1, 9⟩ (Cash.Proof.pre t 1 q51))
   have q154 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ q51))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 9⟩ (Cash.Proof.pre t 1 q51)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 9⟩
     (Cash.Proof.pre t 1 Cash.Proof.eps))))
   have q155 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q148 q146 q149) (Cash.Proof.mulL _ _ _ _ _ _ q152 q150 q153) q154
   have q156 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q51) (Cash.Proof.leaf ⟨0, 1, 9⟩ (Cash.Proof.pre t 1 (Cash.Proof.pre H 1 Cash.Proof.eps)))
   have q157 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q51)
     (Cash.Proof.leaf ⟨0, 1, 9⟩ (Cash.Proof.pre t 1 (Cash.Proof.pre H 1 Cash.Proof.eps))))
   have q158 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 1 Cash.Proof.eps))
   have q159 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 1, 9⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
   have q160 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 9⟩ (Cash.Proof.pre t 1 q51)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 9⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)))
   have q161 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q158 q159) q160
   have q162 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf
     ⟨1, 0, 0⟩ q51) (Cash.Proof.leaf ⟨0, 1, 9⟩ (Cash.Proof.pre t 1 (Cash.Proof.pre H 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 9⟩ (Cash.Proof.pre t 1 q51)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 9⟩
     (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 9⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))))
   have q163 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q156 q157) q161 q162
   have q164 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q112 rfl
   have q165 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (Cash.Proof.preR t _ _ _ 1 q112) rfl
   have q166 := Cash.Proof.mulR _ _ _ _ _ _ q164 q165 (@Cash.Proof.ajs ℝ _ _ _)
   have q167 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q71 q96 (Cash.Proof.mulL _ _ _ _ _ _ q155 q166 q163)
   have q168 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨5, 0, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q2 (Cash.Proof.pre t 1 q51)) rfl
   have q169 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨5, 0, 0⟩) (⟨0, 1, 1⟩) q93 rfl
   have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) q112 rfl
   have q171 := Cash.Proof.mulL _ _ _ _ _ _ q139 q170 (@Cash.Proof.aj ℝ _ _ _)
   have q172 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨5, 0, 0⟩ (Cash.Proof.pre H 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 1, 1⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
   have q173 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre t 1 q51)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨5, 0, 0⟩ (Cash.Proof.pre H 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)))
   have q174 := Cash.Proof.mulL _ _ _ _ _ _ q168 (Cash.Proof.mulL _ _ _ _ _ _ q171 q169 q172) q173
   have q175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
   have q176 := Cash.Proof.mulL _ _ _ _ _ _ q175 q127 (@Cash.Proof.aj ℝ _ _ _)
   have q177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q51) rfl
   have q178 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨5, 0, 0⟩) (⟨0, 1, 1⟩) q130 rfl
   have q179 := Cash.Proof.mulL _ _ _ _ _ _ q177 q178 (@Cash.Proof.aj ℝ _ _ _)
   have q180 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 5, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨5, 0, 0⟩ q51)
     (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre t 1 (Cash.Proof.pre H 1 Cash.Proof.eps))))
   have q181 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 5, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf
     ⟨5, 0, 0⟩ q51) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre t 1 (Cash.Proof.pre H 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre t 1 q51)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩
     (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨5, 0, 0⟩ (Cash.Proof.pre H 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))))
   have q182 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q176 q179 q180) q174 q181
   have q183 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q167 (@Cash.Proof.hpos ℝ q2 (⟨5, 0, 0⟩) rfl) q182
   have q184 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 q51) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q185 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q186 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre H 1 Cash.Proof.eps) (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
   have q187 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps)) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q188 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps)))
   have q189 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q187 q186 q188) q185 q188
   have q190 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps)))
   have q191 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
   have q192 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps) (⟨0, 5, 0⟩) (⟨0, 5, 0⟩) (⟨0, 10, 0⟩) rfl
   have q193 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 10, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps))
   have q194 := @Cash.Proof.cLeaf ℝ q2 q51 (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
   have q195 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 (Cash.Proof.pre H 1 Cash.Proof.eps)) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q196 := Cash.Proof.both _ _ _ _ _ _ _ q194 q195 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q197 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 10, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps))
   have q198 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q191 q192 q193) q196 q197
   have q199 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 10, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps)))
   have q200 := Cash.Proof.both _ _ _ _ _ _ _ q198 (Cash.Proof.both _ _ _ _ _ _ _ q184 q189 q190) q199
   have q201 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q145 q183 q200
   have q202 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |down K A m + H + 1| 1 (Cash.Proof.pre t 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q203 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (blend c (kernel ℚ A refBand 0 t) (kernel K A refBand 0 t)) 1 Cash.Proof.eps))
   have q204 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre C 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (blend c (kernel ℚ A refBand 0 t)
     (kernel K A refBand 0 t)) 1 Cash.Proof.eps))
   have q205 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q202 q203) q204
   have q206 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 10, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre C 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 1, 0⟩ (Cash.Proof.pre (blend c (kernel ℚ A refBand 0 t) (kernel K A refBand 0 t)) 1 Cash.Proof.eps)))
   have q208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9, 0, 0⟩) (⟨9, 0, 0⟩) q99 rfl
   have q209 := Cash.Proof.hmul _ _ _ _ _ q19 (@Cash.Proof.hpos ℝ q2 (⟨9, 0, 0⟩) rfl) q208
   have q210 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps) (⟨9, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 1, 0⟩) rfl
   have q211 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |down K A m + H + 1| 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre C 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 1, 0⟩ (Cash.Proof.pre (blend c (kernel ℚ A refBand 0 t) (kernel K A refBand 0 t)) 1 Cash.Proof.eps)))
   have q215 := fun (q1 : ¬-((C + |down K A m + H + 1|) * t) ≤ blend c (kernel ℚ A refBand 0 t) (kernel K A refBand 0 t)) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q29 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q17 q28 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :); have q43 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q29 (Cash.Proof.certify _ _ _ _ q35 q36) (Cash.Proof.mulR _ _ _ _ _ _ q38 q41 q42) :);
     have q207 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q17 q201 (Cash.Proof.right1 _ _ _ _ _ q205 q206) :); have q212 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q209 q207
     (Cash.Proof.right0 _ _ _ _ _ q210 q211) :); have q213 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hadd _ _ _ _ _ q59 q71 q78) q212 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q73) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q9 q203) (@Cash.Proof.aj ℝ _ _ _)) :); have q214 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q43 q213
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q13 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q214 :)
   exact Classical.byContradiction q215)

attribute [local instance] ratGal

lemma rat_frequency_ne (w : Spectrum ℚ) : w.z.im ≠ 0 := by
  intro e
  apply no_real_zero w.z.re
  have z : (w.z.re : ℂ) = w.z := Complex.ext rfl e.symm
  rw [z]
  exact w.root

set_option maxHeartbeats 4000000 in
theorem Shadow.line (h : Shadow K D A m H) : RH ℚ ∧ RH K := by
  obtain ⟨B,hb,obs⟩ := h.listen
  have dg := one_d K
  (suffices q0 : RH ℚ → RH ℚ ∧ RH K from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _
      have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q25 := @Cash.Proof.normNat ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) 2
      have q26 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) B
      have q27 := @Cash.Proof.epsL ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) B 1 (@Cash.Proof.eps ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
      have q28 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q27 rfl
      have q29 := @Cash.Proof.normMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q25 q26 q28
      have q35 := @Cash.Proof.normOne ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
      have q42 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.z ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))
      have q50 := @Cash.Proof.normZero ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
      have q51 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q50 q42
      have q52 := @Cash.Proof.azr ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
      have q53 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q35 q51 q52
      have q70 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q50 q42
      have q71 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (d K)
      have q72 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((d K)⁻¹)
      have q73 := @Cash.Proof.invOther _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((d K)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) q71 q71 q72
      have q74 := @Cash.Proof.azr ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((d K)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
      have q75 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q73 q70 q74
      have q77 := fun (q69 : 0 ≤ (d K)⁻¹) => @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ q75 q69
      have q79 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (d K) 1 (@Cash.Proof.eps ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q80 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q71 q79
      have q81 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (d K) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
      have q82 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q50 q80 q81
      have q84 := fun (q78 : d K < 0) => @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ q82 q78
      have q85 := @Cash.Rules.inv_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (d K)
      have q87 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((d K)⁻¹) 1 (@Cash.Proof.eps ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q88 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q72 q87
      have q89 := @Cash.Proof.azr ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((d K)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
      have q90 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q88 q51 q89
      have q96 := @Cash.Proof.hpos ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) rfl
      have q97 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q98 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q35 q97
      have q99 := @Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (d K) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
      have q100 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q71 q98 q99
      have q101 := @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ q100 dg
      have q102 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (d K) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
      have q103 := @Cash.Proof.right0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q97 q102
      have q104 := @Cash.Proof.hadd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q96 q101 q103
      have q105 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (d K) 1 (@Cash.Proof.eps ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q108 := fun (q68 : ¬-(d K)⁻¹ ≤ 0) => have q91 := (@Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ q90 (Cash.Proof.negLE _ _ _ q68) :); have q94 := (fun
        (q86 : @Cash.Proof.Holds ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩)
        (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((d K)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) => have q92 := (@Cash.Proof.hadd _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q86 q91 q87 :); (@Cash.Proof.hfalse _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q92 :) :); have q95 := (Or.resolve_left
        (Or.imp q77 q84 (And.left q85)) q94 :); have q106 := (@Cash.Proof.hadd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.gt _ _ _ q95 q104 q105 :);
        (@Cash.Proof.hfalse _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q106 :)
      have q110 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.eps ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
      have q111 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q50 q98 q110
      have q113 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q116 := fun (q109 : @Not (@LE.le ℝ _ 0 1)) => have q112 := (@Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ q111 (Cash.Proof.negLE _ _ _ q109) :);
        have q114 := (@Cash.Proof.hadd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q112 q96 q113 :); (@Cash.Proof.hfalse _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q114 :)
      have q117 := And.intro (Classical.byContradiction q108) (Classical.byContradiction q116)
      have q119 := @Cash.Proof.hpos ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) rfl
      have q140 := @Cash.Proof.azr ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) B 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
      have q141 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q26 q51 q140
      have q142 := @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ q141 hb
      have q155 := fun (q1 : ℝ) (q2 : ∀ (c : ℝ), Hue K c → -(B * q1) ≤ blend c (kernel ℚ A refBand 0 q1) (kernel K A refBand 0 q1)) (q3 : 0 ≤ q1) => have q7 := (@Cash.Proof.normAtom ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (kernel ℚ A refBand 0 q1) :); have q8 := (@Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
        (|kernel ℚ A refBand 0 q1|) :); have q9 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
        (|kernel ℚ A refBand 0 q1|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q10 := (@Cash.Proof.normNeg _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q8 q9 :); have q11 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (kernel ℚ A refBand 0 q1) 1 (@Cash.Proof.eps ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|kernel ℚ A refBand 0 q1|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q12 := (@Cash.Proof.normSub _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q7 q10 q11 :); have q14 := (fun (q6 : |kernel ℚ A refBand 0 q1| = kernel ℚ A refBand 0 q1) => @Cash.Proof.certify _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.eq _ _ _ q12 q6 :); have q16 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (kernel ℚ A refBand 0 q1) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :);
        have q17 := (@Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q7 q16 :); have q18 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
        (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (kernel ℚ A refBand 0 q1) 1
        (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|kernel ℚ A refBand 0 q1|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q19 := (@Cash.Proof.normSub _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q17 q10 q18 :); have q21 := (fun (q15 : |kernel ℚ A refBand 0 q1| = -kernel ℚ A refBand 0 q1) => @Cash.Proof.certify _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.eq _ _ _ q19 q15 :); have q22 := (@Cash.Rules.abs_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
        (kernel ℚ A refBand 0 q1) :); have q23 := (Or.imp q14 q21 (And.right (And.right (And.right q22))) :); have q30 := (@Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q1 :);
        have q31 := (@Cash.Proof.epsL ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q1 1 (@Cash.Proof.eps ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) :); have q32 := (@Cash.Proof.preL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) B _ _ _ 1 q31 :); have q33 := (@Cash.Proof.mLeaf _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q32 rfl :); have q34 := (@Cash.Proof.normMul _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q29 q30 q33 :); have q36 := (@Cash.Proof.epsL ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (kernel ℚ A refBand 0 q1) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) :); have q37 := (@Cash.Proof.mLeaf _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 (@Eq.refl Bool true) :); have q38 := (@Cash.Proof.normMul _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q35 q7 q37 :); have q39 := (@Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (kernel ℚ A refBand 0 q1) 1 (@Cash.Proof.eps ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) B 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q1 1 (@Cash.Proof.eps ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q40 := (@Cash.Proof.normAdd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q38 q34 q39 :);
        have q41 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) B 1 (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q1 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl :); have q43 := (@Cash.Proof.both _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q41 q16 q42 :); have q44 := (@Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q40 q43 :);
        have q45 := (@Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|kernel ℚ A refBand 0 q1|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (kernel ℚ A refBand 0 q1) 1 (@Cash.Proof.eps ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q46 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 2, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) B 1 (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q1 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (kernel ℚ A refBand 0 q1) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|kernel ℚ A refBand 0 q1|) 1 (@Cash.Proof.eps ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q47 := (@Cash.Proof.right1 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q45 q46 :);
        have q48 := (@Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q8 q44 q47 :); have q54 := (@Cash.Proof.normMul _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q53 q7 q37 :); have q55 := (@Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (kernel K A refBand 0 q1) :);
        have q56 := (@Cash.Proof.mzl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (kernel K A refBand 0 q1) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q57 := (@Cash.Proof.normMul _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q50 q55 q56 :); have q58 := (@Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (kernel ℚ A refBand 0 q1) 1 (@Cash.Proof.eps ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q59 := (@Cash.Proof.normAdd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q57 q54 q58 :);
        have q60 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) B 1 (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q1 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have q61 := (@Cash.Proof.cLeaf ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) B 1 (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q1 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q62 := (@Cash.Proof.mLeaf _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl :); have q63 := (@Cash.Proof.normMul _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q26 q30 q62 :); have q64 := (@Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q63 q61 :);
        have q65 := (@Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q64 q60 :); have q66 := (@Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
        (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (kernel ℚ A refBand 0 q1) 1
        (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) B 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q1 1 (@Cash.Proof.eps ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q67 := (@Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q59 q65 q66 :);
        have q118 := (@Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ q67 (q2 _ q117) :); have q120 := (@Cash.Proof.epsR ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) B 1 (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q1 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q121 := (@Cash.Proof.mLeaf _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q120 rfl :); have q122 := (@Cash.Proof.epsR ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
        (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (kernel ℚ A refBand 0 q1) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) :);
        have q123 := (@Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q122 (@Eq.refl Bool true) :); have q124 := (@Cash.Proof.aj ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) B 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q1 1 (@Cash.Proof.eps ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (kernel ℚ A refBand 0 q1) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q125 := (@Cash.Proof.mulL _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ q121 q123 q124 :); have q126 := (@Cash.Proof.hmul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q118 q119 q125 :);
        have q127 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) B 1 (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q1 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl :); have q128 := (@Cash.Proof.aLeaf ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (kernel ℚ A refBand 0 q1) 1 (@Cash.Proof.eps ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl :); have q129 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
        (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (kernel ℚ A refBand 0 q1) 1
        (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|kernel ℚ A refBand 0 q1|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q130 := (@Cash.Proof.left0 _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q128 q129 :); have q131 := (@Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (kernel ℚ A refBand 0 q1) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|kernel ℚ A refBand 0 q1|) 1 (@Cash.Proof.eps ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q132 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q127 q130 q131 :);
        have q134 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (kernel ℚ A refBand 0 q1) 1
        (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have q135 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
        (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|kernel ℚ A refBand 0 q1|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩)
        (⟨1, 0, 0⟩) rfl :); have q136 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q134 q135 q42 :); have q143 := (@Cash.Proof.azr ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q1 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q144 := (@Cash.Proof.normSub _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q30 q51 q143 :); have q145 := (@Cash.Proof.certify _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ q144 q3 :); have q146 := (@Cash.Proof.hmul _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q142 q145 q62 :); have q147 := (@Cash.Proof.hmul _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ _ q146 q119 q121 :); have q148 := (@Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
        (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (kernel ℚ A refBand 0 q1) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|kernel ℚ A refBand 0 q1|) 1 (@Cash.Proof.eps ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q149 := (@Cash.Proof.left0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q127 q148 :);
        have q151 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q16 q135 q42 :); have q154 := (fun (q4 : ¬|kernel ℚ A refBand 0 q1| ≤ 1 * kernel ℚ A refBand 0 q1 + 2 * B * q1) =>
        have q49 := (@Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ q48 (@Cash.Proof.negLE ℝ _ _ _ q4) :); have q133 := (@Cash.Proof.hadd _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.ge _ _ _ q49 q126 q132 :); have q139 := (fun (q24 : @Cash.Proof.Holds ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.eq (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (kernel ℚ A refBand 0 q1) 1 (@Cash.Proof.eps ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|kernel ℚ A refBand 0 q1|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) => have q137 := (@Cash.Proof.hadd _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.gt _ _ _ q24 q133 q136 :); (@Cash.Proof.hfalse _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q137 :) :);
        have q150 := (@Cash.Proof.hadd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.ge _ _ _ q49 q147 q149 :); have q152 := (@Cash.Proof.hadd _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_right q23 q139) q150 q151 :); (@Cash.Proof.hfalse _
        ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q152 :) :); (Classical.byContradiction q154 :)
      have q156 := @id (∀ (a : ℝ), a ∈ {x | x ∈ {x | ∀ (c : ℝ), Hue K c → -(B * x) ≤ blend c (kernel ℚ A refBand 0 x)
                                                   (kernel K A refBand 0 x)} → x ∈ {x | x ∈ {x | 0 ≤ x} → x ∈ {x | |kernel ℚ A refBand 0 x| ≤ 1 * kernel ℚ A refBand 0 x + 2 * B * x}}}) q155
      have q157 := mp_mem (@eventually_ge_atTop ℝ instPreorder 0) (mp_mem obs (@univ_mem' _ atTop _ q156))
      have q158 := @line_test _ _ Rat.numberField ratGal _ _ _ _ q157 (@Or.inr _ _ rat_frequency_ne)
      exact q0 q158); intro rat)
  refine ⟨rat, ?_⟩
  let E := envelope ℚ D
  apply line_test K A refBand 0 (d K * B + (d K+1)*E) _ (.inl rfl)
  filter_upwards [obs,eventually_ge_atTop 1] with t g tp
  set x := kernel ℚ A refBand 0 t
  set y := kernel K A refBand 0 t
  have q : |x| ≤ E := envelope_bound ℚ h.shelf (shelf_ref h.shelf.large) (.inr rat)
  have lo : -(B*t) ≤ y := by simpa [blend] using g 1 (hue_one K)
  have hi : y ≤ d K * B * t + (d K+1)*x := by
    have a : -(B*t) ≤ blend (-(d K)⁻¹) x y := g _ ⟨le_rfl,by (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qqi1 qqi2 _
                                                              let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                              have qq5 := fun (qq2 : 0 ≤ (d K)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _
                                                                (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                                                                (@Cash.Proof.azr ℝ _ _)) qq2
                                                              let qq7 := Cash.Proof.pre (d K) 1 Cash.Proof.eps
                                                              have qq8 := @Cash.Proof.cLeaf ℝ qq3 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have qq9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (d K)) qq8
                                                              have qq10 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq7)
                                                              have qq11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) qq9 qq10
                                                              have qq13 := fun (qq6 : d K < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq11 qq6
                                                              have qq14 := Or.imp qq5 qq13 (And.left (@Cash.Rules.inv_rule ℝ qq3 (d K)))
                                                              have qq16 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have qq17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq3) qq16
                                                              have qq18 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (d K)⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have qq19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 ((d K)⁻¹)) qq18
                                                              have qq20 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (d K)⁻¹ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                              have qq25 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq7)
                                                              have qq26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (d K)) qq17 (@Cash.Proof.ajs ℝ _ _ _)) dg
                                                              have qq27 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl) qq26 (Cash.Proof.right0 _ _ _ _ _ qq16 qq25)
                                                              have qq28 := @Cash.Proof.cLeaf ℝ qq3 qq7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have qq30 := fun (qq1 : ¬-(d K)⁻¹ ≤ 1) => have qq21 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq19 qq17 qq20) (Cash.Proof.negLE _ _ _ qq1) :);
                                                                have qq22 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl) qq21 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ qq16 (@Cash.Proof.azl ℝ _ _)) :); have qq24 := (fun
                                                                (qq15 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K)⁻¹ 1 Cash.Proof.eps))) =>
                                                                have qq23 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq15 qq22 qq18 :); (Cash.Proof.hfalse qq23 :) :); have qq29 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                                                (Or.resolve_left qq14 qq24) qq27 qq28 :); (Cash.Proof.hfalse qq29 :)
                                                              exact Classical.byContradiction qq30)⟩
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 _
     let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let qq3 := kernel K A refBand 0 t
     let qq4 := Cash.Proof.pre (d K)⁻¹ 1 Cash.Proof.eps
     have qq5 := @Cash.Proof.cLeaf ℝ qq2 qq4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 ((d K)⁻¹)) qq5
     have qq7 := Cash.Proof.preR qq3 _ _ _ 1 (@Cash.Proof.epsR ℝ qq2 qq4)
     have qq8 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq7 rfl
     have qq9 := Cash.Proof.normMul _ _ _ _ _ qq6 (@Cash.Proof.normAtom ℝ qq2 qq3) qq8
     let qq10 := kernel ℚ A refBand 0 t
     have qq11 := @Cash.Proof.cLeaf ℝ qq2 qq4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq12 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq4)
     have qq13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq2) (Cash.Proof.normNeg _ _ _ qq6 qq11) qq12
     let qq14 := Cash.Proof.pre qq10 1 Cash.Proof.eps
     have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq14) (@Eq.refl Bool true)
     have qq16 := Cash.Proof.preR qq10 _ _ _ 1 (@Cash.Proof.epsR ℝ qq2 qq4)
     have qq17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq16 rfl
     let qq18 := Cash.Proof.pre qq10 1 qq4
     have qq19 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq14) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq18)
     have qq20 := Cash.Proof.normMul _ _ _ _ _ qq13 (@Cash.Proof.normAtom ℝ qq2 qq10) (Cash.Proof.mulL _ _ _ _ _ _ qq15 qq17 qq19)
     have qq21 := Cash.Proof.normAdd _ _ _ _ _ qq9 qq20 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have qq22 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre t 1 Cash.Proof.eps)
     have qq23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL B _ _ _ 1 qq22) rfl
     have qq24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 B) (@Cash.Proof.normAtom ℝ qq2 t) qq23
     let qq25 := Cash.Proof.pre B 1 (Cash.Proof.pre t 1 Cash.Proof.eps)
     have qq26 := @Cash.Proof.cLeaf ℝ qq2 qq25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq27 := @Cash.Proof.cLeaf ℝ qq2 qq25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq28 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ qq24 qq26) qq27
     have qq29 := Cash.Proof.normSub _ _ _ _ _ qq21 qq28 (@Cash.Proof.ajs ℝ _ _ _)
     have qq30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq29 a
     have qq31 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq2) qq31
     let qq33 := Cash.Proof.pre (d K) 1 Cash.Proof.eps
     have qq34 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq33) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have qq35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (d K)) qq32 qq34
     have qq36 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq35 dg
     have qq37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq25) rfl
     have qq38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq14) rfl
     have qq39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq18) (@Eq.refl Bool true)
     let qq40 := Cash.Proof.pre qq3 1 qq4
     have qq41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq40) (@Eq.refl Bool true)
     let qq42 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq18
     let qq43 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq40
     have qq44 := Cash.Proof.mulR _ _ _ _ _ _ qq39 qq41 (@Cash.Proof.aj ℝ qq2 qq42 qq43)
     let qq45 := Cash.Proof.node qq42 qq43
     let qq46 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq14
     have qq47 := Cash.Proof.mulR _ _ _ _ _ _ qq44 qq38 (@Cash.Proof.aj ℝ qq2 qq45 qq46)
     have qq48 := Cash.Proof.mulR _ _ _ _ _ _ qq37 qq47 (@Cash.Proof.aj ℝ _ _ _)
     have qq49 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ qq2 qq18)
     have qq50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq49 (@Eq.refl Bool true)
     have qq51 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ qq2 qq40)
     have qq52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq51 (@Eq.refl Bool true)
     let qq53 := Cash.Proof.pre (d K) 1 qq18
     let qq54 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq53
     let qq55 := Cash.Proof.pre (d K) 1 qq40
     let qq56 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq55
     have qq57 := Cash.Proof.mulR _ _ _ _ _ _ qq50 qq52 (@Cash.Proof.aj ℝ qq2 qq54 qq56)
     have qq58 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ qq2 qq14)
     have qq59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq58 (@Eq.refl Bool true)
     let qq60 := Cash.Proof.node qq54 qq56
     let qq61 := Cash.Proof.pre (d K) 1 qq14
     let qq62 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq61
     have qq63 := Cash.Proof.mulR _ _ _ _ _ _ qq57 qq59 (@Cash.Proof.aj ℝ qq2 qq60 qq62)
     have qq64 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ qq2 qq25)
     have qq65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq64 rfl
     let qq66 := Cash.Proof.pre (d K) 1 qq25
     let qq67 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq66
     have qq68 := @Cash.Proof.ajs ℝ qq2 qq67 (Cash.Proof.node qq60 qq62)
     let qq69 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq25
     let qq70 := Cash.Proof.node qq69 qq62
     have qq71 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq2 qq69 qq62) (@Cash.Proof.aj ℝ qq2 qq60 qq70)
     let qq72 := Cash.Proof.node qq42 qq67
     have qq73 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq2 qq42 qq67) (@Cash.Proof.aj ℝ qq2 qq72 qq43)
     let qq74 := Cash.Proof.node qq72 qq43
     have qq75 := Cash.Proof.left0 _ _ _ _ _ qq73 (@Cash.Proof.aj ℝ qq2 qq74 qq46)
     have qq76 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.node qq60 qq70) (Cash.Proof.node qq74 qq46)
     have qq77 := Cash.Proof.mulL _ _ _ _ _ _ qq48 (Cash.Proof.mulR _ _ _ _ _ _ qq65 qq63 qq68) (Cash.Proof.both _ _ _ _ _ _ _ qq71 qq75 qq76)
     have qq78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq2 qq53) (@Eq.refl Bool true)
     have qq79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq2 qq55) (@Eq.refl Bool true)
     let qq80 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq53
     let qq81 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq55
     have qq82 := Cash.Proof.mulL _ _ _ _ _ _ qq78 qq79 (@Cash.Proof.aj ℝ qq2 qq80 qq81)
     have qq83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq2 qq25) rfl
     have qq84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq2 qq61) (@Eq.refl Bool true)
     let qq85 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq25
     let qq86 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq61
     have qq87 := Cash.Proof.mulL _ _ _ _ _ _ qq83 qq84 (@Cash.Proof.aj ℝ qq2 qq85 qq86)
     have qq88 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.node qq80 qq81) (Cash.Proof.node qq85 qq86)
     have qq89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq2 qq40) (@Eq.refl Bool true)
     have qq90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq2 qq18) (@Eq.refl Bool true)
     have qq91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq2 qq66) (@Eq.refl Bool true)
     let qq92 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq18
     let qq93 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq66
     have qq94 := Cash.Proof.mulL _ _ _ _ _ _ qq90 qq91 (@Cash.Proof.aj ℝ qq2 qq92 qq93)
     let qq95 := Cash.Proof.node qq92 qq93
     let qq96 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq40
     have qq97 := Cash.Proof.mulL _ _ _ _ _ _ qq94 qq89 (@Cash.Proof.aj ℝ qq2 qq95 qq96)
     have qq98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq2 qq14) (@Eq.refl Bool true)
     let qq99 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq14
     have qq100 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.node qq95 qq96) qq99
     have qq101 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq82 qq87 qq88) (Cash.Proof.mulL _ _ _ _ _ _ qq97 qq98 qq100) (@Cash.Proof.aj ℝ _ _ _)
     have qq102 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq36 qq30 qq77) (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 1⟩) rfl) qq101
     have qq103 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre B 1 Cash.Proof.eps)
     have qq104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 qq103) rfl
     have qq105 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (d K)) (@Cash.Proof.normAtom ℝ qq2 B) qq104
     have qq106 := Cash.Proof.preL (d K) _ _ _ 1 (Cash.Proof.preL B _ _ _ 1 qq22)
     have qq107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq106 rfl
     have qq108 := @Cash.Proof.normMul ℝ _ (d K * B) t (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 (Cash.Proof.pre B 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) qq67 qq105
       (@Cash.Proof.normAtom ℝ qq2 t) qq107
     have qq109 := Cash.Proof.normAdd _ _ _ _ _ qq108 (@Cash.Proof.normMul ℝ _ _ qq10 _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (d K)) (@Cash.Proof.normOne ℝ qq2) (@Cash.Proof.ajs ℝ _ _ _))
       (@Cash.Proof.normAtom ℝ qq2 qq10) (@Cash.Proof.mulL ℝ _ _ _ _ _ qq62 _ qq15 qq59 (@Cash.Proof.ajs ℝ _ _ qq62))) (@Cash.Proof.right1 ℝ _ qq62 _ qq67 _ _ (@Cash.Proof.aj ℝ _ qq67 _) (@Cash.Proof.aj ℝ _ qq62 _))
     have qq110 := @Cash.Proof.cLeaf ℝ qq2 qq61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq111 := @Cash.Proof.cLeaf ℝ qq2 qq66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq112 := @Cash.Proof.cLeaf ℝ qq2 qq14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq113 := @Cash.Proof.both ℝ _ qq67 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq14) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq66) qq46 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq111 qq112 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
     have qq114 := Cash.Proof.both _ _ _ _ _ _ _ qq110 qq113 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
     have qq115 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 qq3) (Cash.Proof.normNeg _ _ _ qq109 qq114) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ qq46 _ _ _ (@Cash.Proof.ajs ℝ _ _ qq46)
       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have qq117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq2 qq61) rfl
     have qq118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq2 qq66) rfl
     let qq119 := Cash.Proof.pre qq3 1 Cash.Proof.eps
     have qq120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq2 qq119) (@Eq.refl Bool true)
     let qq121 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq119
     have qq122 := Cash.Proof.mulL _ _ _ _ _ _ qq98 qq120 (@Cash.Proof.aj ℝ qq2 qq99 qq121)
     let qq123 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq66
     let qq124 := Cash.Proof.node qq99 qq121
     have qq125 := Cash.Proof.mulL _ _ _ _ _ _ qq118 qq122 (@Cash.Proof.aj ℝ qq2 qq123 qq124)
     let qq126 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq61
     have qq127 := @Cash.Proof.aj ℝ qq2 qq126 (Cash.Proof.node qq123 qq124)
     have qq130 := @Cash.Proof.cLeaf ℝ qq2 qq33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq131 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 (d K)) qq130
     let qq132 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq33
     have qq133 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) qq131 (@Cash.Proof.azl ℝ qq2 qq132)
     have qq135 := fun (qq129 : d K = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq133 qq129
     have qq137 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (d K)) (@Cash.Proof.normAtom ℝ qq2 (d K)) (@Cash.Proof.normAtom ℝ qq2 ((d K)⁻¹))
     have qq138 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ qq2 qq4)
     have qq139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq138 rfl
     have qq140 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (d K)) qq137 qq139
     have qq141 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (d K) 1 qq4) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq142 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq2) (Cash.Proof.normNeg _ _ _ qq140 qq141) (@Cash.Proof.aj ℝ _ _ _)
     have qq144 := fun (qq136 : d K * (d K)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq142 qq136
     have qq145 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq2 (d K)))
     have qq147 := @Cash.Proof.cLeaf ℝ qq2 qq33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq148 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq33)
     have qq149 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 0⟩) rfl) qq36 (Cash.Proof.right0 _ _ _ _ _ qq31 qq148)
     have qq151 := fun (qq146 : Cash.Proof.Holds Cash.Proof.Kind.eq qq132) => have qq150 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq146 qq149 qq147 :); (Cash.Proof.hfalse qq150 :)
     have qq152 := Or.resolve_left (Or.imp qq135 qq144 (And.right (And.right qq145))) qq151
     have qq153 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR ℝ qq2 qq4)
     have qq154 := Cash.Proof.preL (d K) _ _ _ 1 (Cash.Proof.preR B _ _ _ 1 qq153)
     have qq155 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq154 (@Eq.refl Bool true)
     have qq156 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 qq7) (@Eq.refl Bool true)
     let qq157 := Cash.Proof.pre (d K) 1 (Cash.Proof.pre B 1 (Cash.Proof.pre t 1 qq4))
     let qq158 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq157
     have qq159 := Cash.Proof.mulR _ _ _ _ _ _ qq155 qq156 (@Cash.Proof.ajs ℝ qq2 qq158 qq56)
     have qq160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq25) rfl
     have qq161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq119) (@Eq.refl Bool true)
     let qq162 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq25
     let qq163 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq119
     have qq164 := Cash.Proof.mulR _ _ _ _ _ _ qq160 qq161 (@Cash.Proof.aj ℝ qq2 qq162 qq163)
     have qq165 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.node qq56 qq162) (Cash.Proof.node qq158 qq163)
     have qq166 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq2 qq162 qq56) (@Cash.Proof.ajs ℝ qq2 qq163 qq158) qq165
     have qq167 := Cash.Proof.heqMul _ _ _ qq152 (Cash.Proof.mulL _ _ _ _ _ _ qq164 qq159 qq166)
     have qq168 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq2 qq55) rfl
     have qq169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq2 qq25) rfl
     let qq170 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq55
     have qq171 := Cash.Proof.mulL _ _ _ _ _ _ qq168 qq169 (@Cash.Proof.aj ℝ qq2 qq170 qq85)
     have qq172 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq2 qq157) (@Eq.refl Bool true)
     have qq173 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq2 qq119) rfl
     let qq174 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq157
     let qq175 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq119
     have qq176 := Cash.Proof.mulL _ _ _ _ _ _ qq172 qq173 (@Cash.Proof.aj ℝ qq2 qq174 qq175)
     have qq177 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.node qq170 qq85) (Cash.Proof.node qq174 qq175)
     have qq178 := Cash.Proof.heqMul _ _ _ qq167 (Cash.Proof.mulL _ _ _ _ _ _ qq171 qq176 qq177)
     have qq179 := @Cash.Proof.cLeaf ℝ qq2 qq119 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have qq180 := @Cash.Proof.left1 ℝ _ qq99 qq121 qq175 Cash.Proof.z qq99 qq179 (@Cash.Proof.azr ℝ qq2 qq99)
     let qq181 := Cash.Proof.node qq174 qq99
     have qq182 := @Cash.Proof.right1 ℝ _ qq174 qq175 qq124 qq99 qq181 qq180 (@Cash.Proof.aj ℝ qq2 qq174 qq99)
     have qq183 := Cash.Proof.left1 _ _ _ _ _ qq182 (@Cash.Proof.aj ℝ qq2 qq123 qq181)
     let qq184 := Cash.Proof.node qq85 qq126
     have qq185 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq2 qq126 qq85) (@Cash.Proof.aj ℝ qq2 qq170 qq184)
     have qq186 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.node qq170 qq184) (Cash.Proof.node qq123 qq181)
     have qq190 := fun (qq188 : 0 < (d K)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ qq137 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) qq188
     have qq193 := fun (qq191 : d K ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq133 qq191
     have qq196 := fun (qq194 : Cash.Proof.Holds Cash.Proof.Kind.ge qq132) => have qq195 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq194 qq149 qq147 :); (Cash.Proof.hfalse qq195 :)
     have qq197 := Or.resolve_right (Or.imp qq190 qq193 (And.left qq145)) qq196
     have qq198 := Cash.Proof.preL qq10 _ _ _ 1 (@Cash.Proof.epsL ℝ qq2 qq4)
     have qq199 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 qq198) (@Eq.refl Bool true)
     have qq200 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ qq2 qq4)
     have qq201 := Cash.Proof.preL (d K) _ _ _ 1 (Cash.Proof.preL B _ _ _ 1 qq200)
     have qq202 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq201 (@Eq.refl Bool true)
     have qq203 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq198 rfl
     have qq204 := Cash.Proof.preL qq3 _ _ _ 1 (@Cash.Proof.epsL ℝ qq2 qq4)
     have qq205 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq204 rfl
     have qq206 := @Cash.Proof.mulL ℝ _ qq46 qq163 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq4) qq42 qq43 qq45 qq203 qq205 (@Cash.Proof.aj ℝ qq2 qq42 qq43)
     have qq207 := Cash.Proof.mulL _ _ _ _ _ _ qq202 qq206 (@Cash.Proof.ajs ℝ qq2 qq158 qq45)
     have qq208 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq53) (Cash.Proof.node qq45 qq158)
     have qq210 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq2 qq53) rfl
     have qq211 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq2 qq157) rfl
     have qq212 := Cash.Proof.mulL _ _ _ _ _ _ qq90 qq89 (@Cash.Proof.aj ℝ qq2 qq92 qq96)
     let qq213 := Cash.Proof.node qq92 qq96
     let qq214 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq157
     have qq215 := Cash.Proof.mulL _ _ _ _ _ _ qq212 qq211 (@Cash.Proof.aj ℝ qq2 qq213 qq214)
     let qq216 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq53
     have qq217 := @Cash.Proof.aj ℝ qq2 qq216 (Cash.Proof.node qq213 qq214)
     let qq219 := Cash.Proof.node qq216 qq170
     have qq220 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq2 qq170 qq216) (@Cash.Proof.aj ℝ qq2 qq219 qq184)
     have qq221 := @Cash.Proof.cLeaf ℝ qq2 qq157 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have qq222 := @Cash.Proof.left0 ℝ _ qq174 qq99 qq214 Cash.Proof.z qq99 qq221 (@Cash.Proof.azl ℝ qq2 qq99)
     let qq223 := Cash.Proof.node qq92 qq123
     have qq224 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq2 qq123 qq92) (@Cash.Proof.aj ℝ qq2 qq223 qq96)
     let qq225 := Cash.Proof.node qq223 qq96
     have qq226 := Cash.Proof.both _ _ _ _ _ _ _ qq224 qq222 (@Cash.Proof.aj ℝ qq2 qq225 qq99)
     have qq227 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.node qq219 qq184) (Cash.Proof.node qq225 qq99)
     have qq229 := @Cash.Proof.aLeaf ℝ qq2 qq18 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
     have qq230 := @Cash.Proof.cLeaf ℝ qq2 qq66 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have qq231 := @Cash.Proof.both ℝ _ qq92 qq93 qq92 qq123 qq42 Cash.Proof.z qq42 qq229 qq230 (@Cash.Proof.azr ℝ qq2 qq42)
     have qq232 := @Cash.Proof.aLeaf ℝ qq2 qq40 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
     have qq233 := @Cash.Proof.both ℝ _ qq95 qq96 qq223 qq96 qq42 qq43 qq45 qq231 qq232 (@Cash.Proof.aj ℝ qq2 qq42 qq43)
     have qq234 := @Cash.Proof.aLeaf ℝ qq2 qq14 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
     have qq235 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq95 qq96) qq99 qq225 qq99 qq45 qq46 (Cash.Proof.node qq45 qq46) qq233 qq234 (@Cash.Proof.aj ℝ qq2 qq45 qq46)
     have qq236 := @Cash.Proof.cLeaf ℝ qq2 qq53 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have qq237 := @Cash.Proof.cLeaf ℝ qq2 qq55 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have qq238 := @Cash.Proof.both ℝ _ qq80 qq81 qq216 qq170 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq236 qq237 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
     have qq239 := @Cash.Proof.aLeaf ℝ qq2 qq25 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
     have qq240 := @Cash.Proof.cLeaf ℝ qq2 qq61 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have qq241 := @Cash.Proof.both ℝ _ qq85 qq86 qq85 qq126 qq69 Cash.Proof.z qq69 qq239 qq240 (@Cash.Proof.azr ℝ qq2 qq69)
     have qq242 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq80 qq81) (Cash.Proof.node qq85 qq86) qq219 qq184 Cash.Proof.z qq69 qq69 qq238 qq241 (@Cash.Proof.azl ℝ qq2 qq69)
     have qq243 := @Cash.Proof.aj ℝ qq2 qq69 (Cash.Proof.node qq45 qq46)
     have qq245 := @Cash.Proof.cLeaf ℝ qq2 qq18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq246 := @Cash.Proof.cLeaf ℝ qq2 qq40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq247 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ qq18) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq40) qq42 qq43 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq245 qq246 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
     have qq248 := Cash.Proof.both _ _ _ _ _ _ _ qq247 qq112 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
     have qq249 := Cash.Proof.both _ _ _ _ _ _ _ qq26 qq248 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
     have qq251 := fun (qq1 : ¬y ≤ d K * B * t + (d K + 1) * x) => have qq116 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq115 (@Cash.Proof.negLE ℝ _ y _ qq1) :); have qq128 := (Cash.Proof.hmul _ _ _ _ _ qq116 (@Cash.Proof.hpos ℝ qq2
       (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq117 qq125 qq127) :); have qq187 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq128 qq178 (Cash.Proof.both _ _ _ _ _ _ _ qq185 qq183 qq186) :);
       have qq209 := (Cash.Proof.hmul _ _ _ _ _ qq116 qq197 (Cash.Proof.mulL _ _ _ _ _ _ qq199 qq207 qq208) :); have qq218 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ qq209 (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 1⟩) rfl)
       (Cash.Proof.mulL _ _ _ _ _ _ qq210 qq215 qq217) :); have qq228 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq187 qq218 (Cash.Proof.both _ _ _ _ _ _ _ qq220 qq226 qq227) :);
       have qq244 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq102 qq228 (Cash.Proof.both _ _ _ _ _ _ _ qq242 qq235 qq243) :); have qq250 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq30 qq244 qq249 :);
       (Cash.Proof.hfalse qq250 :)
     exact Classical.byContradiction qq251)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2 _
   let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have qq3 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 Cash.Proof.eps) rfl
   have qq4 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq2 (⟨2, 0, 0⟩) rfl) qq3
   have qq5 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq2) qq5
   have qq7 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have qq8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (d K)) qq6 qq7
   have qq9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq8 dg
   have qq10 := @Cash.Proof.aLeaf ℝ qq2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq11 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 Cash.Proof.eps))
   have qq12 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq4 qq9 (Cash.Proof.right0 _ _ _ _ _ qq10 qq11)
   let qq13 := kernel ℚ A refBand 0 t
   let qq14 := Cash.Proof.pre |qq13| 1 Cash.Proof.eps
   have qq15 := @Cash.Proof.cLeaf ℝ qq2 qq14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 (|qq13|)) qq15
   let qq17 := Cash.Proof.pre (envelope ℚ D) 1 Cash.Proof.eps
   let qq18 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq17
   let qq19 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq14
   have qq20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (envelope ℚ D)) qq16 (@Cash.Proof.ajs ℝ qq2 qq18 qq19)
   have qq21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq20 q
   have qq22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (|qq13|)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (And.left (@Cash.Rules.abs_rule ℝ qq2 qq13))
   have qq23 := Cash.Proof.hadd _ _ _ _ _ qq21 qq22 (@Cash.Proof.left0 ℝ _ qq19 qq18 _ _ qq18 (@Cash.Proof.cLeaf ℝ _ qq14 _ _ rfl) (@Cash.Proof.azl ℝ _ qq18))
   have qq24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq17) rfl
   have qq25 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ qq2 qq17)
   have qq26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq25 rfl
   let qq27 := Cash.Proof.pre (d K) 1 qq17
   let qq28 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq27
   have qq29 := Cash.Proof.mulL _ _ _ _ _ _ qq24 qq26 (@Cash.Proof.ajs ℝ qq2 qq18 qq28)
   have qq30 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq12 qq23 qq29
   have qq31 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre t 1 Cash.Proof.eps)
   have qq32 := Cash.Proof.preL (d K) _ _ _ 1 (Cash.Proof.preL (envelope ℚ D) _ _ _ 1 qq31)
   have qq33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq32 rfl
   have qq34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (envelope ℚ D) _ _ _ 1 qq31) rfl
   have qq35 := Cash.Proof.mulL _ _ _ _ _ _ qq33 qq34 (@Cash.Proof.aj ℝ _ _ _)
   have qq36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq27) (@Eq.refl Bool true)
   have qq37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq17) rfl
   let qq38 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq27
   have qq39 := @Cash.Proof.aj ℝ qq2 qq38 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq17)
   let qq40 := Cash.Proof.pre (envelope ℚ D) 1 (Cash.Proof.pre t 1 Cash.Proof.eps)
   let qq41 := Cash.Proof.pre (d K) 1 qq40
   let qq42 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq41
   let qq43 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq40
   let qq44 := Cash.Proof.node qq42 qq43
   have qq45 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.node qq38 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq17)) qq44
   have qq46 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq36 qq37 qq39) qq35 qq45
   have qq47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ t _ _ _ _ (@Cash.Proof.normAtom ℝ _ t) qq6 (@Cash.Proof.ajs ℝ _ _ _)) tp
   have qq48 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq30 qq47 qq46
   let qq49 := kernel K A refBand 0 t
   have qq50 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre B 1 Cash.Proof.eps)
   have qq51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 qq50) rfl
   have qq52 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (d K)) (@Cash.Proof.normAtom ℝ qq2 B) qq51
   have qq53 := Cash.Proof.normAdd _ _ _ _ _ qq52 (@Cash.Proof.normMul ℝ _ _ _ _ qq18 _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (d K)) (@Cash.Proof.normOne ℝ qq2) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ qq2
     (envelope ℚ D)) qq29) (@Cash.Proof.aj ℝ _ _ _)
   have qq54 := Cash.Proof.preL (d K) _ _ _ 1 (Cash.Proof.preL B _ _ _ 1 qq31)
   have qq55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq54 rfl
   let qq56 := Cash.Proof.pre B 1 (Cash.Proof.pre t 1 Cash.Proof.eps)
   let qq57 := Cash.Proof.pre (d K) 1 qq56
   let qq58 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq57
   have qq59 := Cash.Proof.mulL _ _ _ _ _ _ qq55 qq35 (@Cash.Proof.ajs ℝ qq2 qq58 qq44)
   have qq60 := Cash.Proof.normMul _ _ _ _ _ qq53 (@Cash.Proof.normAtom ℝ qq2 t) qq59
   have qq61 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ qq49 _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.normAtom ℝ _ qq49) (@Cash.Proof.mzl ℝ _ _)) qq60 (@Cash.Proof.azl ℝ _ _)
   have qq62 := @Cash.Proof.cLeaf ℝ qq2 qq57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq63 := @Cash.Proof.cLeaf ℝ qq2 qq41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq64 := @Cash.Proof.cLeaf ℝ qq2 qq40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq65 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq41
   let qq66 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq40
   have qq67 := @Cash.Proof.both ℝ _ qq42 qq43 qq65 qq66 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq63 qq64 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
   have qq68 := Cash.Proof.both _ _ _ _ _ _ _ qq67 qq62 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
   have qq69 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (|qq49|)) (Cash.Proof.normNeg _ _ _ qq61 qq68) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ qq65 qq66 _ _ _ (@Cash.Proof.aj ℝ _ _ qq66)
     (@Cash.Proof.aj ℝ _ qq65 _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq71 := @Cash.Proof.preL ℝ _ (d K) Cash.Proof.eps qq14 qq14 1 (@Cash.Proof.epsL ℝ qq2 qq14)
   have qq72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq71 (@Eq.refl Bool true)
   let qq73 := Cash.Proof.pre (d K) 1 qq14
   let qq74 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq73
   have qq75 := Cash.Proof.mulR _ _ _ _ _ _ qq72 qq26 (@Cash.Proof.ajs ℝ qq2 qq74 qq28)
   have qq76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq14) rfl
   have qq77 := @Cash.Proof.mulR ℝ _ qq19 qq18 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq19 qq18 (Cash.Proof.node qq19 qq18) qq76 qq24 (@Cash.Proof.aj ℝ qq2 qq19 qq18)
   let qq78 := Cash.Proof.node qq19 qq28
   have qq79 := @Cash.Proof.aj ℝ qq2 qq78 (Cash.Proof.node qq74 qq18)
   have qq80 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq2 qq19 qq28) (@Cash.Proof.ajs ℝ qq2 qq18 qq74) qq79
   have qq81 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ qq12 qq21 (Cash.Proof.mulL _ _ _ _ _ _ qq77 qq75 qq80)
   let qq82 := Cash.Proof.pre qq13 1 Cash.Proof.eps
   have qq83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq82) (@Eq.refl Bool true)
   have qq84 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ qq2 qq82)
   have qq85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq84 (@Eq.refl Bool true)
   let qq86 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq82
   let qq87 := Cash.Proof.pre (d K) 1 qq82
   let qq88 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq87
   have qq89 := Cash.Proof.mulL _ _ _ _ _ _ qq83 qq85 (@Cash.Proof.ajs ℝ qq2 qq86 qq88)
   have qq90 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (d K)) (@Cash.Proof.normOne ℝ qq2) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ qq2 qq13) qq89
   have qq91 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ t _ _ qq58 qq52 (@Cash.Proof.normAtom ℝ qq2 t) qq55) qq90 (@Cash.Proof.right0 ℝ _ qq88 qq86 qq58 _ _ (@Cash.Proof.ajs ℝ _ qq58 qq88) (@Cash.Proof.aj ℝ _ _ qq86))
   let qq92 := Cash.Proof.pre qq49 1 Cash.Proof.eps
   have qq93 := @Cash.Proof.cLeaf ℝ qq2 qq92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq94 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 qq49) qq93
   let qq95 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq92
   let qq96 := Cash.Proof.node qq88 qq58
   let qq97 := Cash.Proof.node qq86 qq95
   have qq98 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq2 qq86 qq95) (@Cash.Proof.aj ℝ qq2 qq96 qq97)
   have qq99 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq91 qq94 qq98) hi
   let qq101 := Cash.Proof.pre |qq49| 1 Cash.Proof.eps
   have qq102 := @Cash.Proof.cLeaf ℝ qq2 qq101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq103 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 (|qq49|)) qq102
   let qq104 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq92
   let qq105 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq101
   have qq106 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 qq49) qq103 (@Cash.Proof.ajs ℝ qq2 qq104 qq105)
   have qq108 := fun (qq100 : |qq49| = qq49) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq106 qq100
   have qq111 := fun (qq109 : |qq49| = -qq49) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ qq95 qq105 _ qq94 qq103 (@Cash.Proof.ajs ℝ _ qq95 qq105)) qq109
   have qq112 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq2 qq49))
   have qq114 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq30 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 0⟩) rfl) qq47 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ qq5 (@Cash.Proof.azl ℝ _ _))) qq35
   have qq115 := @Cash.Proof.cLeaf ℝ qq2 qq56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq116 := @Cash.Proof.cLeaf ℝ qq2 qq56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL B _ _ _ 1 qq31) rfl
   have qq118 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 B) (@Cash.Proof.normAtom ℝ qq2 t) qq117
   have qq119 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ qq118 qq116) qq115
   have qq120 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 qq49) qq119 (@Cash.Proof.ajs ℝ _ qq104 _)
   have qq121 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq120 lo
   have qq122 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
   have qq123 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps))
   have qq124 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 B) qq122 qq123
   have qq125 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq124 hb
   have qq126 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ qq125 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 0⟩) rfl) qq47 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ qq5 (@Cash.Proof.azl ℝ _ _))) qq117
   have qq127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq56) rfl
   have qq128 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ qq2 qq56)
   have qq129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq128 rfl
   have qq130 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq56) qq58
   have qq131 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ qq9 qq126 (Cash.Proof.mulL _ _ _ _ _ _ qq127 qq129 qq130)
   have qq132 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq121 qq131 (@Cash.Proof.right1 ℝ _ qq58 _ _ qq104 _ (@Cash.Proof.left0 ℝ _ _ qq104 _ _ qq104 qq116 (@Cash.Proof.azl ℝ _ qq104)) (@Cash.Proof.aj ℝ _ qq58 qq104))
   have qq133 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq114 qq132 (@Cash.Proof.aj ℝ _ qq44 _)
   have qq134 := @Cash.Proof.cLeaf ℝ qq2 qq41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq135 := @Cash.Proof.cLeaf ℝ qq2 qq40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq136 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq101
   have qq137 := Cash.Proof.left1 _ _ _ _ _ qq135 (@Cash.Proof.azr ℝ qq2 qq136)
   have qq138 := Cash.Proof.both _ _ _ _ _ _ _ qq134 qq137 (@Cash.Proof.azl ℝ qq2 qq136)
   have qq139 := @Cash.Proof.cLeaf ℝ qq2 qq57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq140 := @Cash.Proof.right0 ℝ _ qq58 qq104 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq57) Cash.Proof.z qq104 qq139 (@Cash.Proof.azl ℝ qq2 qq104)
   have qq141 := Cash.Proof.both _ _ _ _ _ _ _ qq138 qq140 (@Cash.Proof.aj ℝ qq2 qq136 qq104)
   have qq143 := @Cash.Proof.cLeaf ℝ qq2 qq101 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq144 := @Cash.Proof.cLeaf ℝ qq2 qq92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq145 := Cash.Proof.both _ _ _ _ _ _ _ qq143 qq144 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
   have qq149 := @Cash.Proof.left1 ℝ _ qq86 qq95 qq104 Cash.Proof.z qq86 qq144 (@Cash.Proof.azr ℝ qq2 qq86)
   let qq150 := Cash.Proof.node qq96 qq86
   have qq151 := @Cash.Proof.left1 ℝ _ qq96 qq97 qq104 qq86 qq150 qq149 (@Cash.Proof.aj ℝ qq2 qq96 qq86)
   have qq152 := Cash.Proof.right1 _ _ _ _ _ qq151 (@Cash.Proof.aj ℝ qq2 qq105 qq150)
   have qq153 := And.left (And.right (@Cash.Rules.abs_rule ℝ qq2 qq13))
   have qq154 := @Cash.Proof.cLeaf ℝ qq2 qq82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq155 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq82
   have qq156 := @Cash.Proof.normNeg ℝ _ qq13 qq86 qq155 (@Cash.Proof.normAtom ℝ qq2 qq13) qq154
   let qq157 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq14
   have qq158 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (|qq13|)) qq156 (@Cash.Proof.aj ℝ qq2 qq157 qq155)
   have qq159 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq158 qq153
   have qq160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq14) rfl
   have qq161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq82) rfl
   have qq162 := @Cash.Proof.mulR ℝ _ qq157 qq155 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq157 qq155 (Cash.Proof.node qq157 qq155) qq160 qq161 (@Cash.Proof.aj ℝ qq2 qq157 qq155)
   have qq163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq71 rfl
   have qq164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq84 rfl
   let qq165 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq73
   let qq166 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq87
   have qq167 := Cash.Proof.mulR _ _ _ _ _ _ qq163 qq164 (@Cash.Proof.ajs ℝ qq2 qq165 qq166)
   have qq168 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.node qq166 qq157) (Cash.Proof.node qq155 qq165)
   have qq169 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq2 qq157 qq166) (@Cash.Proof.aj ℝ qq2 qq155 qq165) qq168
   have qq170 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ qq12 qq159 (Cash.Proof.mulL _ _ _ _ _ _ qq162 qq167 qq169)
   have qq171 := @Cash.Proof.right0 ℝ _ qq155 qq165 qq86 Cash.Proof.z qq165 qq154 (@Cash.Proof.azl ℝ qq2 qq165)
   have qq172 := @Cash.Proof.cLeaf ℝ qq2 qq87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq173 := @Cash.Proof.left0 ℝ _ qq88 qq58 qq166 Cash.Proof.z qq58 qq172 (@Cash.Proof.azl ℝ qq2 qq58)
   let qq174 := Cash.Proof.node qq58 qq157
   have qq175 := @Cash.Proof.right0 ℝ _ qq166 qq157 qq96 qq58 qq174 qq173 (@Cash.Proof.aj ℝ qq2 qq58 qq157)
   have qq176 := Cash.Proof.both _ _ _ _ _ _ _ qq175 qq171 (@Cash.Proof.aj ℝ qq2 qq174 qq165)
   have qq177 := @Cash.Proof.aj ℝ qq2 qq105 (Cash.Proof.node qq174 qq165)
   have qq179 := @Cash.Proof.cLeaf ℝ qq2 qq73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq180 := @Cash.Proof.left0 ℝ _ qq74 qq18 qq165 Cash.Proof.z qq18 qq179 (@Cash.Proof.azl ℝ qq2 qq18)
   have qq181 := @Cash.Proof.cLeaf ℝ qq2 qq14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq182 := @Cash.Proof.left0 ℝ _ qq19 qq28 qq157 Cash.Proof.z qq28 qq181 (@Cash.Proof.azl ℝ qq2 qq28)
   let qq183 := Cash.Proof.node qq58 qq28
   have qq184 := @Cash.Proof.right1 ℝ _ qq58 qq157 qq78 qq28 qq183 qq182 (@Cash.Proof.aj ℝ qq2 qq58 qq28)
   have qq185 := Cash.Proof.both _ _ _ _ _ _ _ qq184 qq180 (@Cash.Proof.aj ℝ qq2 qq183 qq18)
   have qq186 := @Cash.Proof.aj ℝ qq2 qq105 (Cash.Proof.node qq183 qq18)
   have qq188 := @Cash.Proof.left0 ℝ _ qq136 qq66 qq105 Cash.Proof.z qq66 qq102 (@Cash.Proof.azl ℝ qq2 qq66)
   let qq189 := Cash.Proof.node qq65 qq66
   have qq190 := @Cash.Proof.left1 ℝ _ qq65 (Cash.Proof.node qq136 qq66) qq105 qq66 qq189 qq188 (@Cash.Proof.aj ℝ qq2 qq65 qq66)
   have qq191 := Cash.Proof.right0 _ _ _ _ _ qq139 (@Cash.Proof.azl ℝ qq2 qq28)
   have qq192 := Cash.Proof.right0 _ _ _ _ _ qq191 (@Cash.Proof.aj ℝ qq2 qq28 qq18)
   have qq193 := @Cash.Proof.aj ℝ qq2 qq189 (Cash.Proof.node qq28 qq18)
   have qq196 := fun (qq1 : ¬|y| ≤ 0 * y + (d K * B + (d K + 1) * E) * t) => have qq70 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq69 (@Cash.Proof.negLE ℝ _ _ _ qq1) :);
     have qq142 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq70 qq133 qq141 :); have qq147 := (fun (qq113 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node qq105 qq95)) =>
     have qq146 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq113 qq142 qq145 :); (Cash.Proof.hfalse qq146 :) :); have qq148 := (Or.resolve_right (Or.imp qq108 qq111 (And.right qq112)) qq147 :);
     have qq178 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hadd _ _ _ _ _ qq99 qq148 qq152) qq170 (Cash.Proof.left1 _ _ _ _ _ qq176 qq177) :);
     have qq187 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq81 qq178 (Cash.Proof.right1 _ _ _ _ _ qq185 qq186) :); have qq194 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq70 qq187
     (Cash.Proof.both _ _ _ _ _ _ _ qq190 qq192 qq193) :); have qq195 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq48 qq194 (@Cash.Proof.both ℝ _ qq44 _ qq189 _ _ _ _ qq67 (@Cash.Proof.both ℝ _ qq38 _ qq28 qq18 _ _ _
     (@Cash.Proof.cLeaf ℝ _ qq27 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ qq17 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)) :); (Cash.Proof.hfalse qq195 :)
   exact Classical.byContradiction qq196)

end OAI.NumberTheory.RankCircuits.DES
