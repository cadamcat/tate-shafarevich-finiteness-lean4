-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Peel
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.HasPrimitives

/-! Hadamard log derivative identity. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open Complex Metric Filter Set
open scoped Topology

lemma anchored {U : Set ℂ} (ho : IsOpen U) (hp : IsPreconnected U)
    {L g : ℂ → ℂ} {b : ℂ} (hb : b ∈ U)
    (h0 : exp (L b) = g b)
    (hl : ∀ z ∈ U, HasDerivAt L (logDeriv g z) z)
    (hg : ∀ z ∈ U, DifferentiableAt ℂ g z)
    (hn : ∀ z ∈ U, g z ≠ 0) {z} (hz : z ∈ U) : exp (L z) = g z := by
  have hd (w) (hw : w ∈ U) : HasDerivAt (fun w ↦ exp (L w) / g w) 0 w := by
    refine ((hl w hw).cexp.div (hg w hw).hasDerivAt (hn w hw)).congr_deriv ?_
    rw [logDeriv_apply, mul_assoc, div_mul_cancel₀ _ (hn w hw), sub_self, zero_div]
  have h := ho.is_const_of_deriv_eq_zero hp
    (fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw ↦ (hd w hw).deriv)
    hz hb
  rw [h0, div_self (hn b hb)] at h
  exact (div_eq_one_iff_eq (hn z hz)).mp h

set_option maxHeartbeats 4000000 in
private lemma slope {R M : ℝ} (hr : 0 < R) (hm : 0 < M)
    {g : ℂ → ℂ} (h0 : g 0 = 1) (hd : Differentiable ℂ g)
    (hn : ∀ z ∈ ball 0 R, g z ≠ 0)
    (hb : ∀ z ∈ ball 0 R, ‖g z‖ ≤ Real.exp M)
    {z : ℂ} (hz : ‖z‖ < R/4) :
    ‖logDeriv g z - logDeriv g 0‖ ≤
      (2 * (4*M/(R/4))) / (R/4) * ‖z‖ := by
  have hd' : DifferentiableOn ℂ (logDeriv g) (ball 0 R) :=
    hd.deriv.differentiableOn.div hd.differentiableOn hn
  obtain ⟨L,h0L,hl⟩ := hd'.isExactOn_ball.with_val_at 0 0
  have hdL : DifferentiableOn ℂ L (ball 0 R) :=
    fun w hw ↦ (hl w hw).differentiableAt.differentiableWithinAt
  have hmL : MapsTo L (ball 0 R) {x | x.re ≤ M} := by
    intro w hw
    have he := anchored isOpen_ball (convex_ball _ _).isPreconnected (mem_ball_self hr)
      (by simp [h0L,h0]) hl (fun w _ ↦ hd w) hn hw
    exact Real.exp_le_exp.mp (by rw [← norm_exp, he]; exact hb w hw)
  have hbL {w : ℂ} (hw : ‖w‖ < R/2) : ‖L w‖ ≤ 2*M := by
    refine (borelCaratheodory_zero hm hdL hmL hr
      (mem_ball_zero_iff.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                  have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                  let q4 := Cash.Proof.pre R 1 Cash.Proof.eps
                                  have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                  have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q3 q5
                                  have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 hr
                                  have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  have q9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                  have q10 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 2) q9
                                  have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
                                  have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q10 q11
                                  have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 ‖w‖) q13
                                  have q15 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ q4) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps))
                                  have q16 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 R 2) q12) q14 q15
                                  have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 hw
                                  have q18 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps)
                                  have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q18 rfl
                                  have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
                                  have q21 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                  have q22 := Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q19 q20 q21)
                                  have q23 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q23
                                  have q25 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                  have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ‖w‖) q24 q25
                                  have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q18 rfl
                                  have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
                                  have q30 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q4)
                                  have q32 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have q33 := @Cash.Proof.aLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q34 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                  have q37 := fun (q1 : ¬‖w‖ < R) => have q27 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 (Cash.Proof.negLT _ _ _ q1) :); have q31 := (Cash.Proof.hmul _ _ _ _ _ q27 (@Cash.Proof.hpos ℝ q2
                                    (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q28 q29 q30) :); have q35 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q22 q31 (Cash.Proof.both _ _ _ _ _ _ _ q32 q33 q34) :);
                                    have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q35 q23 :); (Cash.Proof.hfalse q36 :)
                                  exact Classical.byContradiction q37))) h0L).trans ?_
    rw [div_le_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                         let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                         have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         let q4 := Cash.Proof.pre R 1 Cash.Proof.eps
                         have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                         have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q3 q5
                         have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 hr
                         have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         have q9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                         have q10 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 2) q9
                         have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
                         have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q10 q11
                         have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 ‖w‖) q13
                         have q15 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ q4) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps))
                         have q16 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 R 2) q12) q14 q15
                         have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 hw
                         have q18 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps)
                         have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q18 rfl
                         have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
                         have q21 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                         have q22 := Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q19 q20 q21)
                         have q23 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q24 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ R _ _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q14 (@Cash.Proof.ajs ℝ _ _ _)) q25
                         have q27 := @Cash.Proof.azl ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4))
                         have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q26 q27
                         have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q18 rfl
                         have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
                         have q32 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q4)
                         have q34 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q35 := @Cash.Proof.aLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q36 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                         have q39 := fun (q1 : ¬0 < R - ‖w‖) => have q29 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 (Cash.Proof.negLT _ _ _ q1) :); have q33 := (Cash.Proof.hmul _ _ _ _ _ q29 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl)
                           (Cash.Proof.mulL _ _ _ _ _ _ q30 q31 q32) :); have q37 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q22 q33 (Cash.Proof.both _ _ _ _ _ _ _ q34 q35 q36) :);
                           have q38 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q37 q24 :); (Cash.Proof.hfalse q38 :)
                         exact Classical.byContradiction q39))]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
     have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
     have q6 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre R 1 Cash.Proof.eps)
     have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q6 rfl
     have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 R) q5 q7
     let q9 := Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps
     have q10 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 ‖w‖) q10
     have q12 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
     have q13 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 R 2) q8) q11 q12
     have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 hw
     have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q16 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre M 1 Cash.Proof.eps))
     have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 M) q15 q16
     have q18 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 hm
     have q19 := Cash.Proof.preR M _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q9)
     have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q19 rfl
     have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preR M _ _ _ 1 q6) rfl
     have q22 := Cash.Proof.mulL _ _ _ _ _ _ q20 q21 (@Cash.Proof.ajs ℝ _ _ _)
     have q23 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre M 1 Cash.Proof.eps)
     have q24 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q23 rfl
     have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 M) q24
     have q26 := Cash.Proof.preL M _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q9)
     have q27 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q26 rfl
     have q28 := Cash.Proof.normMul _ _ _ _ _ q25 (@Cash.Proof.normAtom ℝ q3 ‖w‖) q27
     have q29 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q26 rfl
     have q30 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre R 1 Cash.Proof.eps)
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL M _ _ _ 1 q30) rfl
     have q32 := Cash.Proof.mulR _ _ _ _ _ _ q29 q31 (@Cash.Proof.ajs ℝ _ _ _)
     have q33 := Cash.Proof.normMul _ _ _ _ _ q25 (@Cash.Proof.normSub ℝ _ R _ _ _ _ (@Cash.Proof.normAtom ℝ q3 R) q11 (@Cash.Proof.ajs ℝ _ _ _)) q32
     let q34 := Cash.Proof.pre M 1 (Cash.Proof.pre R 1 Cash.Proof.eps)
     have q35 := @Cash.Proof.cLeaf ℝ q3 q34 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     let q36 := Cash.Proof.pre M 1 q9
     have q37 := @Cash.Proof.cLeaf ℝ q3 q36 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q38 := Cash.Proof.both _ _ _ _ _ _ _ q35 q37 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q39 := @Cash.Proof.aLeaf ℝ q3 q36 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
     have q40 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ q34) (Cash.Proof.leaf ⟨4, 0, 0⟩ q36)
     have q41 := Cash.Proof.normSub _ _ _ _ _ q28 (Cash.Proof.normNeg _ _ _ q33 q38) (Cash.Proof.right1 _ _ _ _ _ q39 q40)
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q34) rfl
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q36) rfl
     have q45 := Cash.Proof.mulL _ _ _ _ _ _ q43 q44 (@Cash.Proof.aj ℝ _ _ _)
     have q48 := fun (q1 : ¬2 * M * ‖w‖ ≤ 2 * M * (R - ‖w‖)) => have q42 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q41 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q46 := (Cash.Proof.hmul _ _ _ _ _ q42 (@Cash.Proof.hpos ℝ q3
       (⟨1, 0, 3⟩) rfl) q45 :); have q47 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q14 q18 q22) q46 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q34 _ _ rfl)
       (@Cash.Proof.cLeaf ℝ _ q36 _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q47 :)
     exact Classical.byContradiction q48)
  have hb' {w : ℂ} (hw : ‖w‖ < R/4) : ‖logDeriv g w‖ ≤ 4*M/(R/4) := by
    have hs {x} (hx : x ∈ ball w (R/4)) : ‖x‖ < R/2 := by
      rw [mem_ball, dist_eq_norm] at hx
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
       have q5 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
       have q6 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 4) q5
       let q7 := Cash.Proof.pre R 1 Cash.Proof.eps
       have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
       have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 R) q6 q8
       let q10 := Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps
       have q11 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 ‖w‖) q11
       have q13 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 3⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
       have q14 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 R 4) q9) q12 q13
       have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 hw
       have q16 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
       have q17 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q16
       have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
       have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 R) q17 q18
       have q20 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       have q21 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 R 2) q19) q20
       have q22 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ‖x‖ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ q7)
       have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ‖x‖) q21 q22
       have q25 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q26 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre ‖x‖ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q27 := Cash.Proof.both _ _ _ _ _ _ _ q25 q26 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
       have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ‖x‖) q12 (@Cash.Proof.ajs ℝ _ _ _)) q27
       let q29 := Cash.Proof.pre ‖x - w‖ 1 Cash.Proof.eps
       let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
       have q31 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) (Cash.Proof.node q30 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ‖x‖ 1 Cash.Proof.eps)))
       have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (‖x - w‖)) q28 q31
       have q33 := @norm_sub_norm_le ℂ NonUnitalSeminormedRing.toSeminormedAddCommGroup x w
       have q34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 q33
       have q35 := @Cash.Proof.cLeaf ℝ q3 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (‖x - w‖)) q35
       have q37 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 3⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
       have q38 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 R 4) q9) q36 q37
       have q39 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q38 hx
       have q40 := Cash.Proof.hadd _ _ _ _ _ q34 q39 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q35 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
       have q41 := Cash.Proof.right1 _ _ _ _ _ q26 (@Cash.Proof.azr ℝ q3 q30)
       have q42 := @Cash.Proof.aLeaf ℝ q3 q7 (⟨0, 1, 1⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
       have q43 := @Cash.Proof.aj ℝ q3 q30 (Cash.Proof.leaf ⟨0, 1, 3⟩ q7)
       have q45 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
       have q46 := Cash.Proof.both _ _ _ _ _ _ _ q25 q45 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
       have q48 := fun (q1 : ¬‖x‖ < R / 2) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 (Cash.Proof.negLT _ _ _ q1) :); have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q40
         (Cash.Proof.both _ _ _ _ _ _ _ q41 q42 q43) :); have q47 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q44 q46 :); (Cash.Proof.hfalse q47 :)
       exact Classical.byContradiction q48)
    rw [← (hl w (mem_ball_zero_iff.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                            have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                            let q4 := Cash.Proof.pre R 1 Cash.Proof.eps
                                            have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                            have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q3 q5
                                            have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 hr
                                            have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                            have q9 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                            have q10 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 4) q9
                                            have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
                                            have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q10 q11
                                            have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 ‖w‖) q13
                                            have q15 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 3⟩ q4) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps))
                                            have q16 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 R 4) q12) q14 q15
                                            have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 hw
                                            have q18 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps)
                                            have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 2⟩) (⟨0, 4, 2⟩) q18 rfl
                                            have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
                                            have q21 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 4, 2⟩ (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 2⟩ q4)
                                            have q22 := Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q2 (⟨4, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q19 q20 q21)
                                            have q23 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q23
                                            have q25 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                            have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ‖w‖) q24 q25
                                            have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 2⟩) (⟨4, 0, 2⟩) q18 rfl
                                            have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 2⟩) (⟨0, 4, 2⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
                                            have q30 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨4, 0, 2⟩ (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 2⟩ q4)
                                            have q32 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps) (⟨0, 4, 2⟩) (⟨4, 0, 2⟩) rfl
                                            have q33 := @Cash.Proof.aLeaf ℝ q2 q4 (⟨1, 0, 2⟩) (⟨0, 4, 2⟩) (⟨0, 1, 0⟩) rfl
                                            have q34 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                            have q37 := fun (q1 : ¬‖w‖ < R) => have q27 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 (Cash.Proof.negLT _ _ _ q1) :); have q31 := (Cash.Proof.hmul _ _ _ _ _ q27 (@Cash.Proof.hpos ℝ q2
                                              (⟨4, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q28 q29 q30) :); have q35 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q22 q31 (Cash.Proof.both _ _ _ _ _ _ _ q32 q33 q34) :);
                                              have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q35 q23 :); (Cash.Proof.hfalse q36 :)
                                            exact Classical.byContradiction q37)))).deriv]
    refine norm_deriv_le_div_of_mapsTo_ball (hdL.mono ?_) ?_ (by positivity)
    · exact fun x hx ↦ mem_ball_zero_iff.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                  have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                  let q4 := Cash.Proof.pre R 1 Cash.Proof.eps
                                                  have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                  have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q3 q5
                                                  have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 hr
                                                  have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  have q9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                  have q10 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 2) q9
                                                  have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
                                                  have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q10 q11
                                                  have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre ‖x‖ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 ‖x‖) q13
                                                  have q15 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ q4) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ‖x‖ 1 Cash.Proof.eps))
                                                  have q16 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 R 2) q12) q14 q15
                                                  have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (hs hx)
                                                  have q18 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre ‖x‖ 1 Cash.Proof.eps)
                                                  have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q18 rfl
                                                  have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
                                                  have q21 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre ‖x‖ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                  have q22 := Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q19 q20 q21)
                                                  have q23 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q23
                                                  have q25 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ‖x‖ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                  have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ‖x‖) q24 q25
                                                  have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q18 rfl
                                                  have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
                                                  have q30 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre ‖x‖ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q4)
                                                  have q32 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre ‖x‖ 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                  have q33 := @Cash.Proof.aLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q34 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                  have q37 := fun (q1 : ¬‖x‖ < R) => have q27 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 (Cash.Proof.negLT _ _ _ q1) :); have q31 := (Cash.Proof.hmul _ _ _ _ _ q27
                                                    (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q28 q29 q30) :); have q35 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q22 q31
                                                    (Cash.Proof.both _ _ _ _ _ _ _ q32 q33 q34) :); have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q35 q23 :); (Cash.Proof.hfalse q36 :)
                                                  exact Classical.byContradiction q37))
    · (set_option backward.isDefEq.respectTransparency false in
       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
       let q10 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       let q11 := Cash.Proof.pre M 1 Cash.Proof.eps
       have q12 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 q11) rfl
       have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q10 2) (@Cash.Proof.normAtom ℝ q10 M) q12
       let q14 := Cash.Proof.pre ‖L w‖ 1 Cash.Proof.eps
       have q15 := @Cash.Proof.cLeaf ℝ q10 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 (‖L w‖)) q15
       let q17 := Cash.Proof.leaf ⟨2, 0, 0⟩ q11
       have q18 := @Cash.Proof.aj ℝ q10 q17 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
       have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q10) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
       let q22 := Cash.Proof.pre R 1 Cash.Proof.eps
       have q23 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22)
       have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 R) q21 q23
       have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 hr
       have q26 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
       have q27 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q10 4) q26
       have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q10 q22) rfl
       have q29 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 R) q27 q28
       let q30 := Cash.Proof.pre ‖w‖ 1 Cash.Proof.eps
       have q31 := @Cash.Proof.cLeaf ℝ q10 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 ‖w‖) q31
       have q33 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨1, 0, 3⟩ q22) (Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
       have q34 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q10 R 4) q29) q32 q33
       have q35 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q34 hw
       have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q10 q30) rfl
       have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q22) rfl
       have q38 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 4, 0⟩ q30) (Cash.Proof.leaf ⟨1, 0, 0⟩ q22)
       have q39 := Cash.Proof.hmul _ _ _ _ _ q35 (@Cash.Proof.hpos ℝ q10 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q36 q37 q38)
       have q40 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
       have q41 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q10 2) q40
       have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q10 q22) rfl
       have q43 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 R) q41 q42
       have q44 := @Cash.Proof.cLeaf ℝ q10 q22 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       have q45 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q10 R 2) q43) q44
       have q46 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (Cash.Proof.leaf ⟨0, 1, 1⟩ q22)
       have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 ‖w‖) q45 q46
       have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q30) rfl
       have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q10 q22) rfl
       have q51 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨4, 0, 0⟩ q30) (Cash.Proof.leaf ⟨0, 2, 0⟩ q22)
       have q53 := @Cash.Proof.cLeaf ℝ q10 q30 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
       have q54 := @Cash.Proof.aLeaf ℝ q10 q22 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
       have q55 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)
       have q57 := @Cash.Proof.cLeaf ℝ q10 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q59 := fun (q19 : ¬‖w‖ < R / 2) => have q48 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q47 (Cash.Proof.negLT _ _ _ q19) :); have q52 := (Cash.Proof.hmul _ _ _ _ _ q48 (@Cash.Proof.hpos ℝ q10 (⟨4, 0, 0⟩) rfl)
         (Cash.Proof.mulL _ _ _ _ _ _ q49 q50 q51) :); have q56 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q39 q52 (Cash.Proof.both _ _ _ _ _ _ _ q53 q54 q55) :);
         have q58 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q56 q57 :); (Cash.Proof.hfalse q58 :)
       have q60 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q16 q18) (hbL (Classical.byContradiction q59))
       have q61 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 q11) rfl
       have q62 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q10 4) (@Cash.Proof.normAtom ℝ q10 M) q61
       have q63 := @Cash.Proof.cLeaf ℝ q10 q11 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
       let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
       have q82 := @Cash.Proof.aLeaf ℝ q10 q11 (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       let q83 := Cash.Proof.leaf ⟨0, 2, 0⟩ q11
       let q84 := Cash.Proof.node q83 q73
       have q85 := @Cash.Proof.right0 ℝ _ q17 q73 (Cash.Proof.leaf ⟨0, 4, 0⟩ q11) q83 q84 q82 (@Cash.Proof.aj ℝ q10 q83 q73)
       exact fun ⦃q1 : ℂ⦄ (q2 : q1 ∈ ball w (R / 4)) => have q4 := (@mem_closedBall ℂ NormedAddCommGroup.toSeminormedAddCommGroup.toPseudoMetricSpace (L w) (L q1) (4 * M) :); have q5 := (id (@congrArg _ Prop _ _ (fun _a => _a)
         (propext q4)) :); have q6 := (@dist_eq_norm ℂ NonUnitalSeminormedRing.toSeminormedAddCommGroup (L q1) (L w) :); have q7 := (id (@congrArg _ Prop _ _ (fun _a => _a ≤ 4 * M) q6) :); let q9 := (‖L q1 - L w‖ :);
         have q64 := (Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q9) (Cash.Proof.normNeg _ _ _ q62 q63) (@Cash.Proof.aj ℝ _ _ _) :); have q66 := (@norm_sub_le ℂ SeminormedAddCommGroup.toSeminormedAddGroup (L q1) (L w) :);
         have q67 := (Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 (‖L q1‖)) (@Cash.Proof.normAtom ℝ q10 (‖L w‖)) (@Cash.Proof.aj ℝ _ _ _) :); have q68 := (@Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre q9 1 Cash.Proof.eps) (⟨1, 0, 0⟩)
         (⟨0, 1, 0⟩) rfl :); have q69 := (Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q9) q68 :); let q70 := (Cash.Proof.pre ‖L q1‖ 1 Cash.Proof.eps :); let q71 := (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q9 1 Cash.Proof.eps) :);
         have q72 := (@Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q70) q71 :); have q74 := (@Cash.Proof.aj ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q70) q71) q73 :); have q75 := (Cash.Proof.normSub _ _ _ _ _ q67 q69
         (Cash.Proof.left0 _ _ _ _ _ q72 q74) :); have q76 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q75 q66 :); have q77 := (@Cash.Proof.cLeaf ℝ q10 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q78 := (Cash.Proof.normNeg _ _ _
         (@Cash.Proof.normAtom ℝ q10 (‖L q1‖)) q77 :); have q79 := (@Cash.Proof.ajs ℝ q10 q17 (Cash.Proof.leaf ⟨0, 1, 0⟩ q70) :); have q80 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q78 q79) (hbL
         (hs q2)) :); have q81 := (Cash.Proof.hadd _ _ _ _ _ q76 q80 (@Cash.Proof.both ℝ _ _ q73 _ q17 q71 _ _ (@Cash.Proof.left0 ℝ _ _ q71 _ _ q71 q77 (@Cash.Proof.azl ℝ _ q71)) (@Cash.Proof.ajs ℝ _ q73 q17) (@Cash.Proof.aj ℝ _ q71 _)) :);
         have q86 := (Cash.Proof.both _ _ _ _ _ _ _ q68 q85 (@Cash.Proof.azl ℝ q10 q84) :); have q89 := (fun (q8 : ¬q9 ≤ 4 * M) => have q65 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q64 (Cash.Proof.negLE _ _ _ q8) :);
         have q87 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q65 q81 q86 :); have q88 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q60 q87 (@Cash.Proof.both ℝ _ q17 _ q83 q73 _ _ _ (@Cash.Proof.cLeaf ℝ _ q11 _ _ rfl)
         (@Cash.Proof.cLeaf ℝ _ q14 _ _ rfl) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) :); (Cash.Proof.hfalse q88 :) :); (Eq.mpr q5 (Eq.mpr q7 (Classical.byContradiction q89)) :))
  rw [← dist_eq_norm, ← dist_zero_right z]
  refine dist_le_div_mul_dist_of_mapsTo_ball
    (hd'.mono (ball_subset_ball (by (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                     have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                     have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps))
                                     have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 R) q4 q5
                                     have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 hr
                                     have q8 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                     have q9 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 4) q8
                                     have q10 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre R 1 Cash.Proof.eps)
                                     have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) q10 rfl
                                     have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 R) q9 q11
                                     have q13 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre R 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 R) q13
                                     have q15 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre R 1 Cash.Proof.eps) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (⟨0, 3, 3⟩) rfl
                                     have q16 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 R 4) q12) q14 q15
                                     have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 3⟩) (⟨4, 0, 2⟩) (⟨0, 1, 0⟩) q10 rfl
                                     have q21 := fun (q1 : ¬R / 4 ≤ R) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (Cash.Proof.negLE _ _ _ q1) :); have q19 := (Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q3
                                       (⟨4, 0, 2⟩) rfl) q18 :); have q20 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q19 q13 :); (Cash.Proof.hfalse q20 :)
                                     exact Classical.byContradiction q21)))) ?_ (mem_ball_zero_iff.mpr hz)
  intro w hw
  rw [mem_closedBall, dist_eq_norm, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hb' (mem_ball_zero_iff.mp hw)) (hb' (by simp; (set_option backward.isDefEq.respectTransparency false in
                                                                                           let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                           have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre R 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                           have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q3
                                                                                           have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps))
                                                                                           have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q4 q5
                                                                                           have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                           have q9 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps))
                                                                                           have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q8 q9
                                                                                           have q11 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q10 hr
                                                                                           have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre R 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                           have q14 := fun (q1 : ¬0 < R) => have q7 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (Cash.Proof.negLT _ _ _ q1) :);
                                                                                             (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q7 q11 q12) :)
                                                                                           exact Classical.byContradiction q14))))

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

lemma Residual.xi_pitch {S : Finset (Spectrum K)} {g : ℂ → ℂ} (h : Residual S g)
    {s : ℂ} (hz : xi K s ≠ 0) :
    logDeriv (xi K) s = (∑ w ∈ S, 1/(s - w.z)) + logDeriv g s := by
  have hx (t) : xi K t = ((∏ w ∈ S, w.sheet t) * g t) * pole K := by
    rw [← h.factor, normxi, div_mul_cancel₀ _ (pole_ne K)]
  have hg : Jet g (logDeriv g s) s := by
    rw [logDeriv_apply]
    refine Jet.of_deriv (h.hd s).hasDerivAt (fun e ↦ hz ?_)
    rw [hx, e, mul_zero, zero_mul]
  have hs (w : Spectrum K) : Jet w.sheet (1/(s - w.z)) s := by
    have hn : s ≠ w.z := fun e ↦ hz (e ▸ w.root)
    have he : 1/(s - w.z) = (1 / -w.z) / w.sheet s := by
      rw [Spectrum.sheet, div_div_div_cancel_right₀ (neg_ne_zero.mpr w.ne)]
    rw [he]
    exact Jet.of_deriv (w.sheet_diff _) (w.sheet_nz hn)
  have hp (T : Finset (Spectrum K)) : Jet (fun t ↦ ∏ w ∈ T, w.sheet t)
      (∑ w ∈ T, 1/(s - w.z)) s := by
    induction T using Finset.induction_on with
    | empty => simp; exact Jet.const _ one_ne_zero
    | @insert w T hw ih =>
      simp only [Finset.sum_insert hw, Finset.prod_insert hw]
      exact (hs w).mul ih
  have hj := ((hp S).mul hg).mul (Jet.const _ (pole_ne K))
  rw [add_zero] at hj
  exact (hj.congr (Eventually.of_forall hx)).logDeriv_eq

lemma summable_geo {r : ℝ} (hr : 0 ≤ r) (hlt : r < 1) :
    Summable (fun n : ℕ ↦ (n+1 : ℝ)*r^n) := by
  have h : ‖r‖ < 1 := by (set_option backward.isDefEq.respectTransparency false in
                          let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                          have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre |r| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (|r|)) q4
                          let q6 := Cash.Proof.pre r 1 Cash.Proof.eps
                          have q7 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |r| 1 Cash.Proof.eps))
                          have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r) q5 q7
                          have q10 := fun (q2 : |r| = r) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q8 q2
                          have q12 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 r) q12
                          have q14 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |r| 1 Cash.Proof.eps))
                          have q16 := fun (q11 : |r| = -r) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q5 q14) q11
                          have q17 := And.right (And.right (@Cash.Rules.abs_rule ℝ q3 r))
                          have q19 := Eq.trans (Cash.Rules.realNorm r) (@Cash.Proof.normAtom ℝ q3 (|r|))
                          have q20 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q20
                          have q22 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |r| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                          have q25 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q26 := Cash.Proof.both _ _ _ _ _ _ _ q20 q25 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                          have q27 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ r _ _ _ (@Cash.Proof.normOne ℝ q3) q13 (@Cash.Proof.aj ℝ _ _ _)) hlt
                          have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                          have q32 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                          have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r) q31 q32
                          have q34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 hr
                          have q38 := fun (q1 : ¬‖r‖ < 1) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q19 q21 q22) (Cash.Proof.negLT _ _ _ q1) :); have q29 := (fun
                            (q18 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |r| 1 Cash.Proof.eps)))) => have q24 := (Cash.Proof.hadd _ _ _ _ _ q18 q23
                            (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :); have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q27 q24 q26 :);
                            (Cash.Proof.hfalse q28 :) :); have q37 := (fun (q30 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |r| 1 Cash.Proof.eps)))) =>
                            have q35 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (@Cash.Proof.hpos ℝ _ _ rfl) q30 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) q23
                            (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q20 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :);
                            have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q34 q35 q12 :); (Cash.Proof.hfalse q36 :) :); (Or.elim (Or.imp q10 q16 (And.right q17)) q29 q37 :)
                          exact Classical.byContradiction q38)
  simpa [add_mul] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 h).add (summable_geometric_of_lt_one hr hlt)

private lemma residual_diff {g : ℕ → ℂ → ℂ}
    (hg : ∀ j, Residual (packet K j) (g j)) (s : ℂ) :
    Tendsto (fun j ↦ logDeriv (g j) s - logDeriv (g j) 0) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := peel_bound K
  refine squeeze_zero_norm' ?_
    ((summable_geo (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left
      (128*C*‖s‖)).tendsto_atTop_zero
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_gt_atTop (4*‖s‖))] with j hj
  have hb := (h _ _ _ (fun _ hw ↦ mem_packet.mp hw) (hg j)).2
  refine (slope (by positivity) (by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                     let q3 := Cash.Proof.pre (bill j) 1 Cash.Proof.eps
                                     have q4 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q3)
                                     have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                                     have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C) (@Cash.Proof.normAtom ℝ q2 (bill j)) q5
                                     have q7 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre C 1 q3) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q6 q7) (@Cash.Proof.azl ℝ _ _)
                                     have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                     have q11 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps))
                                     have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C) q10 q11
                                     have q13 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 hC
                                     have q14 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q14
                                     have q16 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                     have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (bill j)) q15 q16
                                     have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 (one_le_bill j)
                                     have q19 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                     have q20 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q18 (Cash.Proof.right0 _ _ _ _ _ q14 q19)
                                     have q21 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q13 q20 q5
                                     have q22 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre C 1 q3) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q24 := fun (q1 : ¬0 < C * bill j) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (Cash.Proof.negLT _ _ _ q1) :); have q23 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q21 q22 :);
                                       (Cash.Proof.hfalse q23 :)
                                     exact Classical.byContradiction q24))
    (hg j).zero (hg j).hd
    (fun z hz ↦ (hg j).nz _ (mem_ball_zero_iff.mp hz).le)
    (fun z hz ↦ hb _ (mem_ball_zero_iff.mp hz).le) (by (set_option backward.isDefEq.respectTransparency false in
                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        let q3 : ℝ := 2 ^ j
                                                        have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                        let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                        have q6 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                        have q7 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 4) q6
                                                        have q8 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps)
                                                        have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) q8 rfl
                                                        have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q7 q9
                                                        have q11 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                                        have q12 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 q3 4) q10) q11
                                                        have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 ‖s‖) q12 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q15 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre ‖s‖ 1 Cash.Proof.eps)
                                                        have q16 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q15 rfl
                                                        have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 4) (@Cash.Proof.normAtom ℝ q5 ‖s‖) q16
                                                        have q18 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre ‖s‖ 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                        have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (Cash.Proof.normNeg _ _ _ q17 q18) (@Cash.Proof.ajs ℝ _ _ _)
                                                        have q20 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 hj
                                                        have q21 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre ‖s‖ 1 Cash.Proof.eps)
                                                        have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) q21 rfl
                                                        have q23 := Cash.Proof.mulL _ _ _ _ _ _ q22 q9 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q24 := Cash.Proof.hmul _ _ _ _ _ q20 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) q23
                                                        have q26 := fun (q1 : ¬‖s‖ < q3 / 4) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (Cash.Proof.negLT _ _ _ q1) :);
                                                          have q25 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q14 q24 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                          (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q25 :)
                                                        exact Classical.byContradiction q26))).trans (le_of_eq ?_)
  rw [bill, inv_pow]
  field_simp
  ring

def Spectrum.fraction (w : Spectrum K) (s : ℂ) :=
  (1/(s-w.z) - 1/(1-s-w.z))/2

variable (K)

lemma pitch_symm (s : ℂ) : logDeriv (xi K) (1-s) = -logDeriv (xi K) s := by
  have h := (xi_entire K (1-s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_sub 1)
  simp only [Function.comp_def, xi_symm] at h
  rw [logDeriv_apply, logDeriv_apply, h.deriv, xi_symm]
  ring

lemma partial_limit {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun j ↦ ∑ w ∈ packet K j, w.fraction s) atTop (𝓝 (formGrad K s)) := by
  choose g hg using fun j ↦ peel (packet K j)
  have h := (tendsto_const_nhds (x := formGrad K s)).sub
    (((residual_diff hg s).sub (residual_diff hg (1-s))).div_const 2)
  rw [sub_zero, zero_div, sub_zero] at h
  refine h.congr fun j ↦ ?_
  have jet := xi_jet K hs
  simp only [Spectrum.fraction, ← Finset.sum_div, Finset.sum_sub_distrib, sub_sub_sub_cancel_right]
  rw [eq_sub_of_add_eq ((hg j).xi_pitch jet.nz).symm,
    eq_sub_of_add_eq ((hg j).xi_pitch ((xi_symm K _).trans_ne jet.nz)).symm, pitch_symm, jet.logDeriv_eq]
  ring

end OAI.NumberTheory.RankCircuits.Zeta
