-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import OAI.NumberTheory.RankCircuits.Cash

/-! Moments on [0,1] and uniqueness. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta.Moments


open Set MeasureTheory Filter

variable {𝕜 : Type*} [RCLike 𝕜]

abbrev I := Icc (0:ℝ) 1

structure Moment (n : ℕ) (f : ℝ → 𝕜) (v : 𝕜) : Prop where
  cont : ContinuousOn (fun x : ℝ ↦ (x:𝕜)^n * f x) I
  val : ((n+2:𝕜)*(n+1)) * (∫ x in (0:ℝ)..1, (x:𝕜)^n * f x) = v

namespace Moment

variable {n : ℕ} {f g : ℝ → 𝕜} {a b : 𝕜}

lemma int (h : Moment n f a) : IntervalIntegrable (fun x : ℝ ↦ (x:𝕜)^n * f x) volume (0:ℝ) 1 :=
  h.cont.intervalIntegrable_of_Icc zero_le_one

lemma add (hf : Moment n f a) (hg : Moment n g b) : Moment n (fun x ↦ f x + g x) (a+b) where
  cont := by simp only [mul_add]; exact hf.cont.add hg.cont
  val := by
    rw [← hf.val, ← hg.val]
    simp only [mul_add, intervalIntegral.integral_add hf.int hg.int]

lemma sub (hf : Moment n f a) (hg : Moment n g b) : Moment n (fun x ↦ f x - g x) (a-b) where
  cont := by simp only [mul_sub]; exact hf.cont.sub hg.cont
  val := by simp only [mul_sub, intervalIntegral.integral_sub hf.int hg.int, hf.val, hg.val]

lemma smul (c : 𝕜) (hf : Moment n f a) : Moment n (fun x ↦ c * f x) (c*a) := by
  constructor <;> simp only [mul_left_comm _ c]
  · exact continuousOn_const.mul hf.cont
  · rw [intervalIntegral.integral_const_mul, mul_left_comm _ c, hf.val]

lemma div (c : 𝕜) (hf : Moment n f a) : Moment n (fun x ↦ f x / c) (a/c) := by
  simpa only [div_eq_inv_mul] using hf.smul c⁻¹

lemma reval (hf : Moment n f a) (e : a = b) : Moment n f b := e ▸ hf

lemma cast {f : ℝ → ℝ} {a : ℝ} (hf : Moment n f a) :
    Moment n (fun x ↦ (f x : ℂ)) (a : ℂ) where
  cont := by simpa [Function.comp_def] using (Complex.continuous_ofReal.comp_continuousOn hf.cont)
  val := by rw [← hf.val]; simp [← intervalIntegral.integral_ofReal]

lemma tsum_both {ι : Type*} [Countable ι] {F : ι → ℝ → 𝕜} {v : ι → 𝕜} {u : ι → ℝ}
    (hm : ∀ i, Moment n (F i) (v i)) (hu : Summable u)
    (hb : ∀ i, ∀ x ∈ I, ‖(x:𝕜)^n * F i x‖ ≤ u i) :
    Moment n (fun x ↦ ∑' i, F i x) (∑' i, v i) ∧ Summable v := by
  have aeI : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), x ∈ I :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦ Ioc_subset_Icc_self hx
  have hs : HasSum (fun i ↦ ∫ x in (0:ℝ)..1, (x:𝕜)^n * F i x)
      (∫ x in (0:ℝ)..1, (x:𝕜)^n * ∑' i, F i x) := by
    simp only [intervalIntegral.integral_of_le zero_le_one, ← tsum_mul_left]
    refine hasSum_integral_of_dominated_convergence (fun i _ ↦ u i)
      (fun i ↦ (hm i).int.1.aestronglyMeasurable) (fun i ↦ aeI.mono fun _ hx ↦ hb i _ hx)
      (Eventually.of_forall (fun _ ↦ hu)) (integrable_const _) (aeI.mono fun x hx ↦ ?_)
    exact (hu.of_norm_bounded (fun i ↦ hb i _ hx)).hasSum
  have hv := (hs.mul_left _).congr_fun fun i ↦ (hm i).val.symm
  refine ⟨⟨?_,hv.tsum_eq.symm⟩,hv.summable⟩
  simp only [← tsum_mul_left]
  exact continuousOn_tsum (fun i ↦ (hm i).cont) hu hb

end Moment

private lemma real_unique {f : ℝ → ℝ} (hc : ContinuousOn f I)
    (h : ∀ n : ℕ, ∫ x in (0:ℝ)..1, (x^2)^n * f x = 0) {x : ℝ} (hx : x ∈ I) :
    f x = 0 := by
  by_contra hn
  let L := ∫ x in (0:ℝ)..1, (f x)^2
  have hp : 0 < L :=
    intervalIntegral.integral_pos zero_lt_one (hc.pow _) (fun _ _ ↦ sq_nonneg _)
      ⟨_,hx,sq_pos_of_ne_zero hn⟩
  have hi (p : Polynomial ℝ) :
      IntervalIntegrable (fun x ↦ p.eval (x^2) * f x) volume 0 1 :=
    ((p.continuous.comp (continuous_id'.pow _)).continuousOn.mul hc).intervalIntegrable_of_Icc
      zero_le_one
  have hz (p : Polynomial ℝ) : ∫ x in (0:ℝ)..1, p.eval (x^2) * f x = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q ih jh =>
      simp only [Polynomial.eval_add, add_mul, intervalIntegral.integral_add (hi p) (hi q),
        ih, jh, add_zero]
    | monomial n a =>
      simp only [Polynomial.eval_monomial, mul_assoc, intervalIntegral.integral_const_mul,
        h, mul_zero]
  have hsqrt : MapsTo Real.sqrt I I := by
    rintro y ⟨h0,h1⟩
    exact ⟨Real.sqrt_nonneg _, by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                   let q3 := Cash.Proof.pre y 1 Cash.Proof.eps
                                   have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 y) q4
                                   have q6 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q5 q6
                                   have q8 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q7 h1
                                   have q10 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 q10
                                   have q13 := fun (q9 : y < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 q9
                                   have q15 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q2 √y)
                                   have q16 := Cash.Proof.preB √y _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                   have q18 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (√y) 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q19 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q15 q17) q18
                                   have q20 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√y) 2 Cash.Proof.eps))
                                   have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 y) q19 q20
                                   have q23 := fun (q14 : √y ^ 2 = y) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q21 q14
                                   have q24 := And.left (And.right (And.right (Cash.Rules.realSqrt y)))
                                   have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                   have q27 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                   have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 y) q26 q27
                                   have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 h0
                                   have q30 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q32 := fun (q25 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q25 q29 q30)
                                   have q33 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q33
                                   have q35 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√y) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                   have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 √y) q34 q35
                                   have q38 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√y) 1 Cash.Proof.eps))
                                   have q40 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (√y) 1 Cash.Proof.eps)
                                   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q40 rfl
                                   have q42 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√y) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√y) 2 Cash.Proof.eps))
                                   have q46 := Cash.Proof.both _ _ _ _ _ _ _ q33 q30 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                   have q48 := fun (q1 : ¬√y ≤ 1) => have q37 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 (Cash.Proof.negLE _ _ _ q1) :); have q39 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2
                                     (⟨1, 0, 0⟩) rfl) q37 (Cash.Proof.right0 _ _ _ _ _ q33 q38) :); have q43 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q39 q37 (Cash.Proof.mulR _ _ _ _ _ _ q41 q17 q42) :);
                                     have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left (Or.imp q13 q23 q24) q32) q43 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q27) (@Cash.Proof.aj ℝ _ _ _)) :); have q45 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q44 q37 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :); have q47 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q45 q46 :); (Cash.Proof.hfalse q47 :)
                                   exact Classical.byContradiction q48)⟩
  obtain ⟨p,hq⟩ := exists_polynomial_near_of_continuousOn 0 1 _
    (hc.comp Real.continuous_sqrt.continuousOn hsqrt) (√(L/2)) (by positivity)
  have hh : L ≤ L/2 := calc
    _ ≤ ∫ y in (0:ℝ)..1, 2 * (p.eval (y^2) * f y) + L/2 := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hc.pow 2).intervalIntegrable_of_Icc zero_le_one)
        (((hi p).const_mul _).add intervalIntegrable_const) ?_
      rintro y ⟨hy,hy'⟩
      have he := hq (y^2) ⟨by (set_option backward.isDefEq.respectTransparency false in
                               let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               have q3 := Cash.Proof.preB y _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                               have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q3 rfl
                               have q5 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q2 y)
                               have q6 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre y 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q7 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q5 q4) q6
                               have q8 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 2 Cash.Proof.eps))
                               have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q7 q8
                               have q12 := fun (q1 : ¬0 ≤ y ^ 2) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (Cash.Proof.negLE _ _ _ q1) :); have q11 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.hsq _ _ q4) q10 q6 :);
                                 (Cash.Proof.hfalse q11 :)
                               exact Classical.byContradiction q12), by (set_option backward.isDefEq.respectTransparency false in
                                                                         let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                         have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                         have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                                                                         have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 y) q3 q4
                                                                         have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 hy
                                                                         have q7 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 y) q7
                                                                         have q9 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                                                                         have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q8 q9
                                                                         have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 hy'
                                                                         have q12 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre y 1 Cash.Proof.eps)
                                                                         have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                                                                         have q14 := Cash.Proof.preB y _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                                                         have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q14 rfl
                                                                         have q16 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 2 Cash.Proof.eps))
                                                                         have q17 := Cash.Proof.hmul _ _ _ _ _ q6 q11 (Cash.Proof.mulR _ _ _ _ _ _ q13 q15 q16)
                                                                         have q18 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q2 y)
                                                                         have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                                                         have q20 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q20
                                                                         have q22 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                         have q23 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q18 q19) q21 q22
                                                                         have q26 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre y 2 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q27 := Cash.Proof.both _ _ _ _ _ _ _ q26 q7 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                         have q29 := fun (q1 : ¬y ^ 2 ≤ 1) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (Cash.Proof.negLE _ _ _ q1) :);
                                                                           have q25 := (Cash.Proof.hadd _ _ _ _ _ q24 q11 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                           (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q28 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q17 q25 q27 :);
                                                                           (Cash.Proof.hfalse q28 :)
                                                                         exact Classical.byContradiction q29)⟩
      simp only [Function.comp_apply, Real.sqrt_sq hy] at he
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q3 := Polynomial.eval (y ^ 2) p
       let q4 := L / 2
       let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q7 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q8 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 2) q7
       let q9 := ∫ (x : ℝ) in 0..1, f x ^ 2
       let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
       have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q10) (@Eq.refl Bool true)
       have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q9) q8 q11
       have q13 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       let q14 := Cash.Proof.leaf ⟨1, 0, 1⟩ q10
       let q15 := Cash.Proof.leaf ⟨0, 1, 1⟩ q10
       have q16 := @Cash.Proof.normNeg ℝ _ q4 q14 q15 (Eq.trans (@Cash.Rules.div_rule ℝ q6 L 2) q12) q13
       have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q16 (@Cash.Proof.azl ℝ q6 q15)
       have q19 := fun (q5 : q4 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 q5
       let q21 := √q4
       have q23 := fun (q20 : 0 < q21) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q21 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q21) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ _ _))
         (@Cash.Proof.azr ℝ _ _)) q20
       have q24 := And.right (And.right (And.right (Cash.Rules.realSqrt q4)))
       have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q9 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q9) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ _ _))
         (@Cash.Proof.azr ℝ _ _)) hp
       have q27 := Cash.Proof.hmul _ _ _ _ _ q26 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q11
       have q28 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
       have q30 := fun (q25 : Cash.Proof.Holds Cash.Proof.Kind.ge q15) => have q29 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q27 q28 :); (Cash.Proof.hfalse q29 :)
       have q31 := Or.resolve_left (Or.imp q19 q23 (And.right q24)) q30
       let q32 := |q3 - f y|
       let q33 := Cash.Proof.pre q32 1 Cash.Proof.eps
       have q34 := @Cash.Proof.cLeaf ℝ q6 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q32) q34
       let q36 := Cash.Proof.pre q21 1 Cash.Proof.eps
       have q37 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q36) (Cash.Proof.leaf ⟨0, 1, 0⟩ q33)
       have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q21) q35 q37
       have q39 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q38 he
       have q40 := Cash.Proof.preB q21 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
       have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
       have q42 := Cash.Proof.preR q32 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q36)
       have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q42 (@Eq.refl Bool true)
       let q44 := Cash.Proof.pre q32 1 q36
       let q45 := Cash.Proof.pre q21 2 Cash.Proof.eps
       have q46 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q44) (Cash.Proof.leaf ⟨1, 0, 0⟩ q45)
       have q47 := Cash.Proof.hmul _ _ _ _ _ q31 q39 (Cash.Proof.mulR _ _ _ _ _ _ q43 q41 q46)
       have q50 := fun (q48 : q4 < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 q48
       have q52 := @Cash.Proof.cLeaf ℝ q6 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.powDouble ℝ _ q21 1 _ _ (@Cash.Proof.normPowOne ℝ _ q21 _ (@Cash.Proof.normAtom ℝ q6 q21)) q41) q52
       let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
       have q55 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 L 2) q12) q53 (@Cash.Proof.aj ℝ q6 q14 q54)
       have q57 := fun (q51 : q21 ^ 2 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q55 q51
       have q58 := And.left (And.right (And.right (Cash.Rules.realSqrt q4)))
       have q61 := fun (q59 : Cash.Proof.Holds Cash.Proof.Kind.gt q15) => have q60 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q59 q27 q28 :); (Cash.Proof.hfalse q60 :)
       let q62 := Cash.Proof.pre (f y) 1 Cash.Proof.eps
       have q63 := @Cash.Proof.cLeaf ℝ q6 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (f y)) q63
       have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q64 (@Cash.Proof.ajs ℝ _ _ _)
       have q66 := @Cash.Proof.cLeaf ℝ q6 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q67 := Cash.Proof.pre q3 1 Cash.Proof.eps
       have q68 := @Cash.Proof.cLeaf ℝ q6 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q69 := Cash.Proof.both _ _ _ _ _ _ _ q66 q68 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q70 := @Cash.Proof.cLeaf ℝ q6 q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q71 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q62) (Cash.Proof.leaf ⟨0, 1, 0⟩ q67) (Cash.Proof.leaf ⟨0, 1, 0⟩ q62) (Cash.Proof.leaf ⟨1, 0, 0⟩ q67) Cash.Proof.z Cash.Proof.z Cash.Proof.z q63 q70
         (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q72 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q65 q69) q71
       have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q32) q72 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       have q74 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 (q3 - f y)))
       have q75 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q73 (And.left q74)
       have q76 := And.left (And.right (@Cash.Rules.abs_rule ℝ q6 (q3 - f y)))
       have q77 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q32 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q32) (Cash.Proof.normNeg _ _ _ q65 q69) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
         (@Cash.Proof.aj ℝ _ _ _))) q76
       have q78 := Cash.Proof.preB (f y) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
       have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q78 rfl
       have q80 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q62)
       have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q80 rfl
       have q82 := @Cash.Proof.preL ℝ _ (f y) Cash.Proof.eps q33 q33 1 (@Cash.Proof.epsL ℝ q6 q33)
       have q83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q82 (@Eq.refl Bool true)
       let q84 := Cash.Proof.pre q3 1 q62
       let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q84
       let q86 := Cash.Proof.pre (f y) 1 q33
       have q87 := @Cash.Proof.ajs ℝ q6 q85 (Cash.Proof.leaf ⟨0, 1, 0⟩ q86)
       have q88 := Cash.Proof.mulR _ _ _ _ _ _ q79 (Cash.Proof.mulR _ _ _ _ _ _ q81 q83 q87) (@Cash.Proof.aj ℝ _ _ _)
       have q89 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q62)
       have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 rfl
       have q91 := @Cash.Proof.preR ℝ _ (f y) q33 Cash.Proof.eps q33 1 (@Cash.Proof.epsR ℝ q6 q33)
       have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 (@Eq.refl Bool true)
       have q93 := @Cash.Proof.ajs ℝ q6 q85 (Cash.Proof.leaf ⟨1, 0, 0⟩ q86)
       have q94 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
       have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q94 rfl
       have q96 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q33)
       have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 (@Eq.refl Bool true)
       let q98 := Cash.Proof.pre q3 2 Cash.Proof.eps
       let q99 := Cash.Proof.leaf ⟨0, 1, 0⟩ q98
       let q100 := Cash.Proof.pre q3 1 q33
       have q101 := @Cash.Proof.aj ℝ q6 q99 (Cash.Proof.leaf ⟨1, 0, 0⟩ q100)
       have q102 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q33)
       have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q102 (@Eq.refl Bool true)
       have q104 := Cash.Proof.preB q32 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
       have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 (@Eq.refl Bool true)
       let q106 := Cash.Proof.pre q32 2 Cash.Proof.eps
       let q107 := Cash.Proof.leaf ⟨1, 0, 0⟩ q106
       have q108 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q100) q107
       have q109 := @Cash.Proof.cLeaf ℝ q6 q100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q110 := Cash.Proof.node q99 q107
       have q111 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q99 q107) q109 (@Cash.Proof.azr ℝ q6 q110)
       have q112 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q95 q97 q101) (Cash.Proof.mulR _ _ _ _ _ _ q103 q105 q108) q111
       have q113 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q90 q92 q93) q112 (@Cash.Proof.ajs ℝ _ _ q110)
       let q114 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (f y) 2 Cash.Proof.eps)
       have q115 := @Cash.Proof.cLeaf ℝ q6 q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q116 := @Cash.Proof.aLeaf ℝ q6 q84 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
       let q117 := Cash.Proof.leaf ⟨2, 0, 0⟩ q84
       have q118 := Cash.Proof.both _ _ _ _ _ _ _ q115 q116 (@Cash.Proof.azl ℝ q6 q117)
       have q119 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q114 q110) q117
       have q120 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q114 q110) q118 q119
       have q121 := Cash.Proof.hmul _ _ _ _ _ q75 q77 (Cash.Proof.mulL _ _ _ _ _ _ q88 q113 q120)
       have q122 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q32 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q32) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
         (@Cash.Proof.azr ℝ _ _)) (And.left (@Cash.Rules.abs_rule ℝ q6 (q3 - f y)))
       have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q104 rfl
       have q124 := Cash.Proof.preL q32 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q36)
       have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q124 (@Eq.refl Bool true)
       let q126 := Cash.Proof.leaf ⟨0, 1, 0⟩ q106
       let q127 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
       have q128 := Cash.Proof.mulR _ _ _ _ _ _ q123 q125 (@Cash.Proof.ajs ℝ q6 q126 q127)
       have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
       have q130 := @Cash.Proof.hsq ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q67) (Cash.Proof.leaf ⟨1, 0, 0⟩ q98) q129
       have q131 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.node q127 q126) (Cash.Proof.leaf ⟨1, 0, 0⟩ q98)
       have q132 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q122 q39 q128) q130 q131
       have q133 := @Cash.Proof.cLeaf ℝ q6 q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q134 := @Cash.Proof.cLeaf ℝ q6 q106 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q135 := @Cash.Proof.right1 ℝ _ q127 q126 q107 Cash.Proof.z q127 q134 (@Cash.Proof.azr ℝ q6 q127)
       have q136 := @Cash.Proof.both ℝ _ q99 q107 (Cash.Proof.leaf ⟨1, 0, 0⟩ q98) (Cash.Proof.node q127 q126) Cash.Proof.z q127 q127 q133 q135 (@Cash.Proof.azl ℝ q6 q127)
       have q137 := Cash.Proof.left1 _ _ _ _ _ q136 (@Cash.Proof.aj ℝ q6 q114 q127)
       have q138 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q114 q127) q117
       have q139 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q121 q132 (Cash.Proof.left0 _ _ _ _ _ q137 q138)
       have q140 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Or.resolve_left (Or.imp q50 q57 q58) q61) q139 (@Cash.Proof.right0 ℝ _ _ q117 _ _ _ (@Cash.Proof.both ℝ _ q14 q54 q114 q127 _ _ _ (@Cash.Proof.ajs ℝ _ q14 q114)
         (@Cash.Proof.ajs ℝ _ q54 q127) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q117))
       have q141 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 (f y))
       have q142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 rfl
       have q143 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q84) (@Eq.refl Bool true)
       have q144 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 (f y)) q90
       have q145 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) q144 q143
       have q146 := Cash.Proof.normAdd _ _ _ _ _ q145 (Eq.trans (@Cash.Rules.div_rule ℝ q6 L 2) q12) (@Cash.Proof.ajs ℝ q6 q117 q14)
       have q147 := @Cash.Proof.cLeaf ℝ q6 q84 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q148 := @Cash.Proof.both ℝ _ q14 q117 q15 (Cash.Proof.leaf ⟨0, 2, 0⟩ q84) Cash.Proof.z Cash.Proof.z Cash.Proof.z q13 q147 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q149 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q141 q142) (Cash.Proof.normNeg _ _ _ q146 q148) (@Cash.Proof.right0 ℝ _ q15 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q15) (@Cash.Proof.aj ℝ _ _ _))
       have q151 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (f y) 2 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q152 := Cash.Proof.both _ _ _ _ _ _ _ q151 q13 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       let q153 := Cash.Proof.node q127 q54
       have q154 := Cash.Proof.left0 _ _ _ _ _ q152 (@Cash.Proof.azl ℝ q6 q153)
       have q155 := Cash.Proof.both _ _ _ _ _ _ _ q154 q147 (@Cash.Proof.azr ℝ q6 q153)
       have q158 := fun (q1 : ¬f y ^ 2 ≤ 2 * (q3 * f y) + q4) => have q150 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q149 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q156 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q140 q150 q155 :);
         have q157 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q47 q156 (@Cash.Proof.both ℝ _ _ _ q127 q54 _ _ _ (@Cash.Proof.cLeaf ℝ _ q44 _ _ (@Eq.refl Bool true)) q52 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :);
         (Cash.Proof.hfalse q157 :)
       exact Classical.byContradiction q158)
    _ = _ := by
      rw [intervalIntegral.integral_add ((hi p).const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, hz]
      simp
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q4 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
   have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 2) q4
   have q6 := @Cash.Proof.normAtom ℝ q2 (∫ (x : ℝ) in 0..1, f x ^ 2)
   have q7 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (∫ (x : ℝ) in 0..1, f x ^ 2) 1 Cash.Proof.eps)
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q7 (@Eq.refl Bool true)
   have q9 := Eq.trans (@Cash.Rules.div_rule ℝ q2 L 2) (Cash.Proof.normMul _ _ _ _ _ q6 q5 q8)
   have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (∫ (x : ℝ) in 0..1, f x ^ 2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre (∫ (x : ℝ) in 0..1, f x ^ 2) 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
   have q12 := Cash.Proof.normSub _ _ _ _ _ q9 (Cash.Proof.normNeg _ _ _ q6 q10) q11
   have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 hh
   have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ q6 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) hp
   have q15 := Cash.Proof.hmul _ _ _ _ _ q14 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) q8
   have q16 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q15 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
   exact Classical.byContradiction (fun (q1 : ¬False) => Cash.Proof.hfalse q16))

lemma moment_unique {f g : ℝ → ℂ}
    (h : ∀ n : ℕ, ∃ v, Moment (2*n+2) f v ∧ Moment (2*n+2) g v)
    {x : ℝ} (hx : x ∈ Ioc 0 1) : f x = g x := by
  let d (x) := f x - g x
  have hd (n) : Moment (2*n+2) d 0 := by
    obtain ⟨v,hf,hg⟩ := h n
    exact (hf.sub hg).reval (sub_self _)
  let e (y : ℝ) := (y : ℂ)^2 * d y
  have hc : ContinuousOn e I := (hd 0).cont
  have hh (L : ℂ →L[ℝ] ℝ) : L (e x) = 0 := by
    refine real_unique (L.continuous.comp_continuousOn hc) ?_ (Ioc_subset_Icc_self hx)
    intro n
    have he (y : ℝ) : (y^2)^n * (L ∘ e) y = L ((y : ℂ)^(2*n+2)*d y) := by
      rw [Function.comp_apply, ← smul_eq_mul, ← map_smul]
      simp [e, pow_add, pow_mul, mul_assoc]
    simp only [he]
    erw [L.intervalIntegral_comp_comm (hd n).int,
      (mul_eq_zero.mp (hd n).val).resolve_left (by norm_cast), map_zero]
  have h0 : e x = 0 := Complex.ext (hh Complex.reCLM) (hh Complex.imCLM)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx.1.ne')))

end OAI.NumberTheory.RankCircuits.Zeta.Moments
