-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.BasicMoment
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.PSeries

/-! Archimedean term and harmonic-number moments. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open Real Filter

def arch_piece (k n : ℕ) (x : ℝ) :=
  (1-x^(k*(n+1)+1))/((n+1)*(k*(n+1)+1 : ℝ))

def arch_series (k : ℕ) (x : ℝ) := ∑' n, arch_piece k n x

def arch (k : ℕ) (x : ℝ) :=
  k * (1-x+x*log x) - arch_series k x

private def H (m : ℕ) := ∑ n ∈ Finset.range m, (n+1 : ℝ)⁻¹

private lemma H_succ (m) : H (m+1) = H m + (m+1 : ℝ)⁻¹ := Finset.sum_range_succ _ _

private lemma telescope (f : ℕ → ℝ) (h : ∀ n, f (n+1) ≤ f n)
    (ht : Tendsto f atTop (nhds 0)) :
    HasSum (fun n ↦ f n - f (n+1)) (f 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ sub_nonneg.mpr (h n))]
  simp_rw [Finset.sum_range_sub']
  simpa using ht.const_sub (f 0)

private lemma diffs (m : ℕ) :
    HasSum (fun n : ℕ ↦ (n+1 : ℝ)⁻¹ - (n+m+1 : ℝ)⁻¹) (H m) := by
  induction m with
  | zero => simp [H]
  | succ m ih =>
    have ht : Tendsto (fun n : ℕ ↦ (n+m+1 : ℝ)⁻¹) atTop (nhds 0) := by
      simpa [Function.comp_def] using
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp (tendsto_add_atTop_nat m)
    have h := telescope _ (fun n ↦ by gcongr; omega) ht
    simp only [Nat.cast_zero, zero_add] at h
    rw [H_succ]
    refine (ih.add h).congr_fun (fun n ↦ ?_)
    push_cast
    ring_nf

open Moments

private lemma sqsum : Summable (fun n : ℕ ↦ 1/(n+1:ℝ)^2) := by
  simpa [Function.comp_def] using
    (summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective

lemma arch_piece_bound {k : ℕ} (hk : 0 < k) (n : ℕ) {x : ℝ} (hx : x ∈ I) :
    ‖arch_piece k n x‖ ≤ 1/(n+1:ℝ)^2 := by
  have hpow : x^(k*(n+1)+1) ≤ 1 := pow_le_one₀ hx.1 hx.2
  rw [arch_piece, Real.norm_of_nonneg
    (div_nonneg (sub_nonneg.mpr hpow) (by positivity))]
  exact div_le_div₀ (by norm_num) (by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := k * (n + 1)
                                       let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                       have q6 := fun (q3 : 0 ≤ x ^ q2) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                         (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q3
                                       let q8 := Cash.Proof.pre x 1 Cash.Proof.eps
                                       have q9 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 x) q9
                                       have q11 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                       have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q10 q11
                                       have q14 := fun (q7 : x < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 q7
                                       have q15 := Or.imp q6 q14 (And.left (@Cash.Rules.powFacts ℝ q4 x q2))
                                       have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                       have q18 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                                       have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 x) q17 q18
                                       have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (And.left hx)
                                       have q21 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q23 := fun (q16 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q16 q20 q21)
                                       have q24 := Cash.Proof.preL (x ^ q2) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q8)
                                       have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                                       have q26 := Cash.Proof.hmul _ _ _ _ _ (Or.resolve_right q15 q23) q20 q25
                                       have q27 := Eq.trans (@Cash.Rules.powAdd ℝ q4 x q2 1) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normPowOne ℝ _ x _ (@Cash.Proof.normAtom ℝ q4 x)) q25)
                                       have q28 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (x ^ q2) 1 q8) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q27 q28) (@Cash.Proof.aj ℝ _ _ _)
                                       have q30 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q30
                                       have q32 := Cash.Proof.normSub _ _ _ _ _ q29 q31 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q30 (@Cash.Proof.azl ℝ _ _))
                                       have q35 := fun (q1 : ¬1 - x ^ (q2 + 1) ≤ 1) => have q33 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q32 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                         have q34 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q26 q33 q28 :); (Cash.Proof.hfalse q34 :)
                                       exact Classical.byContradiction q35)) (by positivity) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                  let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                  have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                                  let q4 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
                                                                                                  let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                                                                                  have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q3 (@Cash.Proof.azr ℝ q2 q5)
                                                                                                  have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (@Cash.Rules.natNonneg ℝ q2 n)
                                                                                                  have q8 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q5
                                                                                                  have q9 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q7 q8
                                                                                                  have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
                                                                                                  have q11 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                                                                                  have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                                                                                                  let q13 : ℝ := Cash.Proof.pre (Nat.cast n) 2 Cash.Proof.eps
                                                                                                  let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                                                                                                  have q15 := Cash.Proof.mulR _ _ _ _ _ _ q10 q12 (@Cash.Proof.ajs ℝ q2 q5 q14)
                                                                                                  have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                                                  have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q4) rfl
                                                                                                  have q18 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q14
                                                                                                  have q19 := @Cash.Proof.aLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                  have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                  have q21 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q16 q17 q8) q15 q20
                                                                                                  have q22 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q9 q9 q21
                                                                                                  have q23 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                                                  have q24 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q2) (@Cash.Proof.normOne ℝ q2) q23
                                                                                                  have q25 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                  have q26 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q24 q25
                                                                                                  let q27 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
                                                                                                  let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                                                                                                  have q29 := @Cash.Proof.ajs ℝ q2 q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                                  have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q26 q29
                                                                                                  have q31 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 0 k rfl hk
                                                                                                  have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q13) rfl
                                                                                                  have q33 := Cash.Proof.preL (Nat.cast n) _ _ _ 2 (@Cash.Proof.epsL ℝ q2 q27)
                                                                                                  have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                                                                                  have q35 := Cash.Proof.mulR _ _ _ _ _ _ q32 q34 (@Cash.Proof.ajs ℝ _ _ _)
                                                                                                  have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                                                  have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q27) rfl
                                                                                                  have q38 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q28
                                                                                                  have q39 := @Cash.Proof.aj ℝ q2 q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
                                                                                                  let q40 := Cash.Proof.pre (Nat.cast n) 2 q27
                                                                                                  let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                                                                                                  have q42 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q41
                                                                                                  let q43 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q41
                                                                                                  let q44 := Cash.Proof.node q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
                                                                                                  have q45 := Cash.Proof.both _ _ _ _ _ _ _ q42 q39 (@Cash.Proof.aj ℝ q2 q43 q44)
                                                                                                  have q46 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q36 q37 q38) q35 q45
                                                                                                  have q47 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
                                                                                                  have q48 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q27)
                                                                                                  have q49 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q48 rfl
                                                                                                  have q50 := Cash.Proof.mulR _ _ _ _ _ _ q47 q49 (@Cash.Proof.ajs ℝ _ _ _)
                                                                                                  let q51 := Cash.Proof.pre (Nat.cast n) 1 q27
                                                                                                  let q52 := Cash.Proof.leaf ⟨2, 0, 0⟩ q51
                                                                                                  have q53 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q43 q44) (Cash.Proof.node q52 (Cash.Proof.leaf ⟨0, 2, 0⟩ q4))
                                                                                                  have q54 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q22 (Cash.Proof.certify _ _ _ _ q30 q31) (Cash.Proof.mulL _ _ _ _ _ _ q46 q50 q53)
                                                                                                  have q55 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q5 _ _ (@Cash.Proof.normAtom ℝ q2
                                                                                                    (Nat.cast n)) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ q5 _))) q21
                                                                                                  have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q27) rfl
                                                                                                  have q57 := Cash.Proof.preR (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q27)
                                                                                                  have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
                                                                                                  have q59 := Cash.Proof.mulR _ _ _ _ _ _ q56 q58 (@Cash.Proof.aj ℝ _ q28 _)
                                                                                                  have q60 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) (@Cash.Proof.normAdd ℝ _ _ _ q5 _ _
                                                                                                    (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ q5 _)) q59
                                                                                                  have q61 := Cash.Proof.normAdd _ _ _ _ _ q60 (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.left0 ℝ _ q28 _ _ _ _ (@Cash.Proof.ajs ℝ _ q28 _)
                                                                                                    (@Cash.Proof.aj ℝ _ _ _))
                                                                                                  have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q51) rfl
                                                                                                  have q63 := Cash.Proof.mulR _ _ _ _ _ _ (@Cash.Proof.mulR ℝ _ _ q28 _ _ q28 _ q16 q37 (@Cash.Proof.aj ℝ _ _ q28)) q62 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                  have q64 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 q27)
                                                                                                  have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
                                                                                                  have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                                                                                                  have q67 := Cash.Proof.mulR _ _ _ _ _ _ q10 q66 (@Cash.Proof.ajs ℝ _ q5 _)
                                                                                                  have q68 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q51) q5) q41
                                                                                                  have q69 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q41
                                                                                                  let q70 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q41
                                                                                                  have q71 := Cash.Proof.left0 _ _ _ _ _ q69 (@Cash.Proof.aj ℝ q2 q70 q28)
                                                                                                  have q72 := @Cash.Proof.aLeaf ℝ q2 q51 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                  have q73 := Cash.Proof.right0 _ _ _ _ _ q72 (@Cash.Proof.aj ℝ q2 q52 q5)
                                                                                                  have q74 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q70 q28) (Cash.Proof.node q52 q5)
                                                                                                  have q75 := Cash.Proof.mulL _ _ _ _ _ _ q63 (Cash.Proof.mulR _ _ _ _ _ _ q67 q65 q68) (Cash.Proof.both _ _ _ _ _ _ _ q71 q73 q74)
                                                                                                  have q76 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q5 _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n))
                                                                                                    (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ q5 _)) q61 q75
                                                                                                  have q77 := @Cash.Proof.cLeaf ℝ q2 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                  have q78 := @Cash.Proof.cLeaf ℝ q2 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                  have q79 := Cash.Proof.both _ _ _ _ _ _ _ q25 q78 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                                  have q80 := Cash.Proof.both _ _ _ _ _ _ _ q79 q77 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                                  have q81 := @Cash.Proof.cLeaf ℝ q2 q51 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                  have q82 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                  have q83 := Cash.Proof.both _ _ _ _ _ _ _ q81 q82 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                                  have q84 := Cash.Proof.both _ _ _ _ _ _ _ q80 q83 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                                  have q85 := @Cash.Proof.ajs ℝ q2 q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q27)
                                                                                                  let q86 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
                                                                                                  have q87 := Cash.Proof.right0 _ _ _ _ _ q25 (@Cash.Proof.azl ℝ q2 q86)
                                                                                                  let q88 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q27) q14
                                                                                                  have q89 := Cash.Proof.both _ _ _ _ _ _ _ q87 q85 (@Cash.Proof.aj ℝ q2 q86 q88)
                                                                                                  have q90 := @Cash.Proof.aLeaf ℝ q2 q4 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                  let q91 := Cash.Proof.leaf ⟨0, 2, 0⟩ q51
                                                                                                  have q92 := Cash.Proof.right1 _ _ _ _ _ q90 (@Cash.Proof.aj ℝ q2 q91 q5)
                                                                                                  have q93 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q86 q88) (Cash.Proof.node q91 q5)
                                                                                                  have q94 := Cash.Proof.normSub _ _ _ _ _ q55 (Cash.Proof.normNeg _ _ _ q76 q84) (Cash.Proof.both _ _ _ _ _ _ _ q89 q92 q93)
                                                                                                  have q98 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                  have q99 := Cash.Proof.both _ _ _ _ _ _ _ q81 q98 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                                  have q100 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                  have q101 := Cash.Proof.both _ _ _ _ _ _ _ q100 q78 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                                  have q102 := @Cash.Proof.cLeaf ℝ q2 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                  have q103 := Cash.Proof.both _ _ _ _ _ _ _ q77 q102 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                                  have q104 := @Cash.Proof.both ℝ _ q43 q44 (Cash.Proof.node (Cash.Proof.leaf
                                                                                                    ⟨1, 0, 0⟩ Cash.Proof.eps) q86) q88 Cash.Proof.z Cash.Proof.z Cash.Proof.z q101 q103 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                                  have q105 := Cash.Proof.both _ _ _ _ _ _ _ q104 q99 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                                  have q107 := fun (q1 : @Not (@LE.le ℝ _ ((Nat.cast n + 1) ^ 2) ((Nat.cast n + 1) * (Nat.cast k * (Nat.cast n + 1) + 1)))) =>
                                                                                                    have q95 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q94 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                                                                    have q96 := (Cash.Proof.hadd _ _ _ _ _ q95 q7 (@Cash.Proof.left1 ℝ _ _ _ q5 _ _ (@Cash.Proof.left1 ℝ _ q91 q5 q5 _ _ q19
                                                                                                    (@Cash.Proof.aj ℝ _ q91 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q97 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hpos ℝ q2
                                                                                                    (⟨1, 0, 0⟩) rfl) q96 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q86 q88 _ _ _ (@Cash.Proof.aj ℝ _ _ q86)
                                                                                                    (@Cash.Proof.aj ℝ _ _ q88)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                                                    have q106 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q54 q97 q105 :); (Cash.Proof.hfalse q106 :)
                                                                                                  exact Classical.byContradiction q107))

lemma arch_hasSum {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ∈ I) :
    HasSum (fun n ↦ arch_piece k n x) (arch_series k x) :=
  (sqsum.of_norm_bounded (fun n ↦ arch_piece_bound hk n hx)).hasSum

private lemma series_moment (k n m : ℕ) (hk : 0 < k) (hs : n+2 = k*m) :
    Moment n (arch_series k) (H m) := by
  rw [← (diffs m).tsum_eq]
  refine (Moment.tsum_both (F := arch_piece k) (fun i ↦ ?_) sqsum ?_).1
  · refine (((unit n).sub (pow n _)).div _).reval ?_
    push_cast
    field_simp
    rw [show (n:ℝ) = k*m-2 by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               let q3 : ℝ := Nat.cast k * Nat.cast m - 2
                               let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                               have q6 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)
                               have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast k) _ _ _ 1 q6) rfl
                               have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast k)) (@Cash.Proof.normAtom ℝ q5 (Nat.cast m)) q7
                               have q9 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                               have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 2) q9
                               have q11 := Cash.Proof.normSub _ _ _ _ _ q8 q10 (@Cash.Proof.ajs ℝ _ _ _)
                               let q12 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
                               have q13 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast n)) q13
                               have q15 := Cash.Proof.normSub _ _ _ _ _ q11 q14 (@Cash.Proof.aj ℝ _ _ _)
                               have q16 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt (Nat.cast n) q3) => Cash.Proof.certify _ _ _ _ q15 q4
                               have q18 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                               let q19 : ℝ := Cash.Proof.pre (Nat.cast k) 1 (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)
                               have q20 := @Cash.Proof.cLeaf ℝ q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q21 := Cash.Proof.both _ _ _ _ _ _ _ q18 q20 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                               let q22 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)
                               have q23 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) q22
                               have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast n)) (Cash.Proof.normNeg _ _ _ q11 q21) q23
                               have q25 := fun (q17 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 (Nat.cast n)) => Cash.Proof.certify _ _ _ _ q24 q17
                               let q27 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q19)
                               have q28 := Cash.Proof.both _ _ _ _ _ _ _ q9 q13 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                               have q29 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatAdd ℝ _ n _) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast n)) (@Cash.Proof.normNat ℝ q5 2)
                                 (@Cash.Proof.ajs ℝ _ _ _))) q28
                               have q30 := Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatMul ℝ _ k m) q8) q29 (@Cash.Proof.right0 ℝ _ _ _ _ q27 _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ q27 _))
                               have q31 := @Cash.Proof.sendCmp ℝ q5 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.eq (n + 2) (k * m) hs
                               have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q12) rfl
                               have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                               have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q19) rfl
                               have q35 := Cash.Proof.mulL _ _ _ _ _ _ q33 q34 (@Cash.Proof.aj ℝ _ _ _)
                               have q36 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q19)) (Cash.Proof.leaf ⟨1, 0, 1⟩ q12)
                               have q37 := Cash.Proof.heqMul _ _ _ (Cash.Proof.certify _ _ _ _ q30 q31) (Cash.Proof.mulL _ _ _ _ _ _ q35 q32 q36)
                               have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q12) rfl
                               have q39 := @Cash.Proof.aj ℝ q5 q27 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                               have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                               have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q19) rfl
                               have q42 := Cash.Proof.mulL _ _ _ _ _ _ q40 q41 (@Cash.Proof.aj ℝ _ _ _)
                               have q43 := Cash.Proof.heqMul _ _ _ q37 (Cash.Proof.mulL _ _ _ _ _ _ q42 q38 q39)
                               have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q12) rfl
                               have q45 := @Cash.Proof.aj ℝ q5 q22 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
                               have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                               have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q19) rfl
                               have q48 := Cash.Proof.mulL _ _ _ _ _ _ q46 q47 (@Cash.Proof.aj ℝ _ _ _)
                               have q49 := Cash.Proof.heqMul _ _ _ q43 (Cash.Proof.mulL _ _ _ _ _ _ q48 q44 q45)
                               have q50 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q51 := Cash.Proof.both _ _ _ _ _ _ _ q21 q50 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                               have q53 := fun (q26 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q27 (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 : Cash.Proof.Q } q12))) => Cash.Proof.hfalse
                                 (Cash.Proof.hadd _ _ _ _ _ q26 q49 q51)
                               have q55 := @Cash.Proof.cLeaf ℝ q5 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q56 := Cash.Proof.both _ _ _ _ _ _ _ q9 q55 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                               have q57 := Cash.Proof.both _ _ _ _ _ _ _ q56 q13 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                               have q59 := fun (q1 : ¬Nat.cast n = q3) => have q54 := (Or.resolve_left (Or.imp q16 q25 (Cash.Proof.neCases _ _ _ q1)) q53 :); have q58 := (Cash.Proof.hadd _ _ _ _ _ q54
                                 (Cash.Proof.certify _ _ _ _ q30 q31) q57 :); (Cash.Proof.hfalse q58 :)
                               exact Classical.byContradiction q59)]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 : ℝ := Nat.cast k * Nat.cast m - 2
     let q4 : ℝ := Nat.cast k * (Nat.cast i + 1) + 1
     let q5 := q3 + q4 + 1
     let q6 := (q3 + 2) * (q5 - (q3 + 1)) * (Nat.cast i + Nat.cast m + 1)
     let q7 := q4 * q5 * (Nat.cast i + Nat.cast m + 1 - (Nat.cast i + 1))
     let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q10 := @Cash.Proof.epsR ℝ q9 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
     have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
     let q12 : ℝ := Cash.Proof.pre (Nat.cast i) 1 Cash.Proof.eps
     have q13 := Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q12)
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
     have q15 := Cash.Proof.mulR _ _ _ _ _ _ q11 q14 (@Cash.Proof.ajs ℝ _ _ _)
     have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Nat.cast k)) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q15
     have q17 := Cash.Proof.normAdd _ _ _ _ _ q16 (@Cash.Proof.normOne ℝ q9) (@Cash.Proof.ajs ℝ _ _ _)
     let q18 : ℝ := Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps
     have q19 := Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q18)
     have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
     have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Nat.cast k)) (@Cash.Proof.normAtom ℝ q9 (Nat.cast m)) q20
     have q22 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q9 2) q22
     have q24 := Cash.Proof.normSub _ _ _ _ _ q21 q23 (@Cash.Proof.ajs ℝ _ _ _)
     have q25 := @Cash.Proof.aLeaf ℝ q9 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q26 := Cash.Proof.pre (Nat.cast k) 1 q18
     let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
     let q28 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 q12)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps))
     have q29 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q27 q28)
     have q30 := Cash.Proof.both _ _ _ _ _ _ _ q25 (@Cash.Proof.aj ℝ q9 q27 q28) q29
     have q31 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q24 q17 q30) (@Cash.Proof.normOne ℝ q9) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q26) rfl
     have q33 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre (Nat.cast k) 1 q12)
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
     have q35 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
     have q37 := Cash.Proof.mulR _ _ _ _ _ _ q34 q36 (@Cash.Proof.aj ℝ _ _ _)
     have q38 := Cash.Proof.mulR _ _ _ _ _ _ q32 q37 (@Cash.Proof.aj ℝ q9 q27 q28)
     have q39 := Cash.Proof.preR (Nat.cast m) _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q12)
     have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB (Nat.cast k) _ _ _ 1 1 q39) rfl
     have q41 := Cash.Proof.preB (Nat.cast k) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q9 q18)
     have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
     have q43 := Cash.Proof.mulL _ _ _ _ _ _ q40 q42 (@Cash.Proof.aj ℝ _ _ _)
     have q44 := Cash.Proof.preB (Nat.cast i) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB (Nat.cast k) _ _ _ 1 1 q44) rfl
     have q46 := Cash.Proof.preB (Nat.cast k) _ _ _ 1 1 (@Cash.Proof.epsR ℝ q9 q12)
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
     have q48 := Cash.Proof.mulR _ _ _ _ _ _ q45 q47 (@Cash.Proof.ajs ℝ _ _ _)
     have q49 := Cash.Proof.preB (Nat.cast k) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q9 q12)
     have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
     have q51 := Cash.Proof.preB (Nat.cast k) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
     have q53 := Cash.Proof.mulR _ _ _ _ _ _ q50 q52 (@Cash.Proof.aj ℝ _ _ _)
     have q54 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Nat.cast k) 2 q12) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     let q55 : ℝ := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 2 (Cash.Proof.pre (Nat.cast i) 2 Cash.Proof.eps))
     have q56 := @Cash.Proof.aj ℝ q9 q55 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 2 Cash.Proof.eps))
     have q57 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 2 q12)) (Cash.Proof.node q55 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 2 Cash.Proof.eps)))
     have q58 := Cash.Proof.mulL _ _ _ _ _ _ q48 q53 (Cash.Proof.both _ _ _ _ _ _ _ q54 q56 q57)
     have q59 := Cash.Proof.mulR _ _ _ _ _ _ q43 q58 (@Cash.Proof.aj ℝ _ _ _)
     have q60 := Cash.Proof.mulL _ _ _ _ _ _ q38 q59 (@Cash.Proof.ajs ℝ _ _ _)
     let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
     let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
     have q63 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Nat.cast i)) (@Cash.Proof.normAtom ℝ q9 (Nat.cast m)) (@Cash.Proof.aj ℝ q9 q61 q62)
     have q64 := @Cash.Proof.ajs ℝ q9 q61 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     let q65 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q61
     have q66 := Cash.Proof.left0 _ _ _ _ _ q64 (@Cash.Proof.aj ℝ q9 q65 q62)
     have q67 := Cash.Proof.normAdd _ _ _ _ _ q63 (@Cash.Proof.normOne ℝ q9) q66
     have q68 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Nat.cast i)) (@Cash.Proof.normOne ℝ q9) q64
     have q69 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q70 := @Cash.Proof.cLeaf ℝ q9 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q71 := Cash.Proof.both _ _ _ _ _ _ _ q69 q70 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q72 := Cash.Proof.left0 _ _ _ _ _ q71 (@Cash.Proof.azl ℝ q9 q62)
     have q73 := Cash.Proof.normSub _ _ _ _ _ q67 (Cash.Proof.normNeg _ _ _ q68 q71) q72
     have q74 := Cash.Proof.preB (Nat.cast m) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast k) _ _ _ 2 q74) rfl
     have q76 := Cash.Proof.preB (Nat.cast m) _ _ _ 1 1 (@Cash.Proof.epsR ℝ q9 q12)
     have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast k) _ _ _ 2 q76) rfl
     let q78 := Cash.Proof.pre (Nat.cast k) 2 (Cash.Proof.pre (Nat.cast m) 2 q12)
     let q79 := Cash.Proof.leaf ⟨1, 0, 0⟩ q78
     let q80 : ℝ := Cash.Proof.pre (Nat.cast m) 2 Cash.Proof.eps
     let q81 := Cash.Proof.pre (Nat.cast k) 2 q80
     let q82 := Cash.Proof.leaf ⟨1, 0, 0⟩ q81
     have q83 := Cash.Proof.mulL _ _ _ _ _ _ q77 q75 (@Cash.Proof.ajs ℝ q9 q79 q82)
     have q84 := @Cash.Proof.epsR ℝ q9 (Cash.Proof.pre (Nat.cast i) 2 Cash.Proof.eps)
     have q85 := Cash.Proof.preL (Nat.cast k) _ _ _ 2 (Cash.Proof.preR (Nat.cast m) _ _ _ 1 q84)
     have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
     have q87 := Cash.Proof.preL (Nat.cast k) _ _ _ 2 (@Cash.Proof.epsL ℝ q9 q18)
     have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q87 rfl
     have q89 := Cash.Proof.mulL _ _ _ _ _ _ q86 q88 (@Cash.Proof.ajs ℝ _ _ _)
     have q90 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (Nat.cast k) _ _ _ 2 q39) rfl
     let q91 := Cash.Proof.pre (Nat.cast k) 2 (Cash.Proof.pre (Nat.cast m) 1 q12)
     let q92 := Cash.Proof.leaf ⟨2, 0, 0⟩ q91
     let q93 := Cash.Proof.pre (Nat.cast k) 2 q18
     let q94 := Cash.Proof.leaf ⟨1, 0, 0⟩ q93
     let q95 : ℝ := Cash.Proof.pre (Nat.cast k) 2 (Cash.Proof.pre (Nat.cast m) 1 (Cash.Proof.pre (Nat.cast i) 2 Cash.Proof.eps))
     let q96 := Cash.Proof.leaf ⟨1, 0, 0⟩ q95
     let q97 := Cash.Proof.node q94 q96
     have q98 := Cash.Proof.mulL _ _ _ _ _ _ q90 q89 (@Cash.Proof.aj ℝ q9 q92 q97)
     have q99 := Cash.Proof.mulL _ _ _ _ _ _ q83 q98 (@Cash.Proof.ajs ℝ _ _ _)
     have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast k) _ _ _ 1 q74) rfl
     have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast k) _ _ _ 1 q39) rfl
     let q102 := Cash.Proof.pre (Nat.cast k) 1 (Cash.Proof.pre (Nat.cast m) 1 q12)
     let q103 := Cash.Proof.leaf ⟨1, 0, 0⟩ q102
     have q104 := Cash.Proof.mulL _ _ _ _ _ _ q101 q20 (@Cash.Proof.aj ℝ q9 q103 q27)
     let q105 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 q80)
     let q106 := Cash.Proof.node q103 q27
     have q107 := Cash.Proof.mulL _ _ _ _ _ _ q100 q104 (@Cash.Proof.ajs ℝ q9 q105 q106)
     have q108 := Cash.Proof.mulL _ _ _ _ _ _ q99 q107 (@Cash.Proof.aj ℝ _ _ _)
     have q109 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q17 q31 q60) q73 q108
     have q110 := Cash.Proof.normAdd _ _ _ _ _ q24 (@Cash.Proof.normOne ℝ q9) (@Cash.Proof.left0 ℝ _ _ q27 _ _ _ q25 (@Cash.Proof.aj ℝ _ _ q27))
     have q111 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q112 := @Cash.Proof.cLeaf ℝ q9 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q113 := Cash.Proof.both _ _ _ _ _ _ _ q111 q112 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q114 := Cash.Proof.normSub _ _ _ _ _ q31 (Cash.Proof.normNeg _ _ _ q110 q113) (@Cash.Proof.right1 ℝ _ _ _ _ q28 _ (@Cash.Proof.left0 ℝ _ q27 q28 _ _ q28 q112 (@Cash.Proof.azl ℝ _ q28)) (@Cash.Proof.aj ℝ _ _ q28))
     have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q26) rfl
     have q116 := Cash.Proof.preL (Nat.cast m) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q12)
     have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB (Nat.cast k) _ _ _ 1 1 q116) rfl
     have q118 := Cash.Proof.preB (Nat.cast k) _ _ _ 1 1 (@Cash.Proof.epsR ℝ q9 q18)
     have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q118 rfl
     let q120 := Cash.Proof.leaf ⟨1, 0, 0⟩ q91
     have q121 := Cash.Proof.mulR _ _ _ _ _ _ q117 q119 (@Cash.Proof.aj ℝ q9 q120 q94)
     have q122 := Cash.Proof.mulR _ _ _ _ _ _ q115 q121 (@Cash.Proof.ajs ℝ _ q27 _)
     have q123 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ q3 _ _ _ q27 q24 (@Cash.Proof.normNat ℝ q9 2) (@Cash.Proof.left0 ℝ _ _ q27 _ _ q27 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ q27))) q114 q122
     have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q91) (@Eq.refl Bool true)
     have q125 := Cash.Proof.preL (Nat.cast k) _ _ _ 2 (Cash.Proof.preL (Nat.cast m) _ _ _ 1 q44)
     have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q125 rfl
     have q127 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q61 q120 q120 q96 (Cash.Proof.node q120 q96) q124 q126 (@Cash.Proof.aj ℝ q9 q120 q96)
     have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q93) rfl
     have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast k) _ _ _ 2 q116) rfl
     have q130 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q61 q94 q94 q120 (Cash.Proof.node q120 q94) q128 q129 (@Cash.Proof.ajs ℝ q9 q94 q120)
     have q131 := @Cash.Proof.aLeaf ℝ q9 q91 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q132 := @Cash.Proof.both ℝ _ q120 q96 q120 q94 q92 q97 (Cash.Proof.node q92 q97) q131 (@Cash.Proof.ajs ℝ q9 q96 q94) (@Cash.Proof.aj ℝ q9 q92 q97)
     have q133 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q127 q130 q132) q83 (@Cash.Proof.aj ℝ _ _ _)
     have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast k) _ _ _ 1 q116) rfl
     have q135 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q61 q27 q27 q103 q106 q115 q134 (@Cash.Proof.ajs ℝ q9 q27 q103)
     have q136 := @Cash.Proof.mulR ℝ _ q65 q62 q27 q106 q105 (Cash.Proof.node q106 q105) q135 q100 (@Cash.Proof.aj ℝ q9 q106 q105)
     have q137 := Cash.Proof.mulL _ _ _ _ _ _ q133 q136 (@Cash.Proof.aj ℝ _ _ _)
     have q138 := @Cash.Proof.cLeaf ℝ q9 q91 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q139 := @Cash.Proof.cLeaf ℝ q9 q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q140 := @Cash.Proof.cLeaf ℝ q9 q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q141 := @Cash.Proof.both ℝ _ q94 q96 (Cash.Proof.leaf ⟨0, 1, 0⟩ q93) (Cash.Proof.leaf ⟨0, 1, 0⟩ q95) Cash.Proof.z Cash.Proof.z Cash.Proof.z q139 q140 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q142 := Cash.Proof.both _ _ _ _ _ _ _ q138 q141 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q143 := @Cash.Proof.cLeaf ℝ q9 q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q144 := @Cash.Proof.cLeaf ℝ q9 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q145 := @Cash.Proof.both ℝ _ q82 q79 (Cash.Proof.leaf ⟨0, 1, 0⟩ q81) (Cash.Proof.leaf ⟨0, 1, 0⟩ q78) Cash.Proof.z Cash.Proof.z Cash.Proof.z q143 q144 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q146 := Cash.Proof.both _ _ _ _ _ _ _ q142 q145 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q147 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Nat.cast k) 1 q80) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q148 := @Cash.Proof.cLeaf ℝ q9 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q149 := @Cash.Proof.both ℝ _ q103 q27 (Cash.Proof.leaf ⟨0, 1, 0⟩ q102) (Cash.Proof.leaf ⟨0, 1, 0⟩ q26) Cash.Proof.z Cash.Proof.z Cash.Proof.z q148 q112 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q150 := Cash.Proof.both _ _ _ _ _ _ _ q149 q147 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q151 := Cash.Proof.both _ _ _ _ _ _ _ q146 q150 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q152 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q123 q67 q137) q151
     have q154 := fun (q8 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q7) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q109 q152 q151) q8
     have q157 := fun (q155 : Cash.Proof.cmp Cash.Proof.Kind.gt q7 q6) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q6 q7 _ _ _ (Cash.Proof.normMul _ _ _ _ _ q123 q67 q137) (@Cash.Proof.normNeg ℝ _ q7 _ _ q109 q151) q151) q155
     have q159 := @Cash.Proof.mzl ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q160 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q9) q159
     have q162 := fun (q158 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q161 := (Cash.Proof.hadd _ _ _ _ _ q158 q160 (@Cash.Proof.azl ℝ q9 Cash.Proof.z) :); (Cash.Proof.hfalse q161 :)
     have q165 := fun (q1 : ¬q6 = q7) => have q163 := (Or.resolve_left (Or.imp q154 q157 (Cash.Proof.neCases _ _ _ q1)) q162 :); have q164 := (Cash.Proof.hadd _ _ _ _ _ q163 (@Cash.Proof.hz ℝ q9) (@Cash.Proof.azl ℝ q9 Cash.Proof.z) :);
       (Cash.Proof.hfalse q164 :)
     exact Classical.byContradiction q165)
  · intro i x hx
    simp only [RCLike.ofReal_real_eq_id, id_eq, norm_mul, Real.norm_of_nonneg (pow_nonneg hx.1 _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans
      (arch_piece_bound hk i hx)

private lemma digamma_H (m : ℕ) :
    Complex.digamma (m+1) + (eulerMascheroniConstant : ℂ) = H m := by
  induction m with
  | zero => simp [H, Complex.digamma_one]
  | succ m ih =>
    have hn (l : ℕ) : (m+1 : ℂ) ≠ -l := by
      intro e; apply_fun Complex.re at e; simp at e; (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                      have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                      have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps))
                                                      have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast m)) q3 q4
                                                      have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 (@Cash.Rules.natNonneg ℝ q2 m)
                                                      have q7 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast l) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast l)) q7
                                                      have q9 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                      have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast m)) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q11
                                                      have q13 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast l) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                      have q14 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast l) 1 Cash.Proof.eps))) (Cash.Proof.leaf
                                                        ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps))
                                                      have q15 := Cash.Proof.normSub _ _ _ _ _ q8 q12 (Cash.Proof.right0 _ _ _ _ _ q13 q14)
                                                      have q16 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q15 e
                                                      have q17 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q16 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q9 (@Cash.Proof.azl ℝ _ _))
                                                        (@Cash.Proof.aj ℝ _ _ _))
                                                      have q18 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast l) 1 Cash.Proof.eps))
                                                      have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast l)) q3 q18
                                                      have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (@Cash.Rules.natNonneg ℝ q2 l)
                                                      have q21 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast l) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q22 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps))
                                                      have q23 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q17 q20 (Cash.Proof.left0 _ _ _ _ _ q21 q22)
                                                      have q24 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q6 q23 q10
                                                      exact Classical.byContradiction (fun (q1 : ¬False) => Cash.Proof.hfalse q24))
    rw [H_succ]
    push_cast
    rw [Complex.digamma_apply_add_one _ hn, ← ih]; ring

lemma arch_moment (k n m : ℕ) (hk : 0 < k) (hs : n+2 = k*m) :
    Moment n (fun x ↦ (arch k x : ℂ))
      (-(Complex.digamma ((n+2)/(k:ℂ)) + (eulerMascheroniConstant : ℂ))) := by
  cases m with
  | zero => (set_option backward.isDefEq.respectTransparency false in
             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
             let q3 : (Cash.Proof.Setup ℚ) := { f := Rat.instField, o := Rat.linearOrder, h := Rat.instIsStrictOrderedRing }
             have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℚ q3) (@Cash.Proof.azl ℚ q3 Cash.Proof.z)
             have q5 := @Cash.Proof.azr ℚ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
             have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℚ q3 (Nat.cast n)) q4 q5
             have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (@Cash.Rules.natNonneg ℚ q3 n)
             have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℚ q3 Cash.Proof.eps) rfl
             have q9 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℚ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℚ q3 (⟨2, 0, 0⟩) rfl) q8
             have q10 := @Cash.Proof.mzr ℚ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps))
             have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℚ q3 (Nat.cast k)) (@Cash.Proof.normNatZero ℚ q3) q10
             have q12 := @Cash.Proof.cLeaf ℚ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
             have q13 := @Cash.Proof.cLeaf ℚ q3 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℚ q3 Cash.Proof.z)
             have q15 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℚ _ _ _ (@Cash.Rules.castNatAdd ℚ _ n _) (@Cash.Proof.normAdd ℚ _ _ _ _ _ _ (@Cash.Proof.normAtom ℚ q3 (Nat.cast n)) (@Cash.Proof.normNat ℚ _ 2) (@Cash.Proof.ajs ℚ _ _ _))) q14
             have q16 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.castNatMul ℚ q3 k 0) q11) q15 (@Cash.Proof.azl ℚ _ _)
             have q17 := @Cash.Proof.sendCmp ℚ q3 ℕ (Cash.embeddingNat ℚ) Cash.Proof.Kind.eq (n + 2) (k * 0) hs
             have q18 := @Cash.Proof.azl ℚ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
             have q19 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q9 (Cash.Proof.certify _ _ _ _ q16 q17) (Cash.Proof.right0 _ _ _ _ _ q12 q18)
             have q20 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q19 q13
             have q21 := fun (q1 : ¬Moment n (fun x => Complex.ofReal (arch k x)) (-(Complex.digamma ((Nat.cast n + 2) / Nat.cast k) + Complex.ofReal eulerMascheroniConstant))) => Cash.Proof.hfalse q20
             exact Classical.byContradiction q21)
  | succ m =>
    have hm : Moment n (arch k) (-H m) := by
      refine ((((line n).add (entropy n)).smul (k:ℝ)).sub (series_moment k n _ hk hs)).reval ?_
      rw [H_succ]
      field_simp
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q3 := Nat.cast k * (Nat.cast n + 2 + -(Nat.cast n + 1)) * (Nat.cast m + 1) - (Nat.cast n + 2) * (H m * (Nat.cast m + 1) + 1)
       let q4 := -((Nat.cast n + 2) * H m * (Nat.cast m + 1))
       let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       let q7 := Cash.Proof.pre (H m) 1 Cash.Proof.eps
       have q8 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q7) rfl
       have q9 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q7)
       have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
       have q11 := Cash.Proof.mulL _ _ _ _ _ _ q8 q10 (@Cash.Proof.ajs ℝ _ _ _)
       have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q6 (H m)) q11
       let q13 := Cash.Proof.pre (Nat.cast n) 1 q7
       have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
       have q15 := Cash.Proof.preR (Nat.cast m) _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q7)
       have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q15) rfl
       have q17 := Cash.Proof.mulR _ _ _ _ _ _ q14 q16 (@Cash.Proof.ajs ℝ _ _ _)
       have q18 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
       have q19 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q15 rfl
       have q20 := Cash.Proof.mulR _ _ _ _ _ _ q18 q19 (@Cash.Proof.ajs ℝ _ _ _)
       let q21 := Cash.Proof.pre (Nat.cast m) 1 q7
       let q22 := Cash.Proof.pre (Nat.cast n) 1 q21
       let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
       let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
       let q25 := Cash.Proof.node q23 q24
       let q26 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q21) (Cash.Proof.leaf ⟨2, 0, 0⟩ q7)
       have q27 := Cash.Proof.mulL _ _ _ _ _ _ q17 q20 (@Cash.Proof.aj ℝ q6 q25 q26)
       have q28 := Cash.Proof.normMul _ _ _ _ _ q12 (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q27
       have q29 := @Cash.Proof.cLeaf ℝ q6 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q30 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q31 := @Cash.Proof.both ℝ _ q23 q24 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) Cash.Proof.z Cash.Proof.z Cash.Proof.z q29 q30 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q32 := @Cash.Proof.cLeaf ℝ q6 q21 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q33 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q35 := Cash.Proof.both _ _ _ _ _ _ _ q31 q34 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q36 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q37 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
       have q38 := @Cash.Proof.cLeaf ℝ q6 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q39 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
       have q40 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _
         (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)))
         (Cash.Proof.both _ _ _ _ _ _ _ q36 q38 q39)
       let q41 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
       have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q41) rfl
       have q43 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast k)) q40 q42
       have q44 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)
       have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast k) _ _ _ 1 q44) rfl
       have q46 := Cash.Proof.mulR _ _ _ _ _ _ q42 q45 (@Cash.Proof.ajs ℝ _ _ _)
       have q47 := Cash.Proof.normMul _ _ _ _ _ q43 (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q46
       have q48 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
       have q49 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast m)) (@Cash.Proof.normOne ℝ q6) q48
       have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
       have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
       have q52 := Cash.Proof.mulR _ _ _ _ _ _ q50 q51 (@Cash.Proof.ajs ℝ _ _ _)
       have q53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (H m)) q49 q52
       have q54 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
       have q55 := Cash.Proof.normAdd _ _ _ _ _ q53 (@Cash.Proof.normOne ℝ q6) q54
       have q56 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q21)
       have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
       have q58 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) q23 q24 q25 q57 q10 (@Cash.Proof.aj ℝ q6 q23 q24)
       have q59 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q21) rfl
       have q60 := Cash.Proof.mulR _ _ _ _ _ _ q59 q8 (@Cash.Proof.aj ℝ _ _ _)
       have q61 := Cash.Proof.mulL _ _ _ _ _ _ q60 q58 (@Cash.Proof.ajs ℝ q6 q26 q25)
       have q62 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q37) rfl
       have q64 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q37)
       let q65 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q37)
       have q66 := @Cash.Proof.aj ℝ q6 q65 (Cash.Proof.node q25 q26)
       have q67 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q62 q63 q64) q61 q66
       have q68 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _)) q55 q67
       have q69 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q70 := Cash.Proof.both _ _ _ _ _ _ _ q69 q38 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q71 := Cash.Proof.both _ _ _ _ _ _ _ q70 q35 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
       have q73 := @Cash.Proof.aj ℝ q6 q72 (Cash.Proof.leaf ⟨0, 2, 0⟩ q7)
       let q74 : ℝ := Cash.Proof.pre (Nat.cast k) 1 (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)
       let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ q74
       let q76 := Cash.Proof.leaf ⟨0, 2, 0⟩ q21
       let q77 := Cash.Proof.node q76 q75
       let q78 := Cash.Proof.node q72 (Cash.Proof.leaf ⟨0, 2, 0⟩ q7)
       have q79 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q75 q76) q73 (@Cash.Proof.aj ℝ q6 q77 q78)
       let q80 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
       let q81 := Cash.Proof.node q77 q78
       have q82 := Cash.Proof.right1 _ _ _ _ _ q79 (@Cash.Proof.aj ℝ q6 q80 q81)
       let q83 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q37)
       have q84 := @Cash.Proof.aj ℝ q6 q83 (Cash.Proof.node q80 q81)
       have q85 := Cash.Proof.normSub _ _ _ _ _ q47 (Cash.Proof.normNeg _ _ _ q68 q71) (Cash.Proof.right1 _ _ _ _ _ q82 q84)
       have q86 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q87 := @Cash.Proof.cLeaf ℝ q6 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q88 := Cash.Proof.both _ _ _ _ _ _ _ q86 q87 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q89 := @Cash.Proof.cLeaf ℝ q6 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q90 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q91 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) q23 q24 Cash.Proof.z Cash.Proof.z Cash.Proof.z q89 q90 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q92 := @Cash.Proof.cLeaf ℝ q6 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q93 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q94 := Cash.Proof.both _ _ _ _ _ _ _ q92 q93 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q95 := @Cash.Proof.cLeaf ℝ q6 q21 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q96 := @Cash.Proof.cLeaf ℝ q6 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q97 := Cash.Proof.both _ _ _ _ _ _ _ q95 q96 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q98 := Cash.Proof.both _ _ _ _ _ _ _ q97 q94 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q99 := Cash.Proof.both _ _ _ _ _ _ _ q91 q98 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q100 := Cash.Proof.both _ _ _ _ _ _ _ q88 q99 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       let q101 := Cash.Proof.leaf ⟨0, 1, 0⟩ q41
       have q102 := Cash.Proof.right1 _ _ _ _ _ q93 (@Cash.Proof.azr ℝ q6 q101)
       let q103 := Cash.Proof.leaf ⟨0, 1, 0⟩ q74
       have q104 := Cash.Proof.right0 _ _ _ _ _ q95 (@Cash.Proof.azl ℝ q6 q103)
       have q105 := Cash.Proof.both _ _ _ _ _ _ _ q104 q102 (@Cash.Proof.aj ℝ q6 q103 q101)
       let q106 := Cash.Proof.node q103 q101
       have q107 := Cash.Proof.both _ _ _ _ _ _ _ q91 q105 (@Cash.Proof.azl ℝ q6 q106)
       have q108 := @Cash.Proof.right1 ℝ _ q65 (Cash.Proof.node q25 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q21) q103) (Cash.Proof.node q101 (Cash.Proof.leaf ⟨2, 0, 0⟩ q7)))) (Cash.Proof.node q80 (Cash.Proof.node q76
         (Cash.Proof.leaf ⟨0, 2, 0⟩ q7))) q106 (Cash.Proof.node q65 q106) q107 (@Cash.Proof.aj ℝ q6 q65 q106)
       have q109 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q28 q35) (Cash.Proof.normNeg _ _ _ q85 q100) q108
       have q110 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => Cash.Proof.certify _ _ _ _ q109 q5
       have q112 := Cash.Proof.left1 _ _ _ _ _ q93 (@Cash.Proof.azr ℝ q6 q72)
       have q113 := @Cash.Proof.left0 ℝ _ q76 q75 (Cash.Proof.leaf ⟨2, 0, 0⟩ q21) Cash.Proof.z q75 q95 (@Cash.Proof.azl ℝ q6 q75)
       have q114 := Cash.Proof.both _ _ _ _ _ _ _ q113 q112 (@Cash.Proof.aj ℝ q6 q75 q72)
       let q115 := Cash.Proof.node q75 q72
       have q116 := Cash.Proof.both _ _ _ _ _ _ _ q91 q114 (@Cash.Proof.azl ℝ q6 q115)
       have q117 := @Cash.Proof.left1 ℝ _ q83 (Cash.Proof.node q80 q81) (Cash.Proof.node q25 q26) q115 (Cash.Proof.node q83 q115) q116 (@Cash.Proof.aj ℝ q6 q83 q115)
       have q118 := Cash.Proof.normSub _ _ _ _ _ q85 (@Cash.Proof.normNeg ℝ _ q4 _ _ (Cash.Proof.normNeg _ _ _ q28 q35) (@Cash.Proof.both ℝ _ q80 _ q25 q26 _ _ _ q91 (@Cash.Proof.both ℝ _ q76 _ _ _ _ _ _ q95 q93
         (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z))) q117
       have q119 := fun (q111 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ q118 q111
       have q121 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast k)) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatAdd ℝ _ m _) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast m))
         (@Cash.Proof.normNat ℝ _ 1) q48)) q46
       have q122 := Eq.trans (@Cash.Rules.castNatMul ℝ q6 k (m + 1)) q121
       have q123 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
       have q124 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast n)) (@Cash.Proof.normNat ℝ q6 2) q123
       have q125 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.castNatAdd ℝ q6 n 2) q124) q70
       have q126 := Cash.Proof.normSub _ _ _ _ _ q122 q125 (@Cash.Proof.ajs ℝ q6 q115 q83)
       have q127 := @Cash.Proof.sendCmp ℝ q6 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.eq (n + 2) (k * (m + 1)) hs
       have q128 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q129 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q37) rfl
       have q130 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q37)
       have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q74) rfl
       have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q41) rfl
       have q133 := Cash.Proof.mulL _ _ _ _ _ _ q131 q132 (@Cash.Proof.aj ℝ _ _ _)
       have q134 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q37)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q74) (Cash.Proof.leaf ⟨0, 1, 1⟩ q41))
       have q135 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q128 q129 q130) q133 q134
       have q136 := Cash.Proof.heqMul _ _ _ (Cash.Proof.certify _ _ _ _ q126 q127) q135
       have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q37) rfl
       have q139 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q74) rfl
       have q140 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q41) rfl
       have q141 := Cash.Proof.mulL _ _ _ _ _ _ q139 q140 (@Cash.Proof.aj ℝ q6 q103 q101)
       have q142 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q137 q138 q64) q141 (@Cash.Proof.aj ℝ q6 q65 q106)
       have q143 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q37) rfl
       have q145 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q37)
       have q146 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q74) rfl
       have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q41) rfl
       have q148 := Cash.Proof.mulL _ _ _ _ _ _ q146 q147 (@Cash.Proof.aj ℝ q6 q75 q72)
       have q149 := @Cash.Proof.mulL ℝ _ q65 q106 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q83 q115 (Cash.Proof.node q83 q115) (Cash.Proof.mulL _ _ _ _ _ _ q143 q144 q145) q148 (@Cash.Proof.aj ℝ q6 q83 q115)
       have q150 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q136 q142) q149
       have q151 := @Cash.Proof.cLeaf ℝ q6 q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q152 := @Cash.Proof.cLeaf ℝ q6 q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q153 := Cash.Proof.both _ _ _ _ _ _ _ q151 q152 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q154 := Cash.Proof.both _ _ _ _ _ _ _ q70 q153 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q156 := fun (q120 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q65 q106)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q120 q150 q154)
       have q158 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q159 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q37) rfl
       have q160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q74) rfl
       have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q41) rfl
       have q162 := Cash.Proof.mulL _ _ _ _ _ _ q160 q161 (@Cash.Proof.aj ℝ q6 q103 q101)
       have q163 := @Cash.Proof.mulL ℝ _ q83 q115 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q65 q106 (Cash.Proof.node q65 q106) (Cash.Proof.mulL _ _ _ _ _ _ q158 q159 q64) q162 (@Cash.Proof.aj ℝ q6 q65 q106)
       have q164 := Cash.Proof.heqMul _ _ _ (Cash.Proof.certify _ _ _ _ q126 q127) q163
       have q165 := Cash.Proof.both _ _ _ _ _ _ _ q96 q92 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q166 := Cash.Proof.both _ _ _ _ _ _ _ q88 q165 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q168 := fun (q1 : ¬q3 = q4) => have q157 := (Or.resolve_left (Or.imp q110 q119 (Cash.Proof.neCases _ _ _ q1)) q156 :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q157 q164 q166) :)
       exact Classical.byContradiction q168)
    refine hm.cast.reval ?_
    rw [Complex.ofReal_neg, ← digamma_H]
    have he : (n+2 : ℂ) = k*((m:ℂ)+1) := by exact_mod_cast hs
    rw [he, mul_div_cancel_left₀ _ (by exact_mod_cast hk.ne')]

lemma arch_one {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    arch 1 x = x*log x + (1-x)*log (1-x) := by
  let f (n : ℕ) := (1-x^(n+1))/(n+1 : ℝ)
  have ht : Tendsto f atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
    · exact Eventually.of_forall fun n ↦ div_nonneg
        (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2.le)) (by positivity)
    · exact Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
        (sub_le_self _ (pow_nonneg hx.1 _)) (by positivity)
  have hx' : |x| < 1 := by (set_option backward.isDefEq.respectTransparency false in
                            let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                            have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre |x| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (|x|)) q4
                            let q6 := Cash.Proof.pre x 1 Cash.Proof.eps
                            have q7 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps))
                            have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q5 q7
                            have q10 := fun (q2 : |x| = x) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q8 q2
                            have q12 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q12
                            have q14 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps))
                            have q16 := fun (q11 : |x| = -x) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q5 q14) q11
                            have q17 := And.right (And.right (@Cash.Rules.abs_rule ℝ q3 x))
                            have q19 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q19
                            have q21 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                            have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (|x|)) q20 q21
                            have q25 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q26 := Cash.Proof.both _ _ _ _ _ _ _ q19 q25 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                            have q27 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ x _ _ _ (@Cash.Proof.normOne ℝ q3) q13 (@Cash.Proof.aj ℝ _ _ _)) (And.right hx)
                            have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                            have q32 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                            have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q31 q32
                            have q34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 (And.left hx)
                            have q38 := fun (q1 : ¬|x| < 1) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (Cash.Proof.negLT _ _ _ q1) :); have q29 := (fun (q18 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node
                              (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps)))) => have q24 := (Cash.Proof.hadd _ _ _ _ _ q18 q23 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                              (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :); have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q27 q24 q26 :); (Cash.Proof.hfalse q28 :) :); have q37 := (fun
                              (q30 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps)))) =>
                              have q35 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (@Cash.Proof.hpos ℝ _ _ rfl) q30 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) q23
                              (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q19 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :);
                              have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q34 q35 q12 :); (Cash.Proof.hfalse q36 :) :); (Or.elim (Or.imp q10 q16 (And.right q17)) q29 q37 :)
                            exact Classical.byContradiction q38)
  have h : HasSum (fun n ↦ f n - f (n+1))
      (arch_series 1 x - (1-x)*(-log (1-x))) := by
    refine ((arch_hasSum (by norm_num) ⟨hx.1,hx.2.le⟩).sub
      ((Real.hasSum_pow_div_log_of_abs_lt_one hx').mul_left (1-x))).congr_fun fun n ↦ ?_
    simp [f,arch_piece]
    field_simp
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := n + 1
     let q3 := 1 - x ^ (q2 + 1)
     let q4 := (1 - x ^ q2) * (Nat.cast n + 1 + 1) - (Nat.cast n + 1) * q3
     let q5 := q3 - x ^ q2 * (Nat.cast n + 1 + 1) * (1 - x)
     let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q8 := x ^ n
     have q9 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q7 x)
     have q10 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre x 1 Cash.Proof.eps)
     have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q8 _ _ _ 1 q10) rfl
     have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q8) q9 q11
     have q13 := Cash.Proof.preB x _ _ _ 1 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q8 _ _ _ 1 q13) rfl
     have q15 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.powAdd ℝ q7 x n 1) q12) q9 q14
     let q16 := Cash.Proof.pre q8 1 (Cash.Proof.pre x 2 Cash.Proof.eps)
     have q17 := @Cash.Proof.cLeaf ℝ q7 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q18 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.powAdd ℝ q7 x q2 1) q15) q17
     have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) q18 (@Cash.Proof.aj ℝ _ _ _)
     let q20 := Cash.Proof.pre q8 1 (Cash.Proof.pre x 1 Cash.Proof.eps)
     have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q20) rfl
     let q22 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
     have q23 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q22)
     have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q8 _ _ _ 1 q23) rfl
     have q25 := Cash.Proof.mulR _ _ _ _ _ _ q21 q24 (@Cash.Proof.ajs ℝ _ _ _)
     have q26 := Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.powAdd ℝ q7 x n 1) q12) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ q7)
       (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normOne ℝ q7) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl) (@Cash.Proof.aj ℝ _ _ _))) q25
     have q27 := Cash.Proof.preB x _ _ _ 1 1 (@Cash.Proof.epsR ℝ q7 q22)
     have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q8 _ _ _ 1 q27) rfl
     have q29 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preL q8 _ _ _ 1 q13) rfl
     have q30 := Cash.Proof.mulL _ _ _ _ _ _ q28 q29 (@Cash.Proof.ajs ℝ _ _ _)
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q20) rfl
     let q32 := Cash.Proof.pre q8 1 (Cash.Proof.pre x 1 q22)
     have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q32) (@Eq.refl Bool true)
     let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
     let q35 := Cash.Proof.leaf ⟨2, 0, 0⟩ q20
     have q36 := Cash.Proof.mulL _ _ _ _ _ _ q33 q31 (@Cash.Proof.aj ℝ q7 q34 q35)
     let q37 := Cash.Proof.pre q8 1 (Cash.Proof.pre x 2 q22)
     let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
     have q39 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q34 q35) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q16) q38)
     have q40 := Cash.Proof.normMul _ _ _ _ _ q26 (@Cash.Proof.normSub ℝ _ _ x _ _ _ (@Cash.Proof.normOne ℝ q7) (@Cash.Proof.normNeg ℝ _ x _ _ (@Cash.Proof.normAtom ℝ q7 x) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _))
       (Cash.Proof.mulR _ _ _ _ _ _ q36 q30 q39)
     have q41 := @Cash.Proof.cLeaf ℝ q7 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q42 := @Cash.Proof.cLeaf ℝ q7 q20 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     let q43 := Cash.Proof.leaf ⟨0, 1, 0⟩ q32
     let q44 := Cash.Proof.leaf ⟨0, 2, 0⟩ q20
     have q45 := @Cash.Proof.both ℝ _ q34 q35 q43 q44 Cash.Proof.z Cash.Proof.z Cash.Proof.z q41 q42 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q46 := @Cash.Proof.cLeaf ℝ q7 q16 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q47 := @Cash.Proof.cLeaf ℝ q7 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
     have q49 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q16) q38 (Cash.Proof.leaf ⟨2, 0, 0⟩ q16) q48 Cash.Proof.z Cash.Proof.z Cash.Proof.z q46 q47 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q50 := Cash.Proof.both _ _ _ _ _ _ _ q45 q49 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q51 := @Cash.Proof.aLeaf ℝ q7 q16 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
     let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
     have q53 := Cash.Proof.right0 _ _ _ _ _ q51 (@Cash.Proof.aj ℝ q7 q52 q48)
     let q54 := Cash.Proof.node q43 q44
     let q55 := Cash.Proof.node q52 q48
     have q56 := Cash.Proof.right1 _ _ _ _ _ q53 (@Cash.Proof.aj ℝ q7 q54 q55)
     have q57 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q54 q55)
     have q58 := Cash.Proof.normSub _ _ _ _ _ q19 (Cash.Proof.normNeg _ _ _ q40 q50) (Cash.Proof.left1 _ _ _ _ _ q56 q57)
     have q59 := @Cash.Proof.cLeaf ℝ q7 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q60 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.powAdd ℝ q7 x n 1) q12) q59
     have q61 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
     have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) q60 q61
     let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
     have q64 := @Cash.Proof.ajs ℝ q7 q63 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have q65 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast n)) (@Cash.Proof.normOne ℝ q7) q64
     have q66 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q67 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q63
     have q68 := Cash.Proof.normAdd _ _ _ _ _ q65 (@Cash.Proof.normOne ℝ q7) (Cash.Proof.left0 _ _ _ _ _ q66 q67)
     have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q22) rfl
     have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q20) rfl
     have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q8 _ _ _ 1 q23) rfl
     have q73 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q63 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20) q44 q43 q54 q71 q72 (@Cash.Proof.ajs ℝ q7 q44 q43)
     have q74 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q63) q54
     have q75 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q69 q70 q67) q73 q74
     have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q7 q16) rfl
     have q77 := Cash.Proof.preR x _ _ _ 2 (@Cash.Proof.epsR ℝ q7 q22)
     have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q8 _ _ _ 1 q77) rfl
     let q79 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
     have q80 := Cash.Proof.mulL _ _ _ _ _ _ q76 q78 (@Cash.Proof.aj ℝ q7 q79 q38)
     have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q22) rfl
     have q83 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q63
     have q84 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q63) (Cash.Proof.node q79 q38)
     have q85 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q81 q82 q83) q80 q84
     have q86 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q87 := @Cash.Proof.cLeaf ℝ q7 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q88 := Cash.Proof.both _ _ _ _ _ _ _ q86 q87 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q89 := @Cash.Proof.cLeaf ℝ q7 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q90 := Cash.Proof.both _ _ _ _ _ _ _ q89 q47 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q91 := @Cash.Proof.both ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q63) (Cash.Proof.node q79 q38) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
       ⟨0, 1, 0⟩ q22)) q55 Cash.Proof.z Cash.Proof.z Cash.Proof.z q88 q90 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q92 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q65 q19 q85) q91
     have q93 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q94 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have q95 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q93 q87 q94) (@Cash.Proof.aj ℝ q7 q54 q55) q57
     have q96 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q62 q68 q75) q92 q95
     have q97 := @Cash.Proof.cLeaf ℝ q7 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q98 := @Cash.Proof.cLeaf ℝ q7 q20 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q99 := @Cash.Proof.both ℝ _ q43 q44 q34 q35 Cash.Proof.z Cash.Proof.z Cash.Proof.z q97 q98 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q100 := @Cash.Proof.cLeaf ℝ q7 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q101 := @Cash.Proof.both ℝ _ q52 q48 q79 q38 Cash.Proof.z Cash.Proof.z Cash.Proof.z q17 q100 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q102 := @Cash.Proof.both ℝ _ q54 q55 (Cash.Proof.node q34 q35) (Cash.Proof.node q79 q38) Cash.Proof.z Cash.Proof.z Cash.Proof.z q99 q101 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q103 := Cash.Proof.both _ _ _ _ _ _ _ q86 q102 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q104 := Cash.Proof.normSub _ _ _ _ _ q58 (Cash.Proof.normNeg _ _ _ q96 q103) q103
     have q105 := fun (q6 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q5) => Cash.Proof.certify _ _ _ _ q104 q6
     have q108 := fun (q106 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q4) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q4 q5 _ _ _ q96 (@Cash.Proof.normNeg ℝ _ q5 _ _ q58 q103) q103) q106
     have q110 := @Cash.Proof.mzl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q111 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q7) q110
     have q113 := fun (q109 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q112 := (Cash.Proof.hadd _ _ _ _ _ q109 q111 (@Cash.Proof.azl ℝ q7 Cash.Proof.z) :); (Cash.Proof.hfalse q112 :)
     have q116 := fun (q1 : ¬q4 = q5) => have q114 := (Or.resolve_left (Or.imp q105 q108 (Cash.Proof.neCases _ _ _ q1)) q113 :); have q115 := (Cash.Proof.hadd _ _ _ _ _ q114 (@Cash.Proof.hz ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z) :);
       (Cash.Proof.hfalse q115 :)
     exact Classical.byContradiction q116)
  have h' := h.tendsto_sum_nat
  simp_rw [Finset.sum_range_sub'] at h'
  have he := tendsto_nhds_unique h' (ht.const_sub (f 0))
  rw [show f 0 = 1-x by simp [f]] at he
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := 1 - x
   let q3 := x * log x + q2 * log q2
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q6 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (log x) 1 Cash.Proof.eps)
   have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL x _ _ _ 1 q6) rfl
   have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 x) (@Cash.Proof.normAtom ℝ q5 (log x)) q7
   let q9 := Cash.Proof.pre (log q2) 1 Cash.Proof.eps
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q9) rfl
   have q11 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q9)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q11 rfl
   let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   let q14 := Cash.Proof.pre x 1 q9
   let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q16 := Cash.Proof.mulL _ _ _ _ _ _ q10 q12 (@Cash.Proof.ajs ℝ q5 q13 q15)
   have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ x _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ x _ _ (@Cash.Proof.normAtom ℝ q5 x) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.normAtom ℝ q5 (log q2)) q16
   have q18 := Cash.Proof.normAdd _ _ _ _ _ q8 q17 (@Cash.Proof.right1 ℝ _ q15 q13 _ _ _ (@Cash.Proof.aj ℝ _ _ q13) (@Cash.Proof.aj ℝ _ q15 _))
   let q19 := Cash.Proof.pre x 1 Cash.Proof.eps
   have q20 := @Cash.Proof.cLeaf ℝ q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 x) q20
   let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
   have q23 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q22
   have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q21 q23
   let q25 := Cash.Proof.pre x 1 (Cash.Proof.pre (log x) 1 Cash.Proof.eps)
   let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
   let q27 := Cash.Proof.node q26 q22
   have q28 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q27
   have q29 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q22 q26) q28
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q25) rfl
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q19) rfl
   have q33 := Cash.Proof.mulR _ _ _ _ _ _ q31 q32 (@Cash.Proof.aj ℝ q5 q26 q22)
   have q34 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q27 (Cash.Proof.node (Cash.Proof.leaf
     ⟨1, 0, 0⟩ Cash.Proof.eps) q27) q30 q33 q28
   have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 1) (Cash.Proof.normAdd _ _ _ _ _ q24 q8 q29) q34
   let q36 := Cash.Proof.pre (arch_series 1 x) 1 Cash.Proof.eps
   have q37 := @Cash.Proof.cLeaf ℝ q5 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (arch_series 1 x)) q37
   let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
   have q40 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q39
   let q41 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q39
   have q42 := Cash.Proof.left0 _ _ _ _ _ q40 (@Cash.Proof.aj ℝ q5 q41 q27)
   have q43 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q44 := @Cash.Proof.cLeaf ℝ q5 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q45 := Cash.Proof.both _ _ _ _ _ _ _ q43 q44 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q46 := @Cash.Proof.cLeaf ℝ q5 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q47 := @Cash.Proof.cLeaf ℝ q5 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q48 := Cash.Proof.both _ _ _ _ _ _ _ q46 q47 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q49 := Cash.Proof.both _ _ _ _ _ _ _ q45 q48 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q50 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ q35 q38 q42) q49
   have q51 := Cash.Proof.normSub _ _ _ _ _ q18 q50 (@Cash.Proof.both ℝ _ q15 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q15 _) (@Cash.Proof.both ℝ _ q26 q13 _ _ _ _ _ q46 (@Cash.Proof.ajs ℝ _ q13 _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q52 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt (arch 1 x) q3) => Cash.Proof.certify _ _ _ _ q51 q4
   have q54 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q55 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := Cash.Proof.both _ _ _ _ _ _ _ q46 q55 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q57 := Cash.Proof.both _ _ _ _ _ _ _ q54 q56 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q58 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q35 q38 q42) (Cash.Proof.normNeg _ _ _ q18 q57) (@Cash.Proof.both ℝ _ q41 q27 _ _ _ _ _ (@Cash.Proof.aj ℝ _ q41 _) (@Cash.Proof.both ℝ _ q26 q22 _ _ _ _ _ q46
     (@Cash.Proof.aj ℝ _ q22 _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q59 := fun (q53 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 (arch 1 x)) => Cash.Proof.certify _ _ _ _ q58 q53
   let q61 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q36)
   let q62 := Cash.Proof.node q61 q15
   let q63 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) q13
   have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q2)) q55
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q9) rfl
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q11 rfl
   let q67 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   have q69 := Cash.Proof.mulL _ _ _ _ _ _ q65 q66 (@Cash.Proof.ajs ℝ q5 q67 q68)
   have q70 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q72 := @Cash.Proof.both ℝ _ q68 q67 q15 q13 Cash.Proof.z Cash.Proof.z Cash.Proof.z q70 q71 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q73 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q24 q64 q69) q72
   have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (arch_series 1 x)) q73 (@Cash.Proof.right0 ℝ _ q15 q13 _ _ _ (@Cash.Proof.aj ℝ _ _ q15) (@Cash.Proof.aj ℝ _ _ q13))
   have q75 := Cash.Proof.normNeg _ _ _ q74 (@Cash.Proof.both ℝ _ _ q13 _ q67 _ _ _ (@Cash.Proof.both ℝ _ _ q15 q39 q68 _ _ _ q37 q54 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q55 (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
   have q76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ q24 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q75
     (@Cash.Proof.both ℝ _ _ q22 _ q67 _ _ _ (@Cash.Proof.right0 ℝ _ q39 q68 _ q41 _ q40 (@Cash.Proof.aj ℝ _ q41 q68)) (@Cash.Proof.aj ℝ _ q22 q67) (@Cash.Proof.aj ℝ _ _ _))
   have q77 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q76 he
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q14) (@Eq.refl Bool true)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q36) rfl
   have q81 := Cash.Proof.mulL _ _ _ _ _ _ q79 q80 (@Cash.Proof.aj ℝ _ _ _)
   have q82 := Cash.Proof.mulL _ _ _ _ _ _ q81 q78 (@Cash.Proof.aj ℝ q5 q61 q15)
   have q83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q19) rfl
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
   have q85 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) q13
   have q86 := @Cash.Proof.mulL ℝ _ (Cash.Proof.node q41 q68) (Cash.Proof.node q22 q67) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q62 q63 (Cash.Proof.node q62 q63) q82 (Cash.Proof.mulL _ _ _ _ _ _ q83 q84 q85) (@Cash.Proof.aj ℝ q5 q62 q63)
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q14) rfl
   have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q36) rfl
   have q90 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q88 q89 q40) q87 (@Cash.Proof.aj ℝ q5 q41 q68)
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q19) rfl
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
   have q93 := Cash.Proof.mulL _ _ _ _ _ _ q91 q92 (@Cash.Proof.aj ℝ q5 q22 q67)
   have q94 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q41 q68) (Cash.Proof.node q22 q67)
   have q95 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q77 q86) (Cash.Proof.mulL _ _ _ _ _ _ q90 q93 q94)
   have q96 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q97 := Cash.Proof.both _ _ _ _ _ _ _ q96 q37 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q98 := Cash.Proof.both _ _ _ _ _ _ _ q97 q54 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q99 := Cash.Proof.both _ _ _ _ _ _ _ q20 q55 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q100 := @Cash.Proof.both ℝ _ q62 q63 (Cash.Proof.node q41 q68) (Cash.Proof.node q22 q67) Cash.Proof.z Cash.Proof.z Cash.Proof.z q98 q99 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q102 := fun (q60 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q62 q63)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q60 q95 q100)
   have q105 := fun (q1 : ¬arch 1 x = q3) => have q103 := (Or.resolve_left (Or.imp q52 q59 (Cash.Proof.neCases _ _ _ q1)) q102 :); have q104 := (Cash.Proof.hadd _ _ _ _ _ q103 (Cash.Proof.heqMul _ _ _ q77 q86)
     (@Cash.Proof.both ℝ _ _ _ q62 q63 _ _ _ (@Cash.Proof.both ℝ _ q41 q68 q61 q15 _ _ _ q45 q70 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q22 q67 _ q13 _ _ _ q47 q71 (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q104 :)
   exact Classical.byContradiction q105)

set_option maxHeartbeats 4000000 in
lemma arch_small {k : ℕ} (hk : 0 < k) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ I,
      |arch k x - arch k 0| ≤ A*x*(1+|log x|) := by
  let B := ∑' n : ℕ, 1/(n+1:ℝ)^2
  have hB : 0 ≤ B := tsum_nonneg (fun _ ↦ by positivity)
  refine ⟨k+B, by positivity, ?_⟩
  rintro x ⟨h0,h1⟩
  have hd := (arch_hasSum hk (by simp [I] : (0:ℝ) ∈ I)).sub (arch_hasSum hk ⟨h0,h1⟩)
  have hp (n : ℕ) : arch_piece k n 0 - arch_piece k n x =
      x^(k*(n+1)+1)/((n+1)*(k*(n+1)+1 : ℝ)) := by
    rw [arch_piece, arch_piece, ← sub_div]
    simp
  simp_rw [hp] at hd
  have hl : 0 ≤ arch_series k 0 - arch_series k x :=
    hasSum_le (fun n ↦ by positivity) hasSum_zero hd
  have hu : arch_series k 0 - arch_series k x ≤ x*B := by
    refine hasSum_le (fun n ↦ ?_) hd (sqsum.hasSum.mul_left x)
    rw [← mul_div_assoc, mul_one, pow_succ]
    exact div_le_div₀ h0 (mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1)) (by positivity)
      (by (set_option backward.isDefEq.respectTransparency false in
           let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
           have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
           let q4 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
           let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
           have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q3 (@Cash.Proof.azr ℝ q2 q5)
           have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (@Cash.Rules.natNonneg ℝ q2 n)
           have q8 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q5
           have q9 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q7 q8
           have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
           have q11 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
           have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
           let q13 : ℝ := Cash.Proof.pre (Nat.cast n) 2 Cash.Proof.eps
           let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
           have q15 := Cash.Proof.mulR _ _ _ _ _ _ q10 q12 (@Cash.Proof.ajs ℝ q2 q5 q14)
           have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
           have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q4) rfl
           have q18 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q14
           have q19 := @Cash.Proof.aLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
           have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.aj ℝ _ _ _)
           have q21 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q16 q17 q8) q15 q20
           have q22 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q9 q9 q21
           have q23 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
           have q24 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q2) (@Cash.Proof.normOne ℝ q2) q23
           have q25 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q26 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q24 q25
           let q27 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
           let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
           have q29 := @Cash.Proof.ajs ℝ q2 q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
           have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q26 q29
           have q31 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 0 k rfl hk
           have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q13) rfl
           have q33 := Cash.Proof.preL (Nat.cast n) _ _ _ 2 (@Cash.Proof.epsL ℝ q2 q27)
           have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
           have q35 := Cash.Proof.mulR _ _ _ _ _ _ q32 q34 (@Cash.Proof.ajs ℝ _ _ _)
           have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
           have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q27) rfl
           have q38 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q28
           have q39 := @Cash.Proof.aj ℝ q2 q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
           let q40 := Cash.Proof.pre (Nat.cast n) 2 q27
           let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
           have q42 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q41
           let q43 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q41
           let q44 := Cash.Proof.node q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
           have q45 := Cash.Proof.both _ _ _ _ _ _ _ q42 q39 (@Cash.Proof.aj ℝ q2 q43 q44)
           have q46 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q36 q37 q38) q35 q45
           have q47 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
           have q48 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q27)
           have q49 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q48 rfl
           have q50 := Cash.Proof.mulR _ _ _ _ _ _ q47 q49 (@Cash.Proof.ajs ℝ _ _ _)
           let q51 := Cash.Proof.pre (Nat.cast n) 1 q27
           let q52 := Cash.Proof.leaf ⟨2, 0, 0⟩ q51
           have q53 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q43 q44) (Cash.Proof.node q52 (Cash.Proof.leaf ⟨0, 2, 0⟩ q4))
           have q54 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q22 (Cash.Proof.certify _ _ _ _ q30 q31) (Cash.Proof.mulL _ _ _ _ _ _ q46 q50 q53)
           have q55 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q5 _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ q5 _))) q21
           have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q27) rfl
           have q57 := Cash.Proof.preR (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q27)
           have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
           have q59 := Cash.Proof.mulR _ _ _ _ _ _ q56 q58 (@Cash.Proof.aj ℝ _ q28 _)
           have q60 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) (@Cash.Proof.normAdd ℝ _ _ _ q5 _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ q5 _)) q59
           have q61 := Cash.Proof.normAdd _ _ _ _ _ q60 (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.left0 ℝ _ q28 _ _ _ _ (@Cash.Proof.ajs ℝ _ q28 _) (@Cash.Proof.aj ℝ _ _ _))
           have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q51) rfl
           have q63 := Cash.Proof.mulR _ _ _ _ _ _ (@Cash.Proof.mulR ℝ _ _ q28 _ _ q28 _ q16 q37 (@Cash.Proof.aj ℝ _ _ q28)) q62 (@Cash.Proof.aj ℝ _ _ _)
           have q64 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 q27)
           have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
           have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
           have q67 := Cash.Proof.mulR _ _ _ _ _ _ q10 q66 (@Cash.Proof.ajs ℝ _ q5 _)
           have q68 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q51) q5) q41
           have q69 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q41
           let q70 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q41
           have q71 := Cash.Proof.left0 _ _ _ _ _ q69 (@Cash.Proof.aj ℝ q2 q70 q28)
           have q72 := @Cash.Proof.aLeaf ℝ q2 q51 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
           have q73 := Cash.Proof.right0 _ _ _ _ _ q72 (@Cash.Proof.aj ℝ q2 q52 q5)
           have q74 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q70 q28) (Cash.Proof.node q52 q5)
           have q75 := Cash.Proof.mulL _ _ _ _ _ _ q63 (Cash.Proof.mulR _ _ _ _ _ _ q67 q65 q68) (Cash.Proof.both _ _ _ _ _ _ _ q71 q73 q74)
           have q76 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q5 _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ q5 _)) q61 q75
           have q77 := @Cash.Proof.cLeaf ℝ q2 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q78 := @Cash.Proof.cLeaf ℝ q2 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q79 := Cash.Proof.both _ _ _ _ _ _ _ q25 q78 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
           have q80 := Cash.Proof.both _ _ _ _ _ _ _ q79 q77 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
           have q81 := @Cash.Proof.cLeaf ℝ q2 q51 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
           have q82 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q83 := Cash.Proof.both _ _ _ _ _ _ _ q81 q82 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
           have q84 := Cash.Proof.both _ _ _ _ _ _ _ q80 q83 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
           have q85 := @Cash.Proof.ajs ℝ q2 q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q27)
           let q86 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
           have q87 := Cash.Proof.right0 _ _ _ _ _ q25 (@Cash.Proof.azl ℝ q2 q86)
           let q88 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q27) q14
           have q89 := Cash.Proof.both _ _ _ _ _ _ _ q87 q85 (@Cash.Proof.aj ℝ q2 q86 q88)
           have q90 := @Cash.Proof.aLeaf ℝ q2 q4 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           let q91 := Cash.Proof.leaf ⟨0, 2, 0⟩ q51
           have q92 := Cash.Proof.right1 _ _ _ _ _ q90 (@Cash.Proof.aj ℝ q2 q91 q5)
           have q93 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q86 q88) (Cash.Proof.node q91 q5)
           have q94 := Cash.Proof.normSub _ _ _ _ _ q55 (Cash.Proof.normNeg _ _ _ q76 q84) (Cash.Proof.both _ _ _ _ _ _ _ q89 q92 q93)
           have q98 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
           have q99 := Cash.Proof.both _ _ _ _ _ _ _ q81 q98 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
           have q100 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q101 := Cash.Proof.both _ _ _ _ _ _ _ q100 q78 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
           have q102 := @Cash.Proof.cLeaf ℝ q2 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q103 := Cash.Proof.both _ _ _ _ _ _ _ q77 q102 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
           have q104 := @Cash.Proof.both ℝ _ q43 q44 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q86) q88 Cash.Proof.z Cash.Proof.z Cash.Proof.z q101 q103 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
           have q105 := Cash.Proof.both _ _ _ _ _ _ _ q104 q99 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
           have q107 := fun (q1 : @Not (@LE.le ℝ _ ((Nat.cast n + 1) ^ 2) ((Nat.cast n + 1) * (Nat.cast k * (Nat.cast n + 1) + 1)))) => have q95 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q94 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
             have q96 := (Cash.Proof.hadd _ _ _ _ _ q95 q7 (@Cash.Proof.left1 ℝ _ _ _ q5 _ _ (@Cash.Proof.left1 ℝ _ q91 q5 q5 _ _ q19 (@Cash.Proof.aj ℝ _ q91 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
             have q97 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q96 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q86 q88 _ _ _ (@Cash.Proof.aj ℝ _ _ q86) (@Cash.Proof.aj ℝ _ _ q88))
             (@Cash.Proof.aj ℝ _ _ _)) :); have q106 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q54 q97 q105 :); (Cash.Proof.hfalse q106 :)
           exact Classical.byContradiction q107))
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := arch k x - arch k 0
   let q3 := |q2|
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q5 := Cash.Proof.pre x 1 Cash.Proof.eps
   have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q8 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q10 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 x) q9 q10
   have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 h0
   have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q9 (@Cash.Proof.azr ℝ _ _)) hB
   let q14 := SummationFilter.unconditional ℕ
   have q15 := Cash.Proof.preR (∑'[q14] (n : ℕ), 1 / (Nat.cast n + 1) ^ 2) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q5)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 (@Eq.refl Bool true)
   have q17 := And.left (And.right (@Cash.Rules.abs_rule ℝ q4 (log x)))
   let q18 := Cash.Proof.pre (log x) 1 Cash.Proof.eps
   have q19 := @Cash.Proof.cLeaf ℝ q4 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log x)) q19
   let q21 := Cash.Proof.pre |log x| 1 Cash.Proof.eps
   let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
   let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
   have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|log x|)) q20 (@Cash.Proof.ajs ℝ q4 q22 q23)
   have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 q17
   have q26 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q18)
   have q27 := Cash.Proof.preL (∑'[q14] (n : ℕ), 1 / (Nat.cast n + 1) ^ 2) _ _ _ 1 q26
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q27 (@Eq.refl Bool true)
   have q29 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q21)
   have q30 := Cash.Proof.preL (∑'[q14] (n : ℕ), 1 / (Nat.cast n + 1) ^ 2) _ _ _ 1 q29
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 (@Eq.refl Bool true)
   have q32 := Cash.Proof.mulR _ _ _ _ _ _ q28 q31 (@Cash.Proof.ajs ℝ _ _ _)
   have q33 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q12 q13 q16) q25 q32
   let q34 := arch_series k 0
   let q35 := Cash.Proof.pre (arch_series k x) 1 Cash.Proof.eps
   have q36 := @Cash.Proof.cLeaf ℝ q4 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (arch_series k x)) q36
   let q38 := Cash.Proof.pre q34 1 Cash.Proof.eps
   let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
   let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
   have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q34) q37 (@Cash.Proof.aj ℝ q4 q39 q40)
   have q42 := @Cash.Proof.cLeaf ℝ q4 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q43 := @Cash.Proof.cLeaf ℝ q4 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q44 := Cash.Proof.both _ _ _ _ _ _ _ q42 q43 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normMul ℝ _ x _ _ _ _ (@Cash.Proof.normAtom ℝ q4 x) (@Cash.Proof.normAtom ℝ _ _) q16) (Cash.Proof.normNeg _ _ _ q41 q44) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _))
   have q46 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q45 hu
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q35) rfl
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q38) rfl
   let q49 := Cash.Proof.pre (∑'[q14] (n : ℕ), 1 / (Nat.cast n + 1) ^ 2) 1 q5
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q49) (@Eq.refl Bool true)
   let q51 := Cash.Proof.leaf ⟨2, 0, 0⟩ q49
   let q52 := Cash.Proof.leaf ⟨0, 2, 0⟩ q38
   have q53 := Cash.Proof.mulL _ _ _ _ _ _ q50 q48 (@Cash.Proof.aj ℝ q4 q51 q52)
   let q54 := Cash.Proof.node q51 q52
   have q55 := @Cash.Proof.aj ℝ q4 q54 (Cash.Proof.leaf ⟨2, 0, 0⟩ q35)
   have q56 := Cash.Proof.hmul _ _ _ _ _ q46 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q53 q47 q55)
   have q57 := Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
   have q59 := Cash.Proof.preL (∑'[q14] (n : ℕ), 1 / (Nat.cast n + 1) ^ 2) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 (@Eq.refl Bool true)
   let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
   let q62 := Cash.Proof.pre (Nat.cast k) 1 q5
   let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
   have q64 := Cash.Proof.mulL _ _ _ _ _ _ q60 q58 (@Cash.Proof.aj ℝ q4 q61 q63)
   have q65 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q4 x) q64
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q49) rfl
   let q67 := Cash.Proof.pre (∑'[q14] (n : ℕ), 1 / (Nat.cast n + 1) ^ 2) 1 (Cash.Proof.pre x 1 q21)
   let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q67
   have q69 := Cash.Proof.mulR _ _ _ _ _ _ q66 q31 (@Cash.Proof.aj ℝ q4 q61 q68)
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q62) rfl
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast k) _ _ _ 1 q29) rfl
   let q72 := Cash.Proof.pre (Nat.cast k) 1 (Cash.Proof.pre x 1 q21)
   let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ q72
   have q74 := Cash.Proof.mulR _ _ _ _ _ _ q70 q71 (@Cash.Proof.ajs ℝ q4 q63 q73)
   have q75 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q61 q73) (Cash.Proof.node q68 q63)
   have q76 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q61 q73) (@Cash.Proof.aj ℝ q4 q68 q63) q75
   have q77 := Cash.Proof.normMul _ _ _ _ _ q65 (@Cash.Proof.normAdd ℝ _ _ _ _ q22 _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normAtom ℝ q4 (|log x|)) (@Cash.Proof.aj ℝ _ _ q22)) (Cash.Proof.mulL _ _ _ _ _ _ q69 q74 q76)
   have q78 := @Cash.Proof.cLeaf ℝ q4 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q79 := @Cash.Proof.cLeaf ℝ q4 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ q49
   let q81 := Cash.Proof.leaf ⟨0, 1, 0⟩ q72
   have q82 := @Cash.Proof.both ℝ _ q61 q73 q80 q81 Cash.Proof.z Cash.Proof.z Cash.Proof.z q78 q79 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q83 := @Cash.Proof.cLeaf ℝ q4 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q84 := @Cash.Proof.cLeaf ℝ q4 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q85 := Cash.Proof.leaf ⟨0, 1, 0⟩ q67
   let q86 := Cash.Proof.leaf ⟨0, 1, 0⟩ q62
   have q87 := @Cash.Proof.both ℝ _ q68 q63 q85 q86 Cash.Proof.z Cash.Proof.z Cash.Proof.z q83 q84 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q88 := Cash.Proof.both _ _ _ _ _ _ _ q82 q87 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q89 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (Cash.Proof.normNeg _ _ _ q77 q88) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q85 q86 _ _ _ (@Cash.Proof.ajs ℝ _ _ q86) (@Cash.Proof.aj ℝ _ q85 _))
     (@Cash.Proof.aj ℝ _ _ _))
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q49) rfl
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q67) (@Eq.refl Bool true)
   have q94 := @Cash.Proof.mulL ℝ _ q61 q68 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q80 q85 (Cash.Proof.node q80 q85) q92 q93 (@Cash.Proof.aj ℝ q4 q80 q85)
   have q95 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ q41 q9 (@Cash.Proof.azr ℝ _ _)) hl
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q38) rfl
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ q4 q35) rfl
   have q98 := Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@Cash.Proof.aj ℝ _ _ _)
   have q99 := Cash.Proof.hmul _ _ _ _ _ q95 (@Cash.Proof.hpos ℝ q4 (⟨3, 0, 0⟩) rfl) q98
   have q101 := @Cash.Proof.aLeaf ℝ q4 q49 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q102 := Cash.Proof.leaf ⟨0, 2, 0⟩ q49
   let q103 := Cash.Proof.leaf ⟨3, 0, 0⟩ q38
   have q104 := Cash.Proof.right0 _ _ _ _ _ q101 (@Cash.Proof.aj ℝ q4 q102 q103)
   let q105 := Cash.Proof.node q102 q103
   have q106 := Cash.Proof.left0 _ _ _ _ _ q104 (@Cash.Proof.aj ℝ q4 q105 q81)
   have q107 := @Cash.Proof.aLeaf ℝ q4 q67 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q108 := Cash.Proof.leaf ⟨0, 3, 0⟩ q35
   let q109 := Cash.Proof.node q86 q108
   let q110 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q111 := Cash.Proof.leaf ⟨1, 0, 0⟩ q110
   have q112 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q86 q108) (@Cash.Proof.aj ℝ q4 q109 q111)
   let q113 := Cash.Proof.leaf ⟨0, 2, 0⟩ q67
   let q114 := Cash.Proof.node q109 q111
   have q115 := Cash.Proof.both _ _ _ _ _ _ _ q107 q112 (@Cash.Proof.aj ℝ q4 q113 q114)
   have q116 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q105 q81) (Cash.Proof.node q113 q114)
   have q118 := @Cash.Proof.aLeaf ℝ q4 q35 (⟨2, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) rfl
   let q119 := Cash.Proof.node q86 q40
   have q120 := @Cash.Proof.right1 ℝ _ q86 q108 (Cash.Proof.leaf ⟨2, 0, 0⟩ q35) q40 q119 q118 (@Cash.Proof.aj ℝ q4 q86 q40)
   have q121 := Cash.Proof.right0 _ _ _ _ _ q120 (@Cash.Proof.aj ℝ q4 q119 q111)
   let q122 := Cash.Proof.node q119 q111
   have q123 := Cash.Proof.right1 _ _ _ _ _ q121 (@Cash.Proof.aj ℝ q4 q113 q122)
   have q124 := @Cash.Proof.cLeaf ℝ q4 q49 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q125 := @Cash.Proof.aLeaf ℝ q4 q38 (⟨0, 2, 0⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   have q126 := @Cash.Proof.both ℝ _ q51 q52 q102 q103 Cash.Proof.z q39 q39 q124 q125 (@Cash.Proof.azl ℝ q4 q39)
   let q127 := Cash.Proof.node q39 q81
   have q128 := @Cash.Proof.right0 ℝ _ q105 q81 q54 q39 q127 q126 (@Cash.Proof.aj ℝ q4 q39 q81)
   let q129 := Cash.Proof.node q113 q122
   have q130 := Cash.Proof.both _ _ _ _ _ _ _ q128 q123 (@Cash.Proof.aj ℝ q4 q127 q129)
   have q133 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q134 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 x) q133
   have q135 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q8
   have q136 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q134 q135
   have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
   have q138 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 x) (@Cash.Proof.normAtom ℝ q4 (log x)) q137
   let q139 := Cash.Proof.pre x 1 q18
   have q140 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q8) (Cash.Proof.leaf ⟨1, 0, 0⟩ q139)
   have q141 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
   have q142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q141 rfl
   have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q57 rfl
   let q144 : ℝ := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
   have q145 := Cash.Proof.mulR _ _ _ _ _ _ q142 q143 (@Cash.Proof.ajs ℝ q4 q144 q86)
   have q146 := Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q139)
   have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q146 rfl
   let q148 := Cash.Proof.pre (Nat.cast k) 1 q139
   let q149 := Cash.Proof.leaf ⟨1, 0, 0⟩ q148
   have q150 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q86 q144) q149
   have q151 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) (Cash.Proof.normAdd _ _ _ _ _ q136 q138 q140) (Cash.Proof.mulR _ _ _ _ _ _ q145 q147 q150)
   have q152 := Cash.Proof.normSub _ _ _ _ _ q151 q37 (@Cash.Proof.left1 ℝ _ q149 _ q40 _ _ (@Cash.Proof.left0 ℝ _ q86 q144 q40 q119 _ (@Cash.Proof.aj ℝ q4 q86 q40) (@Cash.Proof.aj ℝ _ q119 q144)) (@Cash.Proof.aj ℝ _ q149 _))
   have q153 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q154 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q9 q153
   have q155 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.normAtom ℝ q4 (log 0)) (@Cash.Proof.mzl ℝ _ _)
   have q156 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) (Cash.Proof.normAdd _ _ _ _ _ q154 q155 q153) q142
   have q157 := Cash.Proof.normSub _ _ _ _ _ q156 (@Cash.Proof.normNeg ℝ _ q34 q39 _ (@Cash.Proof.normAtom ℝ q4 q34) q42) (@Cash.Proof.ajs ℝ _ q144 _)
   have q158 := @Cash.Proof.cLeaf ℝ q4 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q159 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q160 := Cash.Proof.both _ _ _ _ _ _ _ q158 q159 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q161 := Cash.Proof.normSub _ _ _ _ _ q152 (Cash.Proof.normNeg _ _ _ q157 q160) (@Cash.Proof.both ℝ _ q149 _ q39 _ _ q119 _ (@Cash.Proof.aj ℝ _ q149 q39) (@Cash.Proof.left1 ℝ _ q119 q144 _ _ q119 q159 (@Cash.Proof.azr ℝ _ q119))
     (@Cash.Proof.aj ℝ _ _ q119))
   have q162 := @Cash.Proof.cLeaf ℝ q4 q110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q163 := Cash.Proof.leaf ⟨0, 1, 0⟩ q110
   have q164 := @Cash.Proof.normNeg ℝ _ q3 q111 q163 (@Cash.Proof.normAtom ℝ q4 q3) q162
   let q165 := Cash.Proof.node q149 q39
   let q166 := Cash.Proof.node q119 q163
   have q167 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q119 q163) (@Cash.Proof.aj ℝ q4 q165 q166)
   let q168 := arch k x - (Nat.cast k * (1 - 0 + 0 * log 0) - q34)
   have q170 := fun (q132 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub q168 _ _ _ _ q161 q164 q167) q132
   have q172 := @Cash.Proof.cLeaf ℝ q4 q148 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q173 := Cash.Proof.leaf ⟨0, 1, 0⟩ q148
   let q174 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
   have q175 := @Cash.Proof.both ℝ _ q149 q39 q173 q174 Cash.Proof.z Cash.Proof.z Cash.Proof.z q172 q42 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q176 := @Cash.Proof.cLeaf ℝ q4 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q177 := Cash.Proof.both _ _ _ _ _ _ _ q176 q43 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q178 := Cash.Proof.both _ _ _ _ _ _ _ q175 q177 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q179 := Cash.Proof.normSub (-q2) _ _ _ _ (Cash.Proof.normNeg q168 _ _ q161 q178) q164 (@Cash.Proof.left1 ℝ _ _ _ q163 _ _ (@Cash.Proof.aj ℝ _ _ q163) (@Cash.Proof.aj ℝ _ _ _))
   have q181 := fun (q171 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q179 q171
   have q182 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q2))
   let q184 := Cash.Proof.node q165 q166
   have q185 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q186 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q4) (@Cash.Proof.normOne ℝ q4) q185
   have q187 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q188 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q186 q187
   have q189 := @Cash.Proof.ajs ℝ q4 q144 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q190 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) q188 q189
   have q191 := @Cash.Proof.sendGap ℝ q4 ℕ (Cash.embeddingNat ℝ) 0 k rfl hk
   have q192 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
   have q193 := Cash.Proof.mulL _ _ _ _ _ _ q192 q58 (@Cash.Proof.aj ℝ q4 q8 q63)
   have q194 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify _ _ _ _ q190 q191) q12 q193
   have q195 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
   have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q62) rfl
   have q197 := Cash.Proof.mulL _ _ _ _ _ _ q195 q196 (@Cash.Proof.aj ℝ _ _ _)
   have q198 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q194 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q197
   have q199 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q56 q198 (@Cash.Proof.both ℝ _ q54 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q54 _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   let q200 := Cash.Proof.node q102 q39
   have q201 := @Cash.Proof.right0 ℝ _ q80 q39 q80 q102 q200 q101 (@Cash.Proof.aj ℝ q4 q102 q39)
   have q202 := Cash.Proof.left0 _ _ _ _ _ q201 (@Cash.Proof.aj ℝ q4 q200 q81)
   have q203 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q86 q40) (@Cash.Proof.aj ℝ q4 q119 q111)
   have q204 := Cash.Proof.both _ _ _ _ _ _ _ q107 q203 (@Cash.Proof.aj ℝ q4 q113 q122)
   have q205 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q200 q81) q129
   have q207 := @Cash.Proof.aLeaf ℝ q4 q38 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q208 := Cash.Proof.both _ _ _ _ _ _ _ q124 q207 (@Cash.Proof.azl ℝ q4 q174)
   let q209 := Cash.Proof.node q174 q81
   have q210 := @Cash.Proof.right0 ℝ _ q200 q81 q54 q174 q209 q208 (@Cash.Proof.aj ℝ q4 q174 q81)
   let q211 := Cash.Proof.leaf ⟨0, 2, 0⟩ q5
   have q212 := Cash.Proof.left1 _ _ _ _ _ q210 (@Cash.Proof.aj ℝ q4 q211 q209)
   have q213 := @Cash.Proof.aLeaf ℝ q4 q62 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q214 := @Cash.Proof.aLeaf ℝ q4 q35 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q215 := Cash.Proof.both _ _ _ _ _ _ _ q213 q214 (@Cash.Proof.aj ℝ _ q63 _)
   let q216 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
   let q217 := Cash.Proof.node q63 q216
   have q218 := Cash.Proof.right0 _ _ _ _ _ q215 (@Cash.Proof.aj ℝ q4 q217 q111)
   let q219 := Cash.Proof.node q217 q111
   have q220 := Cash.Proof.right1 _ _ _ _ _ q218 (@Cash.Proof.aj ℝ q4 q113 q219)
   have q221 := Cash.Proof.both _ _ _ _ _ _ _ q212 q220 (@Cash.Proof.aj ℝ _ _ _)
   have q223 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q13 (@Cash.Proof.aj ℝ _ _ _)
   have q224 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (∑'[q14] (n : ℕ), 1 / (Nat.cast n + 1) ^ 2) 1 Cash.Proof.eps))
   have q225 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (∑'[q14] (n : ℕ), 1 / (Nat.cast n + 1) ^ 2) 1 Cash.Proof.eps)) q144
   have q226 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q187 q224) q225
   have q227 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q223 (Cash.Proof.certify _ _ _ _ q190 q191) q226
   have q228 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q227 q12 q64
   have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (Nat.cast k) _ _ _ 1 q26) rfl
   let q230 := Cash.Proof.node q173 q73
   have q231 := @Cash.Proof.mulR ℝ _ q23 q22 q63 q173 q73 q230 q229 q71 (@Cash.Proof.aj ℝ q4 q173 q73)
   let q232 := Cash.Proof.pre (∑'[q14] (n : ℕ), 1 / (Nat.cast n + 1) ^ 2) 1 q139
   let q233 := Cash.Proof.leaf ⟨0, 1, 0⟩ q232
   have q234 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q68 q233) q230
   have q235 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q228 q25 (Cash.Proof.mulL _ _ _ _ _ _ q32 q231 q234)
   have q236 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 (log x)))
   have q237 := @Cash.Proof.cLeaf ℝ q4 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q238 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
   have q239 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|log x|)) (Cash.Proof.normNeg _ _ _ q20 q237) (@Cash.Proof.ajs ℝ q4 q22 q238)
   have q240 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q239 (And.left q236)
   have q241 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
   let q242 := Cash.Proof.leaf ⟨1, 0, 0⟩ q232
   have q243 := Cash.Proof.mulR _ _ _ _ _ _ q241 q31 (@Cash.Proof.ajs ℝ q4 q242 q68)
   have q244 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q12 q13 q16) q240 q243
   have q245 := @Cash.Proof.aLeaf ℝ q4 q67 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q246 := @Cash.Proof.cLeaf ℝ q4 q232 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q247 := Cash.Proof.leaf ⟨2, 0, 0⟩ q67
   have q248 := Cash.Proof.both _ _ _ _ _ _ _ q245 q246 (@Cash.Proof.azr ℝ q4 q247)
   have q249 := Cash.Proof.left1 _ _ _ _ _ q248 (@Cash.Proof.aj ℝ q4 q230 q247)
   have q250 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q235 q244 q249
   have q251 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
   have q252 := Cash.Proof.hmul _ _ _ _ _ q12 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q251
   have q253 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q250 q252 (@Cash.Proof.left0 ℝ _ q230 q247 _ _ _ (@Cash.Proof.left0 ℝ _ q173 q73 _ _ _ (@Cash.Proof.aj ℝ _ q173 _) (@Cash.Proof.aj ℝ _ _ q73))
     (@Cash.Proof.aj ℝ _ _ q247))
   have q254 := @Cash.Proof.cLeaf ℝ q4 q67 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q255 := @Cash.Proof.left0 ℝ _ q113 q219 q247 Cash.Proof.z q219 q254 (@Cash.Proof.azl ℝ q4 q219)
   have q256 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q257 := Cash.Proof.leaf ⟨2, 0, 0⟩ q5
   have q258 := @Cash.Proof.right1 ℝ _ q173 q257 q211 Cash.Proof.z q173 q256 (@Cash.Proof.azr ℝ q4 q173)
   have q259 := @Cash.Proof.cLeaf ℝ q4 q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q260 := @Cash.Proof.left1 ℝ _ q174 q81 q73 Cash.Proof.z q174 q259 (@Cash.Proof.azr ℝ q4 q174)
   let q261 := Cash.Proof.node q173 q174
   have q262 := @Cash.Proof.both ℝ _ q211 q209 (Cash.Proof.node q173 q257) q73 q173 q174 q261 q258 q260 (@Cash.Proof.aj ℝ q4 q173 q174)
   have q263 := Cash.Proof.both _ _ _ _ _ _ _ q262 q255 (@Cash.Proof.aj ℝ q4 q261 q219)
   have q265 := @Cash.Proof.cLeaf ℝ q4 q110 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q266 := Cash.Proof.both _ _ _ _ _ _ _ q177 q265 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q267 := Cash.Proof.both _ _ _ _ _ _ _ q175 q266 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q271 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast k) _ _ _ 1 q26) rfl
   let q272 := Cash.Proof.node q149 q73
   have q273 := @Cash.Proof.mulR ℝ _ q238 q22 q63 q149 q73 q272 q271 q71 (@Cash.Proof.aj ℝ q4 q149 q73)
   have q274 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q68 q242) q272
   have q275 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q228 q240 (Cash.Proof.mulL _ _ _ _ _ _ q243 q273 q274)
   have q276 := @Cash.Proof.cLeaf ℝ q4 q148 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q277 := Cash.Proof.node q174 q73
   have q278 := Cash.Proof.both _ _ _ _ _ _ _ q276 (@Cash.Proof.aj ℝ q4 q174 q73) (@Cash.Proof.azl ℝ q4 q277)
   let q279 := Cash.Proof.node q242 q163
   have q280 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q163 q242) (@Cash.Proof.aj ℝ q4 q217 q279)
   let q281 := Cash.Proof.node q217 q279
   have q282 := Cash.Proof.right1 _ _ _ _ _ q280 (@Cash.Proof.aj ℝ q4 q68 q281)
   have q283 := @Cash.Proof.aj ℝ q4 q277 (Cash.Proof.node q68 q281)
   have q285 := Cash.Proof.both _ _ _ _ _ _ _ q42 q259 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q286 := @Cash.Proof.aLeaf ℝ q4 q67 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q287 := @Cash.Proof.right1 ℝ _ q242 q163 q111 Cash.Proof.z q242 q162 (@Cash.Proof.azr ℝ q4 q242)
   have q288 := @Cash.Proof.both ℝ _ q119 q111 q217 q279 Cash.Proof.z q242 q242 q177 q287 (@Cash.Proof.azl ℝ q4 q242)
   have q289 := @Cash.Proof.both ℝ _ q113 q122 q68 q281 q85 q242 (Cash.Proof.node q85 q242) q286 q288 (@Cash.Proof.aj ℝ q4 q85 q242)
   have q290 := Cash.Proof.both _ _ _ _ _ _ _ q285 q289 (@Cash.Proof.azl ℝ _ _)
   have q292 := Cash.Proof.both _ _ _ _ _ _ _ q83 q246 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q297 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q18)
   have q298 := Cash.Proof.preR (∑'[q14] (n : ℕ), 1 / (Nat.cast n + 1) ^ 2) _ _ _ 1 q297
   have q299 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q298 (@Eq.refl Bool true)
   have q300 := Cash.Proof.preR q34 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q18)
   have q301 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q300 rfl
   let q302 := Cash.Proof.pre q34 1 q18
   let q303 := Cash.Proof.leaf ⟨1, 0, 0⟩ q302
   have q304 := Cash.Proof.mulR _ _ _ _ _ _ q299 q301 (@Cash.Proof.aj ℝ q4 q233 q303)
   have q305 := Cash.Proof.preR (arch_series k x) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q18)
   have q306 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q305 rfl
   let q307 := Cash.Proof.pre (arch_series k x) 1 q18
   let q308 := Cash.Proof.leaf ⟨0, 1, 0⟩ q307
   have q309 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q233 q303) q308
   have q312 := @Cash.Proof.cLeaf ℝ q4 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q313 := @Cash.Proof.right0 ℝ _ q61 q174 q80 Cash.Proof.z q174 q312 (@Cash.Proof.azl ℝ q4 q174)
   let q314 := Cash.Proof.node q61 q174
   have q315 := @Cash.Proof.left0 ℝ _ q80 q81 q314 q174 q209 q313 (@Cash.Proof.aj ℝ q4 q174 q81)
   let q316 := Cash.Proof.node q86 q216
   have q317 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q86 q216) (@Cash.Proof.aj ℝ q4 q316 q111)
   let q318 := Cash.Proof.node q316 q111
   have q319 := Cash.Proof.left1 _ _ _ _ _ q317 (@Cash.Proof.aj ℝ q4 q85 q318)
   have q320 := @Cash.Proof.aj ℝ q4 q209 (Cash.Proof.node q85 q318)
   have q322 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q146 rfl
   have q323 := Cash.Proof.right0 _ _ _ _ _ q187 (@Cash.Proof.azl ℝ q4 q144)
   have q324 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q190 q191) q323
   have q325 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q26 rfl
   have q328 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q86 q216 _ q63 q217 q213 (@Cash.Proof.aj ℝ _ q63 q216)) (@Cash.Proof.aj ℝ q4 q217 q111)
   have q329 := Cash.Proof.right1 _ _ _ _ _ q328 (@Cash.Proof.aj ℝ q4 q85 q219)
   have q330 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q173 q209) (Cash.Proof.node q85 q219)
   have q337 := @Cash.Proof.right0 ℝ _ q63 q216 q86 Cash.Proof.z q216 q176 (@Cash.Proof.azl ℝ q4 q216)
   have q338 := @Cash.Proof.both ℝ _ q86 q111 q217 q163 q216 Cash.Proof.z q216 q337 q162 (@Cash.Proof.azr ℝ q4 q216)
   let q339 := Cash.Proof.node q85 q216
   have q340 := @Cash.Proof.left1 ℝ _ q85 (Cash.Proof.node q86 q111) (Cash.Proof.node q217 q163) q216 q339 q338 (@Cash.Proof.aj ℝ q4 q85 q216)
   let q341 := Cash.Proof.node q80 q174
   have q342 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q80 q174) (@Cash.Proof.aj ℝ q4 q341 q81)
   let q343 := Cash.Proof.node q341 q81
   have q344 := Cash.Proof.right1 _ _ _ _ _ q342 (@Cash.Proof.aj ℝ q4 q173 q343)
   have q345 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q173 q343) q339
   have q347 := @Cash.Proof.aLeaf ℝ q4 q38 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q348 := Cash.Proof.leaf ⟨2, 0, 0⟩ q38
   let q349 := Cash.Proof.node q80 q39
   have q350 := @Cash.Proof.right1 ℝ _ q80 q174 q348 q39 q349 q347 (@Cash.Proof.aj ℝ q4 q80 q39)
   have q351 := Cash.Proof.right0 _ _ _ _ _ q350 (@Cash.Proof.aj ℝ q4 q349 q81)
   let q352 := Cash.Proof.node q349 q81
   have q353 := Cash.Proof.right1 _ _ _ _ _ q351 (@Cash.Proof.aj ℝ q4 q173 q352)
   have q354 := @Cash.Proof.aLeaf ℝ q4 q35 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q355 := Cash.Proof.node q85 q40
   have q356 := @Cash.Proof.right1 ℝ _ q85 q216 (Cash.Proof.leaf ⟨0, 2, 0⟩ q35) q40 q355 q354 (@Cash.Proof.aj ℝ q4 q85 q40)
   let q357 := Cash.Proof.node q173 q352
   have q358 := Cash.Proof.both _ _ _ _ _ _ _ q353 q356 (@Cash.Proof.aj ℝ q4 q357 q355)
   have q359 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q38) rfl
   have q360 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q35) rfl
   have q361 := Cash.Proof.mulL _ _ _ _ _ _ q359 q360 (@Cash.Proof.aj ℝ _ q348 _)
   have q362 := Cash.Proof.hmul _ _ _ _ _ q95 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q361
   have q364 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q300 rfl
   have q365 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q305 rfl
   let q366 := Cash.Proof.leaf ⟨0, 1, 0⟩ q302
   let q367 := Cash.Proof.leaf ⟨1, 0, 0⟩ q307
   have q368 := Cash.Proof.mulR _ _ _ _ _ _ q364 q365 (@Cash.Proof.ajs ℝ q4 q366 q367)
   have q369 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q367 q314) (Cash.Proof.node q216 q366)
   have q370 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q314 q367) (@Cash.Proof.aj ℝ q4 q216 q366) q369
   let q372 := Cash.Proof.node q367 q149
   let q373 := Cash.Proof.node q314 q73
   have q374 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q367 q149) (@Cash.Proof.aj ℝ q4 q314 q73) (@Cash.Proof.aj ℝ q4 q372 q373)
   let q375 := Cash.Proof.node q242 q366
   have q376 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q366 q242) (@Cash.Proof.aj ℝ q4 q216 q375)
   let q377 := Cash.Proof.node q216 q375
   have q378 := Cash.Proof.right1 _ _ _ _ _ q376 (@Cash.Proof.aj ℝ q4 q68 q377)
   let q379 := Cash.Proof.node q372 q373
   let q380 := Cash.Proof.node q68 q377
   have q381 := Cash.Proof.both _ _ _ _ _ _ _ q374 q378 (@Cash.Proof.aj ℝ q4 q379 q380)
   have q383 := @Cash.Proof.right1 ℝ _ q367 q149 q173 Cash.Proof.z q367 q276 (@Cash.Proof.azr ℝ q4 q367)
   have q384 := Cash.Proof.both _ _ _ _ _ _ _ q312 q42 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q385 := Cash.Proof.both _ _ _ _ _ _ _ q384 q259 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q386 := @Cash.Proof.both ℝ _ q173 q352 q372 q373 q367 Cash.Proof.z q367 q383 q385 (@Cash.Proof.azr ℝ q4 q367)
   have q387 := @Cash.Proof.cLeaf ℝ q4 q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q388 := @Cash.Proof.right0 ℝ _ q216 q375 q40 Cash.Proof.z q375 q43 (@Cash.Proof.azl ℝ q4 q375)
   have q389 := @Cash.Proof.both ℝ _ q85 q40 q68 q377 Cash.Proof.z q375 q375 q387 q388 (@Cash.Proof.azl ℝ q4 q375)
   let q390 := Cash.Proof.node q367 q375
   have q391 := @Cash.Proof.both ℝ _ q357 q355 q379 q380 q367 q375 q390 q386 q389 (@Cash.Proof.aj ℝ q4 q367 q375)
   have q396 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q148) (@Eq.refl Bool true)
   have q397 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q72) (@Eq.refl Bool true)
   let q398 := Cash.Proof.leaf ⟨1, 0, 1⟩ q148
   let q399 := Cash.Proof.leaf ⟨1, 0, 1⟩ q72
   have q400 := Cash.Proof.mulL _ _ _ _ _ _ q396 q397 (@Cash.Proof.aj ℝ q4 q398 q399)
   have q401 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q67) rfl
   have q402 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q232) (@Eq.refl Bool true)
   let q403 := Cash.Proof.leaf ⟨1, 0, 1⟩ q67
   let q404 := Cash.Proof.leaf ⟨1, 0, 1⟩ q232
   have q405 := Cash.Proof.mulL _ _ _ _ _ _ q401 q402 (@Cash.Proof.aj ℝ q4 q403 q404)
   let q406 := Cash.Proof.node q398 q399
   have q407 := @Cash.Proof.aj ℝ q4 q406 (Cash.Proof.node q403 q404)
   have q408 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q275 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q400 q405 q407)
   have q410 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q298 rfl
   have q411 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q300 rfl
   have q412 := @Cash.Proof.mulR ℝ _ q61 q174 q238 q242 q366 q375 q410 q411 (@Cash.Proof.aj ℝ q4 q242 q366)
   have q413 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q305 rfl
   have q414 := @Cash.Proof.mulR ℝ _ q314 q216 q238 q375 q367 q390 q412 q413 (@Cash.Proof.ajs ℝ q4 q375 q367)
   let q416 := Cash.Proof.node q80 q81
   let q417 := Cash.Proof.node q111 q303
   have q418 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q111 q303) (@Cash.Proof.aj ℝ q4 q86 q417)
   let q419 := Cash.Proof.node q86 q417
   have q420 := Cash.Proof.left1 _ _ _ _ _ q418 (@Cash.Proof.aj ℝ q4 q85 q419)
   have q421 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q308 q416) (Cash.Proof.node q85 q419)
   have q422 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q416 q308) q420 q421
   have q423 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q300 rfl
   have q424 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q305 rfl
   have q425 := @Cash.Proof.mulR ℝ _ q39 q40 q238 q303 q308 (Cash.Proof.node q308 q303) q423 q424 (@Cash.Proof.ajs ℝ q4 q303 q308)
   have q429 := @Cash.Proof.aLeaf ℝ q4 q62 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   have q430 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ q62) q216 q86 q63 q217 q429 (@Cash.Proof.aj ℝ q4 q63 q216)
   have q431 := Cash.Proof.left0 _ _ _ _ _ q430 (@Cash.Proof.aj ℝ q4 q217 q417)
   let q432 := Cash.Proof.node q217 q417
   have q433 := Cash.Proof.left1 _ _ _ _ _ q431 (@Cash.Proof.aj ℝ q4 q85 q432)
   have q434 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q435 := @Cash.Proof.left1 ℝ _ q308 q257 q211 Cash.Proof.z q308 q434 (@Cash.Proof.azr ℝ q4 q308)
   let q436 := Cash.Proof.node q308 q209
   have q437 := @Cash.Proof.both ℝ _ (Cash.Proof.node q308 q257) q416 q211 q314 q308 q209 q436 q435 q315 (@Cash.Proof.aj ℝ q4 q308 q209)
   have q438 := @Cash.Proof.aj ℝ q4 q436 (Cash.Proof.node q85 q432)
   have q440 := @Cash.Proof.cLeaf ℝ q4 q307 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q441 := @Cash.Proof.right0 ℝ _ q308 q209 q367 Cash.Proof.z q209 q440 (@Cash.Proof.azl ℝ q4 q209)
   have q442 := @Cash.Proof.cLeaf ℝ q4 q302 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q443 := @Cash.Proof.right1 ℝ _ q111 q303 q366 Cash.Proof.z q111 q442 (@Cash.Proof.azr ℝ q4 q111)
   let q444 := Cash.Proof.node q242 q111
   have q445 := @Cash.Proof.left1 ℝ _ q242 q366 q417 q111 q444 q443 (@Cash.Proof.aj ℝ q4 q242 q111)
   have q446 := Cash.Proof.right1 _ _ _ _ _ q445 (@Cash.Proof.aj ℝ q4 q217 q444)
   let q447 := Cash.Proof.node q217 q444
   have q448 := Cash.Proof.right1 _ _ _ _ _ q446 (@Cash.Proof.aj ℝ q4 q85 q447)
   have q449 := @Cash.Proof.aj ℝ q4 q209 (Cash.Proof.node q85 q447)
   have q451 := Cash.Proof.right1 _ _ _ _ _ q260 (@Cash.Proof.aj ℝ q4 q173 q174)
   have q452 := @Cash.Proof.cLeaf ℝ q4 q232 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q453 := @Cash.Proof.left0 ℝ _ q242 q111 q233 Cash.Proof.z q111 q452 (@Cash.Proof.azl ℝ q4 q111)
   have q454 := @Cash.Proof.left1 ℝ _ q217 q444 q233 q111 q219 q453 (@Cash.Proof.aj ℝ q4 q217 q111)
   have q455 := @Cash.Proof.both ℝ _ q85 q447 q68 q233 Cash.Proof.z q219 q219 q387 q454 (@Cash.Proof.azl ℝ q4 q219)
   have q456 := Cash.Proof.both _ _ _ _ _ _ _ q451 q455 (@Cash.Proof.aj ℝ q4 q261 q219)
   have q461 := @Cash.Proof.aLeaf ℝ q4 q38 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   let q462 := Cash.Proof.node q173 q39
   have q463 := @Cash.Proof.left1 ℝ _ q173 q174 q348 q39 q462 q461 (@Cash.Proof.aj ℝ q4 q173 q39)
   have q464 := @Cash.Proof.aLeaf ℝ q4 q35 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   let q465 := Cash.Proof.node q63 q40
   have q466 := @Cash.Proof.left1 ℝ _ q63 q216 (Cash.Proof.leaf ⟨0, 2, 0⟩ q35) q40 q465 q464 (@Cash.Proof.aj ℝ q4 q63 q40)
   have q467 := Cash.Proof.left0 _ _ _ _ _ q466 (@Cash.Proof.aj ℝ q4 q465 q163)
   have q468 := @Cash.Proof.aj ℝ q4 q462 (Cash.Proof.node q465 q163)
   have q470 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q80 q39) (@Cash.Proof.aj ℝ q4 q349 q81)
   have q471 := Cash.Proof.right1 _ _ _ _ _ q470 (@Cash.Proof.aj ℝ q4 q173 q352)
   have q472 := Cash.Proof.right0 _ _ _ _ _ q176 (@Cash.Proof.azl ℝ q4 q40)
   have q473 := Cash.Proof.both _ _ _ _ _ _ _ q472 q162 (@Cash.Proof.azr ℝ q4 q40)
   have q474 := Cash.Proof.left1 _ _ _ _ _ q473 (@Cash.Proof.aj ℝ q4 q85 q40)
   have q475 := Cash.Proof.both _ _ _ _ _ _ _ q471 q474 (@Cash.Proof.aj ℝ q4 q357 q355)
   have q477 := @Cash.Proof.aLeaf ℝ q4 q148 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
   have q478 := @Cash.Proof.aLeaf ℝ q4 q72 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
   let q479 := Cash.Proof.leaf ⟨0, 1, 1⟩ q72
   have q480 := Cash.Proof.right1 _ _ _ _ _ q478 (@Cash.Proof.aj ℝ q4 q349 q479)
   let q481 := Cash.Proof.leaf ⟨0, 1, 1⟩ q148
   let q482 := Cash.Proof.node q349 q479
   have q483 := Cash.Proof.both _ _ _ _ _ _ _ q477 q480 (@Cash.Proof.aj ℝ q4 q481 q482)
   have q484 := @Cash.Proof.aLeaf ℝ q4 q67 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
   let q485 := Cash.Proof.leaf ⟨0, 1, 1⟩ q67
   let q486 := Cash.Proof.node q40 q404
   have q487 := Cash.Proof.both _ _ _ _ _ _ _ q484 (@Cash.Proof.ajs ℝ q4 q404 q40) (@Cash.Proof.aj ℝ q4 q485 q486)
   have q488 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q481 q482) (Cash.Proof.node q485 q486)
   have q490 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q148) rfl
   let q491 := Cash.Proof.node q481 q399
   have q492 := @Cash.Proof.mulL ℝ _ q173 q73 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q481 q399 q491 q490 q397 (@Cash.Proof.aj ℝ q4 q481 q399)
   have q493 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q232) rfl
   let q494 := Cash.Proof.leaf ⟨0, 1, 1⟩ q232
   have q495 := Cash.Proof.mulL _ _ _ _ _ _ q401 q493 (@Cash.Proof.aj ℝ q4 q403 q494)
   have q496 := @Cash.Proof.aj ℝ q4 q491 (Cash.Proof.node q403 q494)
   have q497 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q235 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q492 q495 q496)
   have q498 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q139) rfl
   have q499 := Cash.Proof.mulL _ _ _ _ _ _ q498 q147 (@Cash.Proof.ajs ℝ _ _ q149)
   have q501 := @Cash.Proof.aLeaf ℝ q4 q148 (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q502 := @Cash.Proof.right0 ℝ _ q481 q399 q149 q398 q406 q501 (@Cash.Proof.aj ℝ q4 q398 q399)
   let q503 := Cash.Proof.leaf ⟨0, 1, 0⟩ q139
   let q504 := Cash.Proof.node q503 q403
   have q505 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q503 q403) (@Cash.Proof.aj ℝ q4 q504 q494)
   have q506 := @Cash.Proof.aj ℝ q4 q406 (Cash.Proof.node q504 q494)
   have q509 := @Cash.Proof.cLeaf ℝ q4 q148 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q510 := @Cash.Proof.cLeaf ℝ q4 q72 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q511 := @Cash.Proof.both ℝ _ q349 q479 q314 q399 Cash.Proof.z Cash.Proof.z Cash.Proof.z q384 q510 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q512 := @Cash.Proof.both ℝ _ q481 q482 q398 (Cash.Proof.node q314 q399) Cash.Proof.z Cash.Proof.z Cash.Proof.z q509 q511 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q513 := @Cash.Proof.cLeaf ℝ q4 q67 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q514 := @Cash.Proof.right1 ℝ _ q503 q403 q485 Cash.Proof.z q503 q513 (@Cash.Proof.azr ℝ q4 q503)
   have q515 := @Cash.Proof.cLeaf ℝ q4 q232 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q516 := @Cash.Proof.both ℝ _ q40 q404 q216 q494 Cash.Proof.z Cash.Proof.z Cash.Proof.z q43 q515 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q517 := @Cash.Proof.both ℝ _ q485 q486 q504 (Cash.Proof.node q216 q494) q503 Cash.Proof.z q503 q514 q516 (@Cash.Proof.azr ℝ q4 q503)
   have q518 := Cash.Proof.both _ _ _ _ _ _ _ q512 q517 (@Cash.Proof.azl ℝ q4 q503)
   have q520 := @Cash.Proof.cLeaf ℝ q4 q139 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q525 := fun (q1 : ¬q3 ≤ (Nat.cast k + B) * x * (1 + |log x|)) => have q90 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q89 (@Cash.Proof.negLE ℝ _ q3 _ q1) :); have q294 := (fun (q7 : Cash.Proof.Holds Cash.Proof.Kind.ge q8) =>
     have q91 := (Cash.Proof.heqMul _ _ _ (@Cash.Proof.heqMul ℝ _ _ _ q61 (@Cash.Proof.heq ℝ _ _ q8 q12 q7 (@Cash.Proof.cLeaf ℝ _ q5 _ _ (@Eq.refl Bool true))) q16) q69 :); have q100 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _
     (Cash.Proof.heqMul _ _ _ q91 q94) q99 (@Cash.Proof.both ℝ _ q80 q85 _ _ _ _ _ (@Cash.Proof.aj ℝ _ q80 _) (@Cash.Proof.aj ℝ _ q85 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q117 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q90 q100
     (Cash.Proof.both _ _ _ _ _ _ _ q106 q115 q116) :); have q131 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q56 q117 q130 :); have q206 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q90 (@Cash.Proof.hadd ℝ _ _ _ _ _ _
     (Cash.Proof.heqMul _ _ _ q91 q94) q95 (@Cash.Proof.both ℝ _ q80 q85 q39 q40 _ _ _ (@Cash.Proof.aj ℝ _ q80 q39) (@Cash.Proof.aj ℝ _ q85 q40) (@Cash.Proof.aj ℝ _ _ _))) (Cash.Proof.both _ _ _ _ _ _ _ q202 q204 q205) :);
     have q222 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q199 q206 q221 :); have q264 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q222 q253 q263 :); have q269 := (fun
     (q183 : Cash.Proof.Holds Cash.Proof.Kind.eq q184) => have q268 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q183 q264 q267 :); (Cash.Proof.hfalse q268 :) :); have q270 := (Or.resolve_left (Or.imp q170 q181 (And.right q182)) q269 :);
     have q284 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q270 q275 (Cash.Proof.both _ _ _ _ _ _ _ q278 q282 q283) :); have q291 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q131 q284 q290 :);
     have q293 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q33 q291 q292 :); (Cash.Proof.hfalse q293 :) :); have q321 := (Cash.Proof.hadd _ _ _ _ _ q90 q46 (Cash.Proof.both _ _ _ _ _ _ _ q315 q319 q320) :);
     have q524 := (fun (q295 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)) => have q394 := (fun (q296 : Cash.Proof.Holds Cash.Proof.Kind.gt q23) => have q310 := (Cash.Proof.hmul _ _ _ _ _ q296 q46
     (Cash.Proof.mulR _ _ _ _ _ _ q304 q306 q309) :); have q326 := (Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q324 (Cash.Proof.hmul _ _ _ _ _ q295 q296 q325) q322 :);
     have q327 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q321 q326 (@Cash.Proof.left0 ℝ _ q209 _ q173 _ _ (@Cash.Proof.ajs ℝ _ q209 q173) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q331 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hadd ℝ _ _ _ q257 _ _ (@Cash.Proof.hmul ℝ _ _ _ _ _ q257 q295 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q251) q198
     (@Cash.Proof.right0 ℝ _ q211 _ q257 _ _ (@Cash.Proof.cLeaf ℝ _ q5 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))) q327 (Cash.Proof.right1 _ _ _ _ _ q329 q330) :);
     have q332 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hmul ℝ _ _ _ _ q23 _ (@Cash.Proof.hmul ℝ _ _ _ _ _ _ q227 q295 q64) q296 (@Cash.Proof.mulL ℝ _ q61 q63 q23 q233 q173 _ q28 q229
     (@Cash.Proof.ajs ℝ _ q233 q173))) q275 (@Cash.Proof.both ℝ _ q173 q233 q272 _ q73 q68 _ (@Cash.Proof.right0 ℝ _ q149 q73 q173 _ q73 q276 (@Cash.Proof.azl ℝ _ q73)) (@Cash.Proof.right1 ℝ _ q68 q242 q233 _ q68 q246
     (@Cash.Proof.azr ℝ _ q68)) (@Cash.Proof.aj ℝ _ q73 q68)) :); have q333 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q331 q332 (@Cash.Proof.both ℝ _ _ _ q73 q68 q261 q219 _
     (@Cash.Proof.left1 ℝ _ q173 q209 q73 q174 q261 q260 (@Cash.Proof.aj ℝ q4 q173 q174)) (@Cash.Proof.left0 ℝ _ q85 q219 q68 _ q219 (@Cash.Proof.cLeaf ℝ _ q67 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 q219))
     (@Cash.Proof.aj ℝ q4 q261 q219)) :); have q335 := (fun (q311 : Cash.Proof.Holds Cash.Proof.Kind.eq q184) => have q334 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q311 q333 q267 :); (Cash.Proof.hfalse q334 :) :);
     have q336 := (Or.resolve_left (Or.imp q170 q181 (And.right q182)) q335 :); have q346 := (Cash.Proof.hadd _ _ _ _ _ q90 q336 (Cash.Proof.both _ _ _ _ _ _ _ q344 q340 q345) :);
     have q363 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q362 q346 q358 :); have q371 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q46 (Cash.Proof.hmul _ _ _ _ _ q296 q95 q368) q370 :);
     have q382 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q371 q275 q381 :); have q392 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q363 q382 q391 :);
     have q393 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q310 q392 (@Cash.Proof.both ℝ _ q308 _ q367 q375 _ _ _ (@Cash.Proof.cLeaf ℝ _ q307 _ _ (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ q233 q303 q242 q366 _ _ _ q246
     (@Cash.Proof.cLeaf ℝ _ q302 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q393 :) :); have q427 := (Cash.Proof.hmul _ _ _ _ _ q295 (@Cash.Proof.hpos ℝ q4
     (⟨2, 0, 0⟩) rfl) q251 :); have q522 := (fun (q395 : Cash.Proof.Holds Cash.Proof.Kind.ge q238) => have q415 := (@Cash.Proof.hmul ℝ _ Cash.Proof.Kind.ge Cash.Proof.Kind.ge q238 (Cash.Proof.node q314 q216) q390 q395 q46 q414 :);
     have q426 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q90 (Cash.Proof.hmul _ _ _ _ _ q395 q95 q425) q422 :); have q428 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q426 q427 (@Cash.Proof.left0 ℝ _ _ _ q257 _ _
     (@Cash.Proof.left0 ℝ _ q308 q416 q257 _ _ (@Cash.Proof.aj ℝ _ q308 q257) (@Cash.Proof.aj ℝ _ _ q416)) (@Cash.Proof.aj ℝ _ _ _)) :); have q439 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q428
     (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q198 q46 (@Cash.Proof.both ℝ _ q211 _ q314 q216 _ _ _ (@Cash.Proof.aj ℝ _ q211 q314) (@Cash.Proof.aj ℝ _ _ q216) (@Cash.Proof.aj ℝ _ _ _))) (Cash.Proof.both _ _ _ _ _ _ _ q437 q433 q438) :);
     have q450 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q415 q439 (Cash.Proof.both _ _ _ _ _ _ _ q441 q448 q449) :); have q457 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q450 q235 q456 :);
     have q459 := (fun (q409 : Cash.Proof.Holds Cash.Proof.Kind.eq q184) => have q458 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q409 q457 q267 :); (Cash.Proof.hfalse q458 :) :); have q460 := (Or.resolve_left (Or.imp q170 q181
     (And.right q182)) q459 :); have q469 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q460 q362 (Cash.Proof.both _ _ _ _ _ _ _ q463 q467 q468) :); have q476 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q90 q469 q475 :);
     have q489 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q408 q476 (Cash.Proof.both _ _ _ _ _ _ _ q483 q487 q488) :); have q500 := (Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.certify _ _ _ _ q190 q191)
     (Cash.Proof.hmul _ _ _ _ _ q295 q395 q137) q499 :); have q507 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q500 q497 (Cash.Proof.both _ _ _ _ _ _ _ q502 q505 q506) :);
     have q508 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q507 q46 (@Cash.Proof.both ℝ _ q406 _ q314 q216 _ _ _ (@Cash.Proof.left1 ℝ _ q398 q399 q314 _ _ (@Cash.Proof.ajs ℝ _ q399 q314) (@Cash.Proof.aj ℝ _ q398 _))
     (@Cash.Proof.left1 ℝ _ q504 q494 q216 _ _ (@Cash.Proof.ajs ℝ _ q494 q216) (@Cash.Proof.aj ℝ _ q504 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q519 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q489 q508 q518 :);
     have q521 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hmul ℝ _ _ _ _ q238 _ q295 q395 q137) q519 q520 :); (Cash.Proof.hfalse q521 :) :); (Or.elim (Cash.Proof.branchStrong _ _ q237) q394 q522 :) :);
     (Or.elim (Cash.Proof.branchWeak _ _ q6) q294 q524 :)
   exact Classical.byContradiction q525)

end OAI.NumberTheory.RankCircuits.Zeta
