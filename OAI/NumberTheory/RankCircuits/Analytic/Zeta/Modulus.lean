-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Explicit

/-! Zero side continuity and RH modulus. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open Set Filter

variable {K : Type*} [Field K] [NumberField K]

def RH (K : Type*) [Field K] [NumberField K] := ∀ w : Spectrum K, w.z.re = 1/2

variable [IsGalois ℚ K]

lemma waves_cont : ContinuousOn (waves K) Moments.I := by
  refine continuousOn_tsum ?_ ((summable_mass K).mul_left 2) (fun w _ hx ↦ w.norm_signal hx)
  intro w
  exact ((((Complex.continuous_ofReal_cpow_const w.strip.1).add
    (Complex.continuous_ofReal_cpow_const w.strip')).sub continuous_const |>.sub
    Complex.continuous_ofReal).div_const _).continuousOn

open Complex in
lemma phase_eq (z : ℂ) (t : ℝ) :
    (Real.exp t : ℂ)^z = exp (t*z) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← ofReal_log (Real.exp_pos _).le, Real.log_exp]

open Real

lemma phase_mod {z : ℂ} (hp : 0 ≤ z.re) (hq : z.re ≤ 1)
    (u : ℝ) (hu : |u| ≤ 1) :
    ‖Complex.exp (u*z) - 1‖ ≤ 4 * min 1 (|u| * ‖z‖) := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul]
  set v := (u:ℂ) * z
  rcases le_total ‖v‖ 1 with h | h
  · rw [min_eq_right h]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     have q3 := @norm_nonneg ℂ SeminormedAddCommGroup.toSeminormedAddGroup v
     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q9 := fun (q1 : ¬‖Complex.exp v - 1‖ ≤ 4 * ‖v‖) => have q4 : (0 : ℝ) ≤ (‖Complex.ofReal u * z‖) := (q3 :); have q5 : ((4 * ‖v‖) : ℝ) < (‖Complex.exp v - 1‖) := ((not_le.mp q1) :);
       have q7 : ((‖Complex.exp v - 1‖) : ℝ) ≤ (2 * ‖v‖) := ((Complex.norm_exp_sub_one_le h) :); (lt_irrefl _ (by linear_combination q4 + (1 / 2) * q5 + (1 / 2) * q7 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q9)

  · rw [min_eq_left h]
    apply (norm_sub_le ..).trans
    rw [Complex.norm_exp, norm_one]
    have hv : v.re ≤ 1 := by simp [v]; (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := @Cash.Rules.abs_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) u
                                        have q8 := fun (q1 : ¬u * z.re ≤ 1) => have q3 : ((-u) : ℝ) ≤ (|u|) := ((And.left (And.right (And.right q2))) :); have q4 : (u : ℝ) ≤ (|u|) := ((And.left (And.right q2)) :);
                                          have q5 : (1 : ℝ) < (u * z.re) := ((not_le.mp q1) :); have q6 : (u : ℝ) ≤ (|u|) := ((And.left (And.right q2)) :);
                                          (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr q3) (sub_nonneg.mpr hq)) + (mul_nonneg (sub_nonneg.mpr q4) (sub_nonneg.mpr hp)) + 2 * q5 + q6 + 2 * hu : (0 : ℝ) < 0) :)
                                        exact Classical.byContradiction q8)
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     have q7 := fun (q1 : ¬rexp v.re + 1 ≤ 4 * 1) => have q3 : ((rexp 1) : ℝ) < 2.7182818286 := ((by exact_mod_cast exp_one_lt_d9) :); have q4 : ((rexp v.re) : ℝ) ≤ (rexp 1) := ((Iff.mpr (@exp_le_exp v.re 1) hv) :);
       have q5 : ((4 * 1) : ℝ) < (rexp v.re + 1) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + q4 + q5 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q7)

lemma phase_sub (z : ℂ) (hp : 0 ≤ z.re) (hq : z.re ≤ 1)
    (t u : ℝ) (hu : |u| ≤ 1) :
    ‖(exp (t+u) : ℂ)^z - (exp t : ℂ)^z‖ ≤ exp (t*z.re) * (4 * min 1 (|u| * ‖z‖)) := by
  rw [phase_eq, phase_eq, Complex.ofReal_add, add_mul, Complex.exp_add,
    ← mul_sub_one]
  rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (phase_mod hp hq u hu) (exp_pos _).le

lemma signal_sub (rh : RH K) (w : Spectrum K) {t u : ℝ} (ht : t ≤ 0) (hu : |u| ≤ 1) :
    ‖w.signal (exp (t+u)) - w.signal (exp t)‖ ≤
      6 * exp (t/2) * (w.mass * min 1 (|u| * w.h)) := by
  let r := min 1 (|u| * w.h)
  have he (z : ℂ) (hp : 1/2 ≤ z.re) (hq : z.re ≤ 1) (hz : ‖z‖ ≤ w.h) :
      ‖(exp (t+u) : ℂ)^z - (exp t : ℂ)^z‖ ≤ exp (t/2) * (4 * r) := by
    refine (phase_sub z (by (set_option backward.isDefEq.respectTransparency false in
                             have q4 := fun (q1 : ¬0 ≤ z.re) => have q2 : (z.re : ℝ) < 0 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination hp + q2 : (0 : ℝ) < 0) :)
                             exact Classical.byContradiction q4)) hq t u hu).trans ?_
    unfold r
    gcongr
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q5 := fun (q1 : ¬t * z.re ≤ t / 2) => have q3 : ((t / 2) : ℝ) < (t * z.re) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination 2 * (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr ht)) + 2 * q3 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q5)
  have h₁ := he w.z (rh w).ge w.strip.2.le (by (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 qi2 _
                                                have q4 := fun (q1 : ¬‖Spectrum.z w‖ ≤ Spectrum.h w) => have q2 : ((1 + ‖Spectrum.z w‖) : ℝ) < (‖Spectrum.z w‖) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q2 : (0 : ℝ) < 0) :)
                                                exact Classical.byContradiction q4))
  have h₂ := he (1-w.z) (by rw [Complex.sub_re, Complex.one_re, rh w]; norm_num)
    (by rw [Complex.sub_re, Complex.one_re, rh w]; norm_num)
    (by simpa [Spectrum.h] using norm_sub_le 1 w.z)
  have h₃ := he 1 (by norm_num) (by norm_num) (by simpa using w.h_one)
  simp only [Complex.cpow_one] at h₃
  rw [Spectrum.signal, Spectrum.signal, ← sub_div, norm_div,
    sub_sub_sub_comm, sub_sub_sub_cancel_right, add_sub_add_comm,
    norm_mul, norm_mul, Complex.norm_ofNat]
  have hp := norm_pos_iff.mpr w.ne
  have hq := norm_pos_iff.mpr w.one_sub_ne
  refine (div_le_div_of_nonneg_right (le_trans (norm_sub_le ..)
    (add_le_add (le_trans (norm_add_le ..) (add_le_add h₁ h₂)) h₃)) (by positivity)).trans ?_
  apply le_of_eq
  unfold r Spectrum.mass
  field_simp
  ring
lemma waves_sub (rh : RH K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t u : ℝ), 1 ≤ t → |u| ≤ exp (-t/2) →
      ‖waves K (exp (-t+u)) - waves K (exp (-t))‖ ≤ C * exp (-t) * (1+t)^2 := by
  obtain ⟨D,hD,h⟩ := weighted_mass K
  refine ⟨6 * exp 1 * D, by positivity, fun t u ht hu ↦ ?_⟩
  let a := 1 / (1+t)
  have ha : 0 < a := by (set_option backward.isDefEq.respectTransparency false in
                         let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                         let q4 := 1 + t
                         have q6 := fun (q2 : 0 < q4⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                           (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q2
                         have q8 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q9 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q10 := Cash.Proof.both _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                         have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ t _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normAtom ℝ _ t) (@Cash.Proof.aj ℝ _ _ _)) q10
                         have q12 := @Cash.Proof.azl ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)))
                         have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q11 q12
                         have q15 := fun (q7 : q4 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 q7
                         have q16 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 q4))
                         have q18 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps)
                         have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                         have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (@Cash.Proof.normAtom ℝ q3 (q4⁻¹)) q19
                         have q21 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q22 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 q4) q20) q21
                         have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q22 (@Cash.Proof.azl ℝ _ _)
                         have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                         have q29 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q28
                         have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ t _ _ _ _ (@Cash.Proof.normAtom ℝ _ t) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q8) (@Cash.Proof.ajs ℝ _ _ _)) ht
                         have q31 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q32 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                         have q33 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q29 q30 (Cash.Proof.right0 _ _ _ _ _ q31 q32)
                         have q34 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q35 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q36 := Cash.Proof.both _ _ _ _ _ _ _ q34 q35 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                         have q38 := fun (q1 : ¬0 < a) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 (Cash.Proof.negLT _ _ _ q1) :); have q26 := (fun (q17 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩
                           (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q17 q24 q21) :); have q27 := (Or.resolve_left (Or.imp q6 q15 (And.left q16)) q26 :);
                           have q37 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q33 q36 :); (Cash.Proof.hfalse q37 :)
                         exact Classical.byContradiction q38)
  have ha' : a ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                          let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                          have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q3
                          let q5 := Cash.Proof.pre t 1 Cash.Proof.eps
                          have q6 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                          have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q4 q6
                          have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 ht
                          have q9 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                          have q10 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q8 (Cash.Proof.right0 _ _ _ _ _ q3 q9)
                          let q11 := 1 + t
                          let q12 := q11⁻¹
                          let q13 := Cash.Proof.pre q12 1 Cash.Proof.eps
                          have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q13) rfl
                          have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normAtom ℝ q2 q12) q14
                          have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q17 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 1 q11) q15) q16 (@Cash.Proof.azr ℝ _ _)
                          have q18 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 ha
                          have q19 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q13)
                          have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                          have q21 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q10 q18 q20
                          have q23 := @Cash.Proof.cLeaf ℝ q2 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q24 := Cash.Proof.both _ _ _ _ _ _ _ q3 q23 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ t _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normAtom ℝ q2 t) (@Cash.Proof.aj ℝ _ _ _)) q24
                          let q26 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                          have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q25 (@Cash.Proof.azl ℝ q2 q26)
                          have q29 := fun (q22 : q11 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q27 q22
                          have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ t _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normAtom ℝ q2 t) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q2 q12)
                            (@Cash.Proof.mulL ℝ _ _ _ _ _ _ _ q14 q20 (@Cash.Proof.aj ℝ _ _ _))
                          have q32 := @Cash.Proof.cLeaf ℝ q2 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          let q33 := Cash.Proof.pre t 1 q13
                          have q34 := @Cash.Proof.cLeaf ℝ q2 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q35 := Cash.Proof.both _ _ _ _ _ _ _ q32 q34 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q31 q35) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                          have q38 := fun (q30 : q11 * q12 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q36 q30
                          have q39 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q11))
                          have q43 := fun (q41 : q12 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q12 _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.normNeg ℝ _ q12 _ _ (@Cash.Proof.normAtom ℝ q2 q12) q32)
                            (@Cash.Proof.azl ℝ _ _)) q41
                          have q46 := fun (q44 : 0 < q11) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q11 _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ t _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normAtom ℝ q2 t)
                            (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q44
                          have q47 := And.left (And.right (@Cash.Rules.inv_rule ℝ q2 q11))
                          have q50 := fun (q48 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q48 q18 (@Cash.Proof.cLeaf ℝ _ q13 _ _ rfl))
                          have q51 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q52 := @Cash.Proof.cLeaf ℝ q2 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q53 := Cash.Proof.both _ _ _ _ _ _ _ q51 q52 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q55 := fun (q40 : Cash.Proof.Holds Cash.Proof.Kind.eq q26) => have q54 := (Cash.Proof.hadd _ _ _ _ _ q40 (Or.resolve_left (Or.imp q43 q46 q47) q50) q53 :); (Cash.Proof.hfalse q54 :)
                          have q56 := Or.resolve_left (Or.imp q29 q38 (And.right (And.right q39))) q55
                          have q58 := Cash.Proof.both _ _ _ _ _ _ _ q51 q32 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q59 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q33)
                          have q62 := fun (q1 : ¬a ≤ 1) => have q57 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 1 q11) q15) q4 (@Cash.Proof.ajs ℝ _ _ _))
                            (Cash.Proof.negLE _ _ _ q1) :); have q60 := (Cash.Proof.hadd _ _ _ _ _ q57 q56 (Cash.Proof.right0 _ _ _ _ _ q58 q59) :); have q61 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q21 q60 q34 :);
                            (Cash.Proof.hfalse q61 :)
                          exact Classical.byContradiction q62)
  let r := exp (-t/2)
  have hr : 0 < r := exp_pos _
  have hr' : |u| ≤ 1 := hu.trans (exp_le_one_iff.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          have q5 := fun (q1 : ¬-t / 2 ≤ 0) => have q3 : (0 : ℝ) < (-t / 2) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination ht + 2 * q3 : (0 : ℝ) < 0) :)
                                                          exact Classical.byContradiction q5)))
  have hx (x : ℝ) (hp : 0 < x) :
      min 1 (|u| * x) ≤ r * exp 1 * x^(1-a) := by
    calc
      _ ≤ min 1 (r*x) := by gcongr
      _ ≤ (r*x)^(1-a) := by
        rcases le_total 1 (r*x) with hl | hl
        · exact le_trans (min_le_left ..) (one_le_rpow hl (by (set_option backward.isDefEq.respectTransparency false in
                                                               have q5 := fun (q1 : ¬0 ≤ 1 - a) => have q2 : ((1 / (1 + t)) : ℝ) ≤ 1 := (ha' :); have q3 : ((1 - 1 / (1 + t)) : ℝ) < 0 := ((not_le.mp q1) :);
                                                                 (lt_irrefl _ (by linear_combination q2 + q3 : (0 : ℝ) < 0) :)
                                                               exact Classical.byContradiction q5)))
        · exact le_trans (min_le_right ..) (self_le_rpow_of_le_one (by positivity) hl
            (by (set_option backward.isDefEq.respectTransparency false in
                 have q5 := fun (q1 : ¬1 - a ≤ 1) => have q2 : (0 : ℝ) < (1 / (1 + t)) := (ha :); have q3 : (1 : ℝ) < (1 - 1 / (1 + t)) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q2 + q3 : (0 : ℝ) < 0) :)
                 exact Classical.byContradiction q5)))
      _ ≤ _ := by
        rw [mul_rpow hr.le hp.le]
        gcongr
        unfold r
        rw [← exp_add, ← exp_mul, exp_le_exp]
        (set_option backward.isDefEq.respectTransparency false in
         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         let q4 := 1 + t
         let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
         have q6 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q7 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q8 := Cash.Proof.both _ _ _ _ _ _ _ q6 q7 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
         have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ t _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normAtom ℝ _ t) (@Cash.Proof.aj ℝ _ _ _)) q8
         have q10 := @Cash.Proof.azl ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)))
         have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q9 q10
         have q13 := fun (q3 : q4 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q11 q3
         let q15 := q4⁻¹
         let q16 := Cash.Proof.pre q15 1 Cash.Proof.eps
         have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q16) rfl
         have q18 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q16)
         have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
         have q20 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q16))
         have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ t _ _ _ (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.normAtom ℝ _ t) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q5 q15) (Cash.Proof.mulL _ _ _ _ _ _ q17 q19 q20)
         have q22 := @Cash.Proof.cLeaf ℝ q5 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q23 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre t 1 q16) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
         have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q21 q24) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
         have q27 := fun (q14 : q4 * q15 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q25 q14
         have q28 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q4))
         have q32 := fun (q30 : q15 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q15 _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.normNeg ℝ _ q15 _ _ (@Cash.Proof.normAtom ℝ q5 q15) q22)
           (@Cash.Proof.azl ℝ _ _)) q30
         have q35 := fun (q33 : 0 < q4) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ t _ _ _ (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.normAtom ℝ _ t) (@Cash.Proof.aj ℝ _ _ _))
           (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q33
         have q36 := And.left (And.right (@Cash.Rules.inv_rule ℝ q5 q4))
         have q38 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ _ q4) (@Cash.Proof.normMul ℝ _ _ q15 _ _ _ (@Cash.Proof.normOne ℝ q5)
           (@Cash.Proof.normAtom ℝ q5 q15) q17)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) ha
         have q39 := @Cash.Proof.cLeaf ℝ q5 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q41 := fun (q37 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q37 q38 q39)
         have q42 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q43 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q44 := Cash.Proof.both _ _ _ _ _ _ _ q42 q43 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
         have q46 := fun (q29 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)))) => have q45 := (Cash.Proof.hadd _ _ _ _ _ q29
           (Or.resolve_left (Or.imp q32 q35 q36) q41) q44 :); (Cash.Proof.hfalse q45 :)
         have q47 := Or.resolve_left (Or.imp q13 q27 (And.right (And.right q28))) q46
         have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q7
         have q49 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
         have q50 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q49
         have q51 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre t 1 Cash.Proof.eps)
         have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q51 rfl
         have q53 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (-t) 2) (Cash.Proof.normMul _ _ _ _ _ q48 q50 q52)
         have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ _ q4) (@Cash.Proof.normMul ℝ _ _ q15 _ _ _ (@Cash.Proof.normOne ℝ q5)
           (@Cash.Proof.normAtom ℝ q5 q15) q17)) q22) (@Cash.Proof.aj ℝ _ _ _)
         have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q51 rfl
         have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q18 rfl
         have q57 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre t 1 q16))
         have q58 := Cash.Proof.normMul _ _ _ _ _ q53 q54 (Cash.Proof.mulR _ _ _ _ _ _ q55 q56 q57)
         have q59 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
         have q60 := Cash.Proof.both _ _ _ _ _ _ _ q6 q59 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
         have q61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ q53 (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.ajs ℝ _ _ _)) q60
         have q62 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre t 1 q16))
         have q63 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre t 1 q16))
         have q64 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q59 q62) q63
         have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
         have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 (Cash.Proof.pre t 1 q16)) (@Eq.refl Bool true)
         have q68 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q16))
         have q70 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) q38 (@Cash.Proof.aj ℝ _ _ _)
         have q71 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
         have q72 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)
         have q73 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q16))
         have q74 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q71 q72) q73
         have q77 := fun (q1 : ¬-t / 2 * (1 - a) ≤ -t / 2 + 1) => have q65 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q58 q61 q64) (@Cash.Proof.negLE ℝ _ _ _ q1) :);
           have q69 := (Cash.Proof.hmul _ _ _ _ _ q65 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q66 q67 q68) :); have q75 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q70 q69 q74 :);
           have q76 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q47 q75 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q6 q39 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ _ _ _
           (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q76 :)
         exact Classical.byContradiction q77)
  have hsum {v : ℝ} (hv : v ≤ 0) := waves_sum K ⟨(exp_pos v).le, exp_le_one_iff.mpr hv⟩
  refine le_of_tendsto ((hsum (v := -t+u) (by (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := @Cash.Rules.abs_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) u
                                               have q6 := fun (q1 : ¬-t + u ≤ 0) => have q3 : (u : ℝ) ≤ (|u|) := ((And.left (And.right q2)) :); have q4 : (0 : ℝ) < (-t + u) := ((not_le.mp q1) :);
                                                 (lt_irrefl _ (by linear_combination hr' + q3 + q4 + ht : (0 : ℝ) < 0) :)
                                               exact Classical.byContradiction q6))).sub (hsum (v := -t) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                              have q4 := fun (q1 : ¬-t ≤ 0) => have q2 : (0 : ℝ) < (-t) := ((not_le.mp q1) :);
                                                                                                                (lt_irrefl _ (by linear_combination ht + q2 : (0 : ℝ) < 0) :)
                                                                                                              exact Classical.byContradiction q4)))).norm ?_
  filter_upwards with S
  apply le_trans (norm_sum_le ..)
  calc
    _ ≤ ∑ w ∈ S, (6*r*(r * exp 1)) * (w.mass * w.h^(1-a)) := by
      refine Finset.sum_le_sum fun w _ ↦ (signal_sub rh w (by (set_option backward.isDefEq.respectTransparency false in
                                                               have q4 := fun (q1 : ¬-t ≤ 0) => have q2 : (0 : ℝ) < (-t) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination ht + q2 : (0 : ℝ) < 0) :)
                                                               exact Classical.byContradiction q4)) hr').trans ?_
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hx _ w.h_pos) w.mass_pos.le)
        (by positivity)).trans (le_of_eq (by unfold r; ring))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (h a ha ha' S) (by positivity)).trans (le_of_eq ?_)
      rw [show exp (-t) = r * r by unfold r; rw [← exp_add, add_halves]]
      simp only [a, div_pow, one_pow, div_one, div_div_eq_mul_div]
      ring

end OAI.NumberTheory.RankCircuits.Zeta
