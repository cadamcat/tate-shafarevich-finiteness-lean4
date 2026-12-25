-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Wash

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Zeta Tally
open scoped ComplexConjugate

def center (u : ℝ) : ℂ := ⟨1/2,u⟩

lemma center_neg (u) : center (-u) = conj (center u) := rfl

lemma tone_neg (u t : ℝ) : tone (-u) t = conj (tone u t) := by
  rw [tone,tone,← Complex.exp_conj]
  simp

lemma flash_conj (A : Band) (z : ℂ) : flash A (conj z) = conj (flash A z) := by
  simp [flash,ph,← Complex.exp_conj]

lemma flash_center_ne (A : Band) (u) : flash A (center u) ≠ 0 :=
  flash_ne _ (by change (0:ℝ)<1/2; (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    have q5 := fun (q1 : @Not (@LT.lt ℝ _ 0 (1 / 2))) => have q3 : ((1 / 2) : ℝ) ≤ 0 := ((not_lt.mp q1) :); (lt_irrefl _ (by linear_combination q3 : (0 : ℝ) < 0) :)
                                    exact Classical.byContradiction q5))

/-- Complex volume on the center line. -/
def sound (A : Band) (u i : ℝ) :=
  flash (exactBand A i) (center u) * tone (-u) i

lemma sound_zero (A : Band) (u) : sound A u 0 = flash A (center u) := by
  simp [sound,exactBand,tone]


def chord (A : Band) (t : Finset ℝ) (f : ℝ → ℝ) (u : ℝ) :=
  ∑ i ∈ insert 0 t, f i * sound A u i

variable (K : Type) [Field K] [NumberField K]

def power (A : Band) (t : Finset ℝ) (f : ℝ → ℝ) :=
  ∑ i ∈ insert 0 t, ∑ j ∈ insert 0 t, f i * f j * ping K A i j

/-- Frequency-domain form. -/
def energy (g : ℝ → ℂ) :=
  ∑' w : Spectrum K, w.mass * ‖g w.z.im‖^2

variable {K} [IsGalois ℚ K]

lemma sound_sum (rh : RH K) (A : Band) (i j : ℝ) :
    HasSum (fun w : Spectrum K =>
      w.mass * sound A w.z.im i * conj (sound A w.z.im j)) (ping K A i j : ℂ) := by
  refine (kernel_sum K (exactBand A i) (exactBand A j) i j).congr_fun (fun w => ?_)
  have eq : center w.z.im = w.z := Complex.ext (rh w).symm rfl
  have dual : 1-w.z = conj w.z := by
    apply Complex.ext
    · rw [Complex.sub_re,Complex.one_re,Complex.conj_re]; (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1 qi2 _
                                                           let q2 := (Spectrum.z w).re
                                                           let q3 := 1 - q2
                                                           let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                           let q6 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                           have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q7
                                                           have q9 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                                           have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q8 q9
                                                           have q11 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q12 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q13 := Cash.Proof.both _ _ _ _ _ _ _ q11 q12 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                           have q14 := @Cash.Proof.aLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                           let q15 := Cash.Proof.leaf ⟨2, 0, 0⟩ q6
                                                           have q16 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q15
                                                           have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (Cash.Proof.normNeg _ _ _ q10 q13) (Cash.Proof.right1 _ _ _ _ _ q14 q16)
                                                           have q18 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ q17 q4
                                                           have q20 := @Cash.Proof.aLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                           have q21 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q6)
                                                           have q22 := Cash.Proof.normSub _ _ _ _ _ q10 q8 (Cash.Proof.left1 _ _ _ _ _ q20 q21)
                                                           have q23 := fun (q19 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q22 q19
                                                           have q25 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                           have q26 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q25
                                                           have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                           have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q26 q27
                                                           have q29 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 2) q28) q8 (@Cash.Proof.aj ℝ _ _ _)
                                                           have q30 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q29 (rh w)
                                                           have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                           have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                                           have q33 := Cash.Proof.heqMul _ _ _ q30 (Cash.Proof.mulL _ _ _ _ _ _ q31 q32 q21)
                                                           have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                           have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                                           have q36 := Cash.Proof.heqMul _ _ _ q33 (Cash.Proof.mulL _ _ _ _ _ _ q34 q35 q16)
                                                           have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                           have q38 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                                           have q39 := Cash.Proof.heqMul _ _ _ q36 (Cash.Proof.mulL _ _ _ _ _ _ q37 q38 q21)
                                                           have q41 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q15)) => have q40 := (Cash.Proof.hadd _ _ _ _ _ q24 q39
                                                             (@Cash.Proof.both ℝ _ _ q15 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q6 _ _ rfl) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q40 :)
                                                           have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                           have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                                           have q45 := Cash.Proof.heqMul _ _ _ q30 (Cash.Proof.mulL _ _ _ _ _ _ q43 q44 q16)
                                                           have q46 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                           have q47 := Cash.Proof.both _ _ _ _ _ _ _ q11 q46 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                           have q49 := fun (q1 : ¬q3 = q2) => have q42 := (Or.resolve_left (Or.imp q18 q23 (Cash.Proof.neCases _ _ _ q1)) q41 :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q42 q45 q47) :)
                                                           exact Classical.byContradiction q49)
    · simp
  have coinEq : coin w.z = w.mass := by
    rw [coin,Spectrum.mass,dual,Complex.mul_conj,Complex.norm_conj,
      ← sq,← Complex.normSq_eq_norm_sq,one_div,Complex.ofReal_inv]

  have car : carrier w.z (j-i) = tone (-w.z.im) i * tone w.z.im j := by
    have half : w.z-1/2 = w.z.im * Complex.I := by
      apply Complex.ext <;> simp [rh w]
    rw [carrier,half,tone,tone,← Complex.exp_add,Complex.ofReal_sub,Complex.ofReal_neg]
    congr 1; ring
  rw [sound,sound,eq,toll,dual,flash_conj,coinEq,car,map_mul, ← tone_neg,neg_neg]
  ac_rfl

lemma ping_diag (rh : RH K) (A : Band) (i) : 0 ≤ ping K A i i := by
  apply HasSum.nonneg (L := .unconditional _) (g := fun w : Spectrum K => w.mass * ‖sound A w.z.im i‖^2)
    (fun w => mul_nonneg w.mass_pos.le (sq_nonneg _))
  apply Complex.hasSum_ofReal.mp
  exact (sound_sum rh A i i).congr_fun (fun w => by
    rw [mul_assoc,Complex.mul_conj,Complex.ofReal_mul,Complex.normSq_eq_norm_sq])

lemma power_eq (rh : RH K) (A : Band) (t : Finset ℝ) (f : ℝ → ℝ) :
    power K A t f = energy K (chord A t f) := by
  symm
  apply HasSum.tsum_eq
  apply Complex.hasSum_ofReal.mp
  rw [power,Complex.ofReal_sum]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  refine (hasSum_sum (fun i _ => hasSum_sum
    (fun j _ => (sound_sum rh A i j).mul_left ((f i:ℂ) * f j)))).congr_fun (fun w => ?_)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, chord,
    map_sum, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_mul,Complex.conj_ofReal]
  ac_rfl

attribute [local instance] ratGal

omit [IsGalois ℚ K] in
lemma ping_symm (A : Band) (i j : ℝ) : ping K A i j = ping K A j i :=
  kernel_symm ..

omit [IsGalois ℚ K] in
lemma ideal_symm (A : Band) (a : ℝ → ℝ) (i j : ℝ) :
    ideal K A a i j = ideal K A a j i := by
  rw [ideal,mul_comm (a i), ping_symm (K := K),ping_symm (K := ℚ)]
  rfl

lemma power_bound (rat : RH ℚ) (rh : RH K) (A : Band) (t : Finset ℝ)
    (f a : ℝ → ℝ) (h : ∀ i ∈ insert 0 t, Hue K (a i)) (one : a 0 = 1)
    {m : ℕ} (low : f 0 = m) :
    2 * (down K A m + payPairs t f (ideal K A a)) ≤
      power ℚ A t f + power K A t (a * f) - power ℚ A t (a * f) := by
  let r (i j) := f i * f j * ideal K A a i j
  have total :
      power ℚ A t f + power K A t (a * f) - power ℚ A t (a * f) =
      ∑ i ∈ insert 0 t, ∑ j ∈ insert 0 t, r i j := by
    unfold power
    (suffices q0 : ∀ (i : ℝ), @Eq ℝ (@HSub.hSub ℝ ℝ ℝ (@instHSub ℝ instField.toDivisionRing.toAddGroupWithOne.toAddGroup.toSub) (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ (@Distrib.toAdd ℝ
       (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (∑ j ∈ insert 0 t, f i * f j * ping ℚ A i j) (∑ j ∈ insert 0 t, (a * f) i * (a * f) j * ping K A i j))
       (∑ j ∈ insert 0 t, (a * f) i * (a * f) j * ping ℚ A i j)) (∑ j ∈ insert 0 t, r i j) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 _
        exact @Sums.pointwise _ _ _ _ _ _ false (sumEq (insert 0 t)) _ _ _ _ (@Sums.sub ℝ _ ℝ _ _ _ _ _ _ (@Sums.add ℝ _ ℝ _ _ _ _ _ _ (@Sums.self ℝ _ ℝ _ _ _ True.intro) (@Sums.self ℝ _ ℝ _ _ _ True.intro))
          (@Sums.self ℝ _ ℝ _ _ _ True.intro)) (@Sums.self ℝ _ ℝ _ _ _ True.intro) True.intro q0)); intro i
    (suffices q0 : ∀ (x17 : ℝ), @Eq ℝ (@HSub.hSub ℝ ℝ ℝ (@instHSub ℝ instField.toDivisionRing.toAddGroupWithOne.toAddGroup.toSub) (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ (@Distrib.toAdd ℝ
       (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (f i * f x17 * ping ℚ A i x17) ((a * f) i * (a * f) x17 * ping K A i x17)) ((a * f) i * (a * f) x17 * ping ℚ A i x17)) (r i x17) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 _
        have q1 := @Sums.self ℝ instField ℝ (Finset.sum (insert 0 t)) (sumSummator (insert 0 t)) (fun i_1 => r i i_1) True.intro
        exact @Sums.pointwise _ _ _ _ _ _ false (sumEq (insert 0 t)) _ _ _ _ (@Sums.sub ℝ _ ℝ _ _ _ _ _ _ (@Sums.add ℝ _ ℝ _ _ _ _ _ _ (@Sums.self ℝ _ ℝ _ _ _ True.intro) (@Sums.self ℝ _ ℝ _ _ _ True.intro))
          (@Sums.self ℝ _ ℝ _ _ _ True.intro)) q1 True.intro q0)); intro j
    dsimp [r,ideal,blend]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     let q2 := ping ℚ A i j
     let q3 := ping K A i j
     let q4 := f i * f j * q2 + a i * f i * (a j * f j) * q3 - a i * f i * (a j * f j) * q2
     let q5 := f i * f j * (a i * a j * q3 + (1 - a i * a j) * q2)
     let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q8 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (f j) 1 Cash.Proof.eps)
     have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (f i) _ _ _ 1 q8) rfl
     have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (f i)) (@Cash.Proof.normAtom ℝ q7 (f j)) q9
     have q11 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (a j) 1 Cash.Proof.eps)
     have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (a i) _ _ _ 1 q11) rfl
     have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (a i)) (@Cash.Proof.normAtom ℝ q7 (a j)) q12
     let q14 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q15 := Cash.Proof.preL (a j) _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q14)
     have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (a i) _ _ _ 1 q15) (@Eq.refl Bool true)
     have q17 := Cash.Proof.normMul _ _ _ _ _ q13 (@Cash.Proof.normAtom ℝ q7 q3) q16
     let q18 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q18) rfl
     let q20 := Cash.Proof.pre (a i) 1 (Cash.Proof.pre (a j) 1 Cash.Proof.eps)
     have q21 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q20)
     have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q21 rfl
     let q23 := Cash.Proof.pre q2 1 q20
     have q24 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (Cash.Proof.leaf ⟨0, 1, 0⟩ q23)
     have q25 := @Cash.Proof.cLeaf ℝ q7 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q26 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
     have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) (Cash.Proof.normNeg _ _ _ q13 q25) q26
     have q28 := Cash.Proof.normMul _ _ _ _ _ q27 (@Cash.Proof.normAtom ℝ q7 q2) (Cash.Proof.mulL _ _ _ _ _ _ q19 q22 q24)
     have q29 := Cash.Proof.normAdd _ _ _ _ _ q17 q28 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     let q30 := Cash.Proof.pre (a i) 1 (Cash.Proof.pre (a j) 1 q14)
     have q31 := Cash.Proof.preL (f j) _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q30)
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (f i) _ _ _ 1 q31) (@Eq.refl Bool true)
     have q33 := Cash.Proof.preL (f j) _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q18)
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (f i) _ _ _ 1 q33) (@Eq.refl Bool true)
     let q35 := Cash.Proof.pre (f j) 1 q30
     let q36 := Cash.Proof.pre (f i) 1 q35
     let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
     let q38 := Cash.Proof.pre (f i) 1 (Cash.Proof.pre (f j) 1 q18)
     let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
     have q40 := Cash.Proof.mulR _ _ _ _ _ _ q32 q34 (@Cash.Proof.ajs ℝ q7 q37 q39)
     have q41 := @Cash.Proof.preL ℝ _ (f j) Cash.Proof.eps q23 q23 1 (@Cash.Proof.epsL ℝ q7 q23)
     let q42 := Cash.Proof.pre (f j) 1 q23
     have q43 := @Cash.Proof.preL ℝ _ (f i) (Cash.Proof.pre (f j) 1 Cash.Proof.eps) q23 q42 1 q41
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q43 (@Eq.refl Bool true)
     have q45 := Cash.Proof.mulR _ _ _ _ _ _ q40 q44 (@Cash.Proof.aj ℝ _ _ _)
     have q46 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (a i) 1 Cash.Proof.eps)
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (f i) _ _ _ 1 q46) rfl
     have q48 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (a i)) (@Cash.Proof.normAtom ℝ q7 (f i)) q47
     have q49 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (a j) 1 Cash.Proof.eps)
     have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (f j) _ _ _ 1 q49) rfl
     have q51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (a j)) (@Cash.Proof.normAtom ℝ q7 (f j)) q50
     have q52 := Cash.Proof.preR (f j) _ _ _ 1 (Cash.Proof.preL (a i) _ _ _ 1 q11)
     have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (f i) _ _ _ 1 q52) (@Eq.refl Bool true)
     have q54 := Cash.Proof.preL (f j) _ _ _ 1 (Cash.Proof.preL (a i) _ _ _ 1 q15)
     let q55 := Cash.Proof.pre (f j) 1 q20
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ (f i) q55 q14 q35 1 q54) (@Eq.refl Bool true)
     have q57 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q48 q51 q53) (@Cash.Proof.normAtom ℝ q7 q3) q56
     have q58 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ q2 _ _ q39 q10 (@Cash.Proof.normAtom ℝ q7 q2) q34) q57 (@Cash.Proof.aj ℝ q7 q39 q37)
     have q59 := @Cash.Proof.preL ℝ _ (f i) q55 q18 q42 1 (Cash.Proof.preL (f j) _ _ _ 1 q21)
     have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 (@Eq.refl Bool true)
     have q61 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q48 q51 q53) (@Cash.Proof.normAtom ℝ q7 q2) q60
     let q62 := Cash.Proof.pre (f i) 1 q42
     have q63 := @Cash.Proof.cLeaf ℝ q7 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q64 := Cash.Proof.normSub _ _ _ _ _ q58 (Cash.Proof.normNeg _ _ _ q61 q63) (@Cash.Proof.aj ℝ _ _ _)
     have q65 := @Cash.Proof.cLeaf ℝ q7 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q66 := @Cash.Proof.cLeaf ℝ q7 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q67 := @Cash.Proof.cLeaf ℝ q7 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q68 := @Cash.Proof.both ℝ _ q39 q37 (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) (Cash.Proof.leaf ⟨0, 1, 0⟩ q36) Cash.Proof.z Cash.Proof.z Cash.Proof.z q66 q67 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q69 := Cash.Proof.both _ _ _ _ _ _ _ q68 q65 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q70 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q10 q29 q45) (Cash.Proof.normNeg _ _ _ q64 q69) q69
     have q71 := fun (q6 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q5) => Cash.Proof.certify _ _ _ _ q70 q6
     have q74 := fun (q72 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q4) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q4 q5 _ _ _ q64 (@Cash.Proof.normNeg ℝ _ q5 _ _ (Cash.Proof.normMul _ _ _ _ _ q10 q29 q45) q69) q69) q72
     have q76 := @Cash.Proof.mzl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q77 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q7) q76
     have q79 := fun (q75 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q78 := (Cash.Proof.hadd _ _ _ _ _ q75 q77 (@Cash.Proof.azl ℝ q7 Cash.Proof.z) :); (Cash.Proof.hfalse q78 :)
     have q82 := fun (q1 : ¬q4 = q5) => have q80 := (Or.resolve_left (Or.imp q71 q74 (Cash.Proof.neCases _ _ _ q1)) q79 :); have q81 := (Cash.Proof.hadd _ _ _ _ _ q80 (@Cash.Proof.hz ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z) :);
       (Cash.Proof.hfalse q81 :)
     exact Classical.byContradiction q82)
  rw [total, ← pairs_expand, add_comm (down ..), mul_add]
  apply add_le_add
  · unfold payPairs r
    (suffices q0 : ∀ (i : ℝ × ℝ), @LE.le ℝ instPreorder.toLE (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) 2 (f i.1 * f i.2 * ideal K A a i.1 i.2))
       (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ instAddCommMonoid.toAddCommSemigroup.toAddCommMagma.toAdd) (f i.1 * f i.2 * ideal K A a i.1 i.2) (f i.2 * f i.1 * ideal K A a i.2 i.1)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 _
        exact @Sums.pointwise _ _ _ _ _ _ false (sumLe (pairs (insert 0 t))) _ _ _ _ (@Sums.mul_left ℝ _ _ _ _ _ _ _ (@Sums.self ℝ _ _ _ _ _ True.intro)) (@Sums.self ℝ _ _ _ _ _ True.intro) True.intro q0)); intro p
    rw [ideal_symm A a p.2 p.1]; (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1 qi2 _
                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q3 := f p.1 * f p.2 * ideal K A a p.1 p.2
                                  have q6 := fun (q1 : ¬2 * q3 ≤ q3 + f p.2 * f p.1 * ideal K A a p.1 p.2) => have q4 : ((q3 + f p.2 * f p.1 * ideal K A a p.1 p.2) : ℝ) < (2 * q3) := ((not_le.mp q1) :);
                                    (lt_irrefl _ (by linear_combination q4 : (0 : ℝ) < 0) :)
                                  exact Classical.byContradiction q6)
  · have nn (i) (hi : i ∈ insert 0 t) : 0 ≤ r i i := by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 qi3
       have q2 := @Cash.Rules.abs_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (a i)
       have q12 := fun (q1 : ¬0 ≤ r i i) => have q3 : ((-a i) : ℝ) ≤ (|a i|) := ((And.left (And.right (And.right q2))) :); have q4 : ((a i) : ℝ) ≤ (|a i|) := ((And.left (And.right q2)) :); have q5 : (0 : ℝ) ≤ (|a i|) := ((And.left q2) :);
         have q6 : ((|a i|) : ℝ) ≤ 1 := ((@Hue.abs _ _ qi2 _ (h _ hi)) :); have q7 : ((|a i|) : ℝ) ≤ 1 := ((@Hue.abs _ _ qi2 _ (h _ hi)) :); have q8 : (0 : ℝ) ≤ (ping ℚ A i i) := ((@ping_diag _ _ Rat.numberField ratGal rat A i) :);
         have q9 : ((f i * f i * (a i * a i * ping K A i i + (1 - a i * a i) * ping ℚ A i i)) : ℝ) < 0 := ((not_le.mp q1) :); have q10 : (0 : ℝ) ≤ (ping K A i i) := ((@ping_diag _ _ qi2 qi3 rh A i) :);
         (lt_irrefl _ (by linear_combination (mul_nonneg (mul_self_nonneg (f i)) (mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr q3) (sub_nonneg.mpr q4)) (mul_nonneg (sub_nonneg.mpr q5) (sub_nonneg.mpr q6)))
                            (sub_nonneg.mpr q7)) (sub_nonneg.mpr q8))) + q9 + (mul_nonneg (mul_self_nonneg (f i)) (mul_nonneg (mul_self_nonneg (a i)) (sub_nonneg.mpr q10))) : (0 : ℝ) < 0) :)
       exact Classical.byContradiction q12)
    apply le_trans _ (Finset.single_le_sum nn (Finset.mem_insert_self 0 t))
    simp only [r,low,ideal,one,blend,ping,exactBand,if_true,down]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q5 := fun (q1 : ¬2 * (Nat.cast m ^ 2 * kernel K A A 0 0 / 2) ≤ Nat.cast m * Nat.cast m * (1 * 1 * kernel K A A 0 0 + (1 - 1 * 1) * kernel ℚ A A 0 0)) =>
       have q3 : ((Nat.cast m * Nat.cast m * (1 * 1 * kernel K A A 0 0 + (1 - 1 * 1) * kernel ℚ A A 0 0)) : ℝ) < (2 * (Nat.cast m ^ 2 * kernel K A A 0 0 / 2)) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q5)

open scoped Topology

variable (K)

/-- Energy convergence for eventually uniformly bounded waveforms. -/
lemma energy_limit {I : Type} {l : Filter I} {g : I → ℝ → ℂ} {z : ℝ → ℂ} {M : ℝ}
    (bound : ∀ᶠ i in l, ∀ u, ‖g i u‖ ≤ M)
    (lim : ∀ w : Spectrum K, Tendsto (fun i => g i w.z.im) l (𝓝 (z w.z.im))) :
    Tendsto (fun i => energy K (g i)) l (𝓝 (energy K z)) := by
  apply tendsto_tsum_of_dominated_convergence ((summable_mass K).mul_right (M^2))
  · intro w
    exact ((lim w).norm.pow 2).const_mul _
  · filter_upwards [bound] with i h w
    rw [Real.norm_of_nonneg (mul_nonneg w.mass_pos.le (sq_nonneg _))]
    gcongr
    · exact w.mass_pos.le
    · exact h _

omit [IsGalois ℚ K] in
lemma energy_zero : energy K (fun _ => 0) = 0 := by simp [energy]

end OAI.NumberTheory.RankCircuits.DES
