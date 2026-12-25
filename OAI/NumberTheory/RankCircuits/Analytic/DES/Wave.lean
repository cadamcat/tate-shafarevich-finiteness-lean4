-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Modulus
public import OAI.NumberTheory.RankCircuits.Analytic.DES.Scale

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Zeta
open Complex (ofReal)

variable (K : Type) [Field K] [NumberField K]

/-- Spectrum reflection. -/
def reflect : Spectrum K ≃ Spectrum K :=
  Equiv.sigmaCongr (Equiv.subLeft 1) fun z => finCongr (by
    have h := analyticOrderAt_comp_of_deriv_ne_zero (f := normxi K) (g := fun x => 1-x)
      (z₀ := z) (by fun_prop) (by simp)
    rw [show normxi K ∘ (fun x => 1-x) = normxi K by ext1; simp [normxi, xi_symm]] at h
    exact congrArg ENat.toNat h)

lemma reflect_z (w) : (reflect K w).z = 1-w.z := rfl

/-- Complex weight of a zero. -/
def coin (z : ℂ) := (z * (1-z))⁻¹

lemma norm_coin {K : Type} [Field K] [NumberField K] (w : Spectrum K) :
    ‖coin w.z‖ = w.mass := by rw [coin, norm_inv, norm_mul, Spectrum.mass, one_div]

def ph (x : ℝ) (z : ℂ) := Complex.exp (log x * z)

lemma norm_ph (x : ℝ) (z : ℂ) : ‖ph x z‖ = exp (log x * z.re) := by
  rw [ph,Complex.norm_exp,Complex.re_ofReal_mul]

lemma norm_ph_bound {x : ℝ} (hx : 0 < x) {z : ℂ} (hp : 0 < z.re) (hq : z.re < 1) :
    ‖ph x z‖ ≤ max 1 x := by
  rw [norm_ph]
  rcases le_total (log x) 0 with l | l
  · exact (exp_le_one_iff.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                   have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (log x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (log x)) q3
                                   have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log x) 1 Cash.Proof.eps))
                                   have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q4 q5
                                   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                   have q8 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre z.re 1 Cash.Proof.eps))
                                   have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 z.re) q7 q8
                                   have q10 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 hp
                                   have q11 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre z.re 1 Cash.Proof.eps)
                                   have q12 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (log x) _ _ _ 1 q11) rfl
                                   have q13 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 l) q10 q12
                                   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (log x) _ _ _ 1 q11) rfl
                                   have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (log x)) (@Cash.Proof.normAtom ℝ q2 z.re) q14
                                   have q16 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log x) 1 (Cash.Proof.pre z.re 1 Cash.Proof.eps)))
                                   have q19 := fun (q1 : ¬log x * z.re ≤ 0) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q15 q7 q16) (Cash.Proof.negLE _ _ _ q1) :);
                                     have q18 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q13 q17 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) :); (Cash.Proof.hfalse q18 :)
                                   exact Classical.byContradiction q19))).trans (le_max_left ..)
  · have h := exp_le_exp.mpr (show log x * z.re ≤ log x by (set_option backward.isDefEq.respectTransparency false in
                                                            let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                            have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                            have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log x) 1 Cash.Proof.eps))
                                                            have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (log x)) q3 q4
                                                            have q6 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre z.re 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 z.re) q6
                                                            have q8 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre z.re 1 Cash.Proof.eps))
                                                            have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q7 q8
                                                            have q10 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 hq
                                                            have q11 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (log x) 1 Cash.Proof.eps)
                                                            have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                                                            have q13 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre z.re 1 Cash.Proof.eps)
                                                            have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (log x) _ _ _ 1 q13) rfl
                                                            have q15 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log x) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log x) 1
                                                              (Cash.Proof.pre z.re 1 Cash.Proof.eps)))
                                                            have q16 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 l) q10 (Cash.Proof.mulR _ _ _ _ _ _ q12 q14 q15)
                                                            have q17 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (log x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (log x)) q17
                                                            have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (log x) _ _ _ 1 q13) rfl
                                                            have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (log x)) (@Cash.Proof.normAtom ℝ q2 z.re) q19
                                                            have q21 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log x) 1 (Cash.Proof.pre z.re 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                              (log x) 1 Cash.Proof.eps))
                                                            have q24 := fun (q1 : ¬log x * z.re ≤ log x) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q20 q18 q21) (Cash.Proof.negLE _ _ _ q1) :);
                                                              have q23 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q16 q22 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q17 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :);
                                                              (Cash.Proof.hfalse q23 :)
                                                            exact Classical.byContradiction q24))
    rw [exp_log hx] at h
    exact h.trans (le_max_right ..)

def ray (x y : ℝ) (z : ℂ) :=
  coin z * (ph x z * ph y (1-z) - (x+y)/2)

/-- Symmetric wave kernel. -/
def lens (x y : ℝ) := ∑' w : Spectrum K, ray x y w.z

lemma ray_symm (x y : ℝ) (z : ℂ) :
    ray y x (1-z) = ray x y z := by
  rw [ray, coin, sub_sub_cancel, mul_comm (1-z), add_comm (y:ℂ), mul_comm (ph y _)]
  rfl

lemma lens_symm (x y : ℝ) : lens K x y = lens K y x := by
  symm
  unfold lens
  rw [← (reflect K).tsum_eq]
  simp_rw [reflect_z, ray_symm]

lemma ph_pow {x : ℝ} (hx : 0 < x) (z : ℂ) : (x:ℂ)^z = ph x z :=
  (congrArg (fun r : ℝ => (r:ℂ)^z) (exp_log hx).symm).trans (phase_eq ..)

lemma ratio_prod {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
    x * ph (y/x) (1-z) = ph x z * ph y (1-z) := by
  unfold ph
  rw [log_div hy.ne' hx.ne', Complex.ofReal_sub]
  nth_rw 1 [show (x:ℂ) = Complex.exp (log x) by rw [← Complex.ofReal_exp, exp_log hx]]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

variable [IsGalois ℚ K] {x y : ℝ}

lemma lens_sum (hx : 0 < x) (hy : 0 < y) :
    HasSum (fun w : Spectrum K => ray x y w.z) (lens K x y) := by
  apply Summable.hasSum
  set c := ‖((x:ℂ)+y)/2‖
  refine ((summable_mass K).mul_right (max 1 x * max 1 y + c)).of_norm_bounded ?_
  intro w
  rw [ray,norm_mul,norm_coin]
  apply mul_le_mul_of_nonneg_left _ w.mass_pos.le
  apply (norm_sub_le ..).trans
  rw [norm_mul]
  have hy' := (reflect K w).strip
  rw [reflect_z] at hy'
  gcongr
  · exact norm_ph_bound hx w.strip.1 w.strip.2
  · exact norm_ph_bound hy hy'.1 hy'.2

lemma lens_wave (hy : 0 < y) (le : y ≤ x) :
    lens K x y = x * waves K (y/x) := by
  have hx := hy.trans_le le
  have p := div_pos hy hx
  have h := ((lens_sum K hx hy).add (lens_sum K hy hx)).div_const (2:ℂ)
  rw [← lens_symm K x y, add_self_div_two] at h
  refine h.unique (((waves_sum K ⟨p.le,(div_le_one hx).mpr le⟩).mul_left (x:ℂ)).congr_fun ?_)
  intro w
  have h' := ratio_prod hx hy (1-w.z)
  rw [sub_sub_cancel] at h'
  rw [ray, ray, coin, mul_comm (ph y w.z), ← h', ← ratio_prod hx hy,
    Spectrum.signal, ph_pow p, ph_pow p]
  rw [← mul_div_assoc (x:ℂ), mul_sub (x:ℂ), show (x:ℂ) * ofReal (y/x) = y by
    exact_mod_cast mul_div_cancel₀ _ hx.ne']
  rw [mul_assoc (2:ℂ), ← div_div]
  ring


def glass (x y : ℝ) := (lens K x y).re

omit [IsGalois ℚ K] in
lemma glass_symm (x y : ℝ) : glass K x y = glass K y x := congrArg _ (lens_symm K x y)

lemma lens_explicit (hy : 0 < y) (le : y ≤ x) :
    lens K x y = ofReal (
      (x-y)*(log y-log x+offsetTerm K) +
        d K / 2 * x * arch (k K) (y/x) + x*ramps K (y/x)) := by
  have hx := hy.trans_le le
  rw [lens_wave K hy le, explicit K ⟨div_pos hy hx,(div_le_one hx).mpr le⟩,
    log_div hy.ne' hx.ne', ← Complex.ofReal_mul]
  congr 1
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   let q2 := y / x
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := arch (k K) q2
   let q5 := ramps K q2
   let q6 := x * ((1 - q2) * (log y - log x) + offsetTerm K * (1 - q2) + d K / 2 * q4 + q5)
   let q7 := (x - y) * (log y - log x + offsetTerm K) + d K / 2 * x * arch (k K) (y / x) + x * ramps K (y / x)
   let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q10 := Cash.Proof.pre (log x) 1 Cash.Proof.eps
   have q11 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 (log x)) q11
   let q13 := Cash.Proof.pre (log y) 1 Cash.Proof.eps
   let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (log y)) q12 (@Cash.Proof.aj ℝ q9 q14 q15)
   let q17 := Cash.Proof.node q14 q15
   let q18 := Cash.Proof.pre (offsetTerm K) 1 Cash.Proof.eps
   let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
   have q20 := Cash.Proof.normAdd _ _ _ _ _ q16 (@Cash.Proof.normAtom ℝ q9 (offsetTerm K)) (@Cash.Proof.ajs ℝ q9 q17 q19)
   have q21 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q18)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q21 rfl
   have q23 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q13)
   have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q23 rfl
   have q25 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q10)
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q25 rfl
   have q27 := Cash.Proof.mulR _ _ _ _ _ _ q24 q26 (@Cash.Proof.ajs ℝ _ _ _)
   have q28 := Cash.Proof.mulR _ _ _ _ _ _ q22 q27 (@Cash.Proof.aj ℝ _ _ _)
   have q29 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q18)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
   have q31 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q13)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
   have q33 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q10)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q33 rfl
   have q35 := Cash.Proof.mulR _ _ _ _ _ _ q32 q34 (@Cash.Proof.aj ℝ _ _ _)
   have q36 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 q18)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 q13)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 q10)))
   have q37 := Cash.Proof.mulL _ _ _ _ _ _ q28 (Cash.Proof.mulR _ _ _ _ _ _ q30 q35 q36) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q38 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ x y _ _ _ (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.normNeg ℝ _ y _ _ (@Cash.Proof.normAtom ℝ _ y) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q20 q37
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
   have q40 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q9 2) q39
   have q41 := @Cash.Proof.epsR ℝ q9 (Cash.Proof.pre (d K) 1 Cash.Proof.eps)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q41 rfl
   have q43 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (d K)) q40 q42
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preR x _ _ _ 1 q41) rfl
   have q45 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q9 (d K) 2) q43) (@Cash.Proof.normAtom ℝ q9 x) q44
   have q46 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre q4 1 Cash.Proof.eps)
   have q47 := Cash.Proof.preL x _ _ _ 1 (Cash.Proof.preL (d K) _ _ _ 1 q46)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q47 (@Eq.refl Bool true)
   have q49 := Cash.Proof.normMul _ _ _ _ _ q45 (@Cash.Proof.normAtom ℝ q9 q4) q48
   have q50 := Cash.Proof.normAdd _ _ _ _ _ q38 q49 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q51 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre q5 1 Cash.Proof.eps)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL x _ _ _ 1 q51) rfl
   have q53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 x) (@Cash.Proof.normAtom ℝ q9 q5) q52
   have q54 := Cash.Proof.normAdd _ _ _ _ _ q50 q53 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   let q55 := Cash.Proof.pre x⁻¹ 1 Cash.Proof.eps
   have q56 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q55)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
   have q58 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 y) (@Cash.Proof.normAtom ℝ q9 (x⁻¹)) q57
   have q59 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre y 1 q55) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q9 y x) q58) q59
   have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q9) q60 (@Cash.Proof.aj ℝ _ _ _)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q13) rfl
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q9 q10) rfl
   have q64 := Cash.Proof.mulR _ _ _ _ _ _ q62 q63 (@Cash.Proof.aj ℝ q9 q14 q15)
   have q65 := Cash.Proof.preL (x⁻¹) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q13)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL y _ _ _ 1 q65) rfl
   have q67 := Cash.Proof.preL (x⁻¹) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q10)
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL y _ _ _ 1 q67) rfl
   let q69 := Cash.Proof.pre y 1 (Cash.Proof.pre x⁻¹ 1 q13)
   let q70 := Cash.Proof.leaf ⟨0, 1, 0⟩ q69
   let q71 := Cash.Proof.pre y 1 (Cash.Proof.pre x⁻¹ 1 q10)
   let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q71
   have q73 := Cash.Proof.mulR _ _ _ _ _ _ q66 q68 (@Cash.Proof.aj ℝ q9 q70 q72)
   let q74 := Cash.Proof.node q70 q72
   have q75 := Cash.Proof.mulL _ _ _ _ _ _ q64 q73 (@Cash.Proof.ajs ℝ q9 q17 q74)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q18) rfl
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preR ℝ _ y q18 q55 _ 1 (@Cash.Proof.preR ℝ _ _ q18 _ q18 1 (@Cash.Proof.epsR ℝ q9 q18))) rfl
   let q78 := Cash.Proof.pre y 1 (Cash.Proof.pre x⁻¹ 1 q18)
   let q79 := Cash.Proof.leaf ⟨0, 1, 0⟩ q78
   have q80 := Cash.Proof.mulR _ _ _ _ _ _ q76 q77 (@Cash.Proof.ajs ℝ q9 q19 q79)
   have q81 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (offsetTerm K)) q61 q80
   have q82 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q61 q16 q75) q81 (@Cash.Proof.ajs ℝ _ _ _)
   have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL (d K) _ _ _ 1 q46) rfl
   have q84 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q9 (d K) 2) q43) (@Cash.Proof.normAtom ℝ q9 q4) q83
   let q85 := Cash.Proof.pre (d K) 1 (Cash.Proof.pre q4 1 Cash.Proof.eps)
   let q86 := Cash.Proof.leaf ⟨1, 0, 1⟩ q85
   let q87 := Cash.Proof.node q86 q79
   have q88 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q79 q86) (@Cash.Proof.aj ℝ q9 q87 q19)
   let q89 := Cash.Proof.node q74 q17
   have q90 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q87 q19) q89
   have q91 := Cash.Proof.normAdd _ _ _ _ _ q82 q84 (Cash.Proof.left0 _ _ _ _ _ q88 q90)
   have q92 := Cash.Proof.normAdd _ _ _ _ _ q91 (@Cash.Proof.normAtom ℝ q9 q5) (@Cash.Proof.left1 ℝ _ _ q89 _ _ _ (@Cash.Proof.left0 ℝ _ q74 q17 _ _ _ (@Cash.Proof.aj ℝ _ q74 _) (@Cash.Proof.aj ℝ _ _ q17)) (@Cash.Proof.aj ℝ _ _ _))
   have q93 := @Cash.Proof.preL ℝ _ x Cash.Proof.eps q85 q85 1 (@Cash.Proof.epsL ℝ q9 q85)
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q93 (@Eq.refl Bool true)
   have q95 := @Cash.Proof.preL ℝ _ x Cash.Proof.eps q78 q78 1 (@Cash.Proof.epsL ℝ q9 q78)
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q95 (@Eq.refl Bool true)
   let q97 := Cash.Proof.pre x 1 q85
   let q98 := Cash.Proof.leaf ⟨1, 0, 1⟩ q97
   let q99 := Cash.Proof.pre x 1 q78
   let q100 := Cash.Proof.leaf ⟨0, 1, 0⟩ q99
   have q101 := Cash.Proof.mulR _ _ _ _ _ _ q94 q96 (@Cash.Proof.ajs ℝ q9 q98 q100)
   have q102 := Cash.Proof.mulR _ _ _ _ _ _ q101 q30 (@Cash.Proof.ajs ℝ _ _ _)
   have q103 := @Cash.Proof.preL ℝ _ x Cash.Proof.eps q69 q69 1 (@Cash.Proof.epsL ℝ q9 q69)
   have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q103 (@Eq.refl Bool true)
   have q105 := @Cash.Proof.preL ℝ _ x Cash.Proof.eps q71 q71 1 (@Cash.Proof.epsL ℝ q9 q71)
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 (@Eq.refl Bool true)
   let q107 := Cash.Proof.pre x 1 q69
   let q108 := Cash.Proof.leaf ⟨0, 1, 0⟩ q107
   let q109 := Cash.Proof.pre x 1 q71
   let q110 := Cash.Proof.leaf ⟨1, 0, 0⟩ q109
   have q111 := Cash.Proof.mulR _ _ _ _ _ _ q104 q106 (@Cash.Proof.ajs ℝ q9 q108 q110)
   have q112 := Cash.Proof.mulR _ _ _ _ _ _ q111 q52 (@Cash.Proof.aj ℝ _ _ _)
   have q113 := Cash.Proof.mulR _ _ _ _ _ _ q112 q35 (@Cash.Proof.aj ℝ _ _ _)
   have q114 := Cash.Proof.mulR _ _ _ _ _ _ q102 q113 (@Cash.Proof.ajs ℝ _ _ _)
   have q115 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 x) q92 q114
   have q116 := @Cash.Proof.cLeaf ℝ q9 q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q117 := @Cash.Proof.cLeaf ℝ q9 q107 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q118 := Cash.Proof.both _ _ _ _ _ _ _ q116 q117 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q119 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre x 1 (Cash.Proof.pre q5 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q120 := Cash.Proof.both _ _ _ _ _ _ _ q118 q119 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q121 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre x 1 q13) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q122 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre x 1 q10) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q123 := Cash.Proof.both _ _ _ _ _ _ _ q121 q122 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q124 := Cash.Proof.both _ _ _ _ _ _ _ q120 q123 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q125 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre x 1 q18) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q126 := @Cash.Proof.cLeaf ℝ q9 q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q127 := @Cash.Proof.cLeaf ℝ q9 q97 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   let q128 := Cash.Proof.leaf ⟨1, 0, 0⟩ q99
   let q129 := Cash.Proof.leaf ⟨0, 1, 1⟩ q97
   have q130 := @Cash.Proof.both ℝ _ q100 q98 q128 q129 Cash.Proof.z Cash.Proof.z Cash.Proof.z q126 q127 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q131 := Cash.Proof.both _ _ _ _ _ _ _ q125 q130 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q132 := Cash.Proof.both _ _ _ _ _ _ _ q124 q131 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   let q133 := Cash.Proof.pre y 1 q18
   let q134 := Cash.Proof.leaf ⟨0, 1, 0⟩ q133
   let q135 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q109) (Cash.Proof.leaf ⟨1, 0, 0⟩ q107)
   let q136 := Cash.Proof.node q135 q134
   have q137 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q134 q135) q119 (@Cash.Proof.azr ℝ q9 q136)
   have q138 := Cash.Proof.both _ _ _ _ _ _ _ q137 q123 (@Cash.Proof.azr ℝ q9 q136)
   have q139 := @Cash.Proof.right1 ℝ _ q128 q129 q98 Cash.Proof.z q128 q127 (@Cash.Proof.azr ℝ q9 q128)
   let q140 := Cash.Proof.pre y 1 q10
   let q141 := Cash.Proof.leaf ⟨1, 0, 0⟩ q140
   let q142 := Cash.Proof.pre y 1 q13
   let q143 := Cash.Proof.leaf ⟨0, 1, 0⟩ q142
   let q144 := Cash.Proof.node q141 q143
   have q145 := Cash.Proof.left0 _ _ _ _ _ q125 (@Cash.Proof.azl ℝ q9 q144)
   have q146 := Cash.Proof.both _ _ _ _ _ _ _ q145 q139 (@Cash.Proof.aj ℝ q9 q144 q128)
   let q147 := Cash.Proof.node q144 q128
   have q148 := Cash.Proof.both _ _ _ _ _ _ _ q138 q146 (@Cash.Proof.aj ℝ q9 q136 q147)
   have q149 := Cash.Proof.normSub _ _ _ _ _ q54 (Cash.Proof.normNeg _ _ _ q115 q132) q148
   have q150 := fun (q8 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q7) => Cash.Proof.certify _ _ _ _ q149 q8
   have q152 := @Cash.Proof.cLeaf ℝ q9 q140 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q153 := @Cash.Proof.cLeaf ℝ q9 q142 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q154 := Cash.Proof.both _ _ _ _ _ _ _ q152 q153 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q155 := Cash.Proof.both _ _ _ _ _ _ _ q125 q154 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q156 := Cash.Proof.both _ _ _ _ _ _ _ q155 q127 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q157 := @Cash.Proof.cLeaf ℝ q9 q133 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q158 := Cash.Proof.both _ _ _ _ _ _ _ q157 q119 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q159 := Cash.Proof.both _ _ _ _ _ _ _ q158 q123 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q160 := Cash.Proof.both _ _ _ _ _ _ _ q159 q156 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   let q161 := Cash.Proof.node q110 q108
   let q162 := Cash.Proof.leaf ⟨1, 0, 0⟩ q133
   let q163 := Cash.Proof.node q161 q162
   have q164 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q161 q162) q119 (@Cash.Proof.azr ℝ q9 q163)
   have q165 := Cash.Proof.both _ _ _ _ _ _ _ q164 q123 (@Cash.Proof.azr ℝ q9 q163)
   have q166 := @Cash.Proof.left1 ℝ _ q100 q98 q129 Cash.Proof.z q100 q127 (@Cash.Proof.azr ℝ q9 q100)
   let q167 := Cash.Proof.leaf ⟨0, 1, 0⟩ q140
   let q168 := Cash.Proof.leaf ⟨1, 0, 0⟩ q142
   let q169 := Cash.Proof.node q167 q168
   have q170 := Cash.Proof.right0 _ _ _ _ _ q125 (@Cash.Proof.azl ℝ q9 q169)
   have q171 := Cash.Proof.both _ _ _ _ _ _ _ q170 q166 (@Cash.Proof.aj ℝ q9 q169 q100)
   let q172 := Cash.Proof.node q169 q100
   have q173 := Cash.Proof.both _ _ _ _ _ _ _ q165 q171 (@Cash.Proof.aj ℝ q9 q163 q172)
   have q174 := Cash.Proof.normSub _ _ _ _ _ q115 (Cash.Proof.normNeg _ _ _ q54 q160) q173
   have q175 := fun (q151 : Cash.Proof.cmp Cash.Proof.Kind.gt q7 q6) => Cash.Proof.certify _ _ _ _ q174 q151
   have q178 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q9) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   let q179 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   have q180 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (x⁻¹)) q178 (@Cash.Proof.azr ℝ q9 q179)
   have q182 := fun (q177 : 0 < x⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q180 q177
   have q184 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q185 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 x) q184
   let q186 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)
   have q187 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q9) q185 (@Cash.Proof.azl ℝ q9 q186)
   have q189 := fun (q183 : x ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q187 q183
   have q190 := And.right (And.right (@Cash.Rules.inv_rule ℝ q9 x))
   have q192 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q9) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q193 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
   have q194 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 x) q192 q193
   have q195 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q194 hx
   have q196 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q198 := fun (q191 : Cash.Proof.Holds Cash.Proof.Kind.ge q186) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q191 q195 q196)
   have q199 := Or.resolve_right (Or.imp q182 q189 (And.left q190)) q198
   have q200 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preR ℝ _ x q55 q71 _ 1 (@Cash.Proof.preR ℝ _ y q55 _ _ 1 (@Cash.Proof.preB ℝ _ _ _ q10 q10 1 1 (@Cash.Proof.epsL ℝ q9 q10)))) rfl
   have q201 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ x q55 q69 _ 1 (@Cash.Proof.preR ℝ _ y q55 _ _ 1 (@Cash.Proof.preB ℝ _ _ _ q13 q13 1 1 (@Cash.Proof.epsL ℝ q9 q13)))) rfl
   have q202 := Cash.Proof.mulR _ _ _ _ _ _ q200 q201 (@Cash.Proof.ajs ℝ _ _ _)
   have q203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preR ℝ _ y q55 q18 _ 1 (@Cash.Proof.preL ℝ _ _ _ q18 q18 1 (@Cash.Proof.epsL ℝ q9 q18))) rfl
   let q204 := Cash.Proof.pre x 1 (Cash.Proof.pre y 1 (Cash.Proof.pre x⁻¹ 2 q13))
   let q205 := Cash.Proof.leaf ⟨1, 0, 0⟩ q204
   let q206 := Cash.Proof.pre x 1 (Cash.Proof.pre y 1 (Cash.Proof.pre x⁻¹ 2 q10))
   let q207 := Cash.Proof.leaf ⟨0, 1, 0⟩ q206
   let q208 := Cash.Proof.node q205 q207
   have q209 := Cash.Proof.mulR _ _ _ _ _ _ q202 q203 (@Cash.Proof.ajs ℝ q9 q208 q79)
   have q210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR y _ _ _ 1 q67) rfl
   have q211 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR y _ _ _ 1 q65) rfl
   have q212 := @Cash.Proof.mulR ℝ _ q141 q143 q179 q72 q70 q74 q210 q211 (@Cash.Proof.ajs ℝ q9 q72 q70)
   have q213 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ x q55 q78 _ 1 (@Cash.Proof.preR ℝ _ y q55 _ _ 1 (@Cash.Proof.preB ℝ _ _ _ q18 q18 1 1 (@Cash.Proof.epsL ℝ q9 q18)))) rfl
   let q214 := Cash.Proof.pre x 1 (Cash.Proof.pre y 1 (Cash.Proof.pre x⁻¹ 2 q18))
   let q215 := Cash.Proof.leaf ⟨1, 0, 0⟩ q214
   have q216 := Cash.Proof.mulR _ _ _ _ _ _ q212 q213 (@Cash.Proof.aj ℝ q9 q74 q215)
   have q217 := Cash.Proof.mulR _ _ _ _ _ _ q209 q216 (@Cash.Proof.aj ℝ _ _ _)
   have q220 := fun (q218 : x = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q187 q218
   have q222 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre x 1 q55) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q223 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q55)
   have q224 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q223 rfl
   have q225 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 x) (@Cash.Proof.normAtom ℝ q9 (x⁻¹)) q224
   have q226 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q9) (Cash.Proof.normNeg _ _ _ q225 q222) (@Cash.Proof.aj ℝ _ _ _)
   have q228 := fun (q221 : x * x⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q226 q221
   have q231 := fun (q229 : Cash.Proof.Holds Cash.Proof.Kind.eq q186) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q229 q195 q196)
   have q232 := Or.resolve_left (Or.imp q220 q228 (And.right (And.right q190))) q231
   have q233 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ x q55 q78 _ 1 (@Cash.Proof.preR ℝ _ y q55 _ _ 1 (@Cash.Proof.preB ℝ _ _ _ q18 q18 1 1 (@Cash.Proof.epsL ℝ q9 q18)))) rfl
   have q234 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ x q55 q18 _ 1 (@Cash.Proof.preL ℝ _ _ _ q18 q18 1 (@Cash.Proof.epsL ℝ q9 q18))) rfl
   let q235 := Cash.Proof.leaf ⟨0, 1, 0⟩ q214
   let q236 := Cash.Proof.pre x 1 (Cash.Proof.pre x⁻¹ 1 q18)
   let q237 := Cash.Proof.leaf ⟨1, 0, 0⟩ q236
   have q238 := Cash.Proof.mulR _ _ _ _ _ _ q233 q234 (@Cash.Proof.ajs ℝ q9 q235 q237)
   have q239 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q78) rfl
   have q240 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q9 q18) rfl
   let q241 := Cash.Proof.leaf ⟨1, 0, 0⟩ q78
   let q242 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
   have q243 := Cash.Proof.mulR _ _ _ _ _ _ q239 q240 (@Cash.Proof.aj ℝ q9 q241 q242)
   have q244 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q241 q242) (Cash.Proof.node q237 q235)
   have q245 := Cash.Proof.heqMul _ _ _ q232 (Cash.Proof.mulL _ _ _ _ _ _ q243 q238 q244)
   have q246 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q18) rfl
   have q247 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ x q55 q18 _ 1 (@Cash.Proof.preL ℝ _ _ _ q18 q18 1 (@Cash.Proof.epsL ℝ q9 q18))) rfl
   let q248 := Cash.Proof.leaf ⟨0, 1, 0⟩ q236
   have q249 := Cash.Proof.mulL _ _ _ _ _ _ q246 q247 (@Cash.Proof.aj ℝ q9 q19 q248)
   have q250 := Cash.Proof.hadd _ _ _ _ _ q245 (Cash.Proof.heqMul _ _ _ q232 q249) (@Cash.Proof.both ℝ _ _ _ q19 q248 q241 q235 _ (@Cash.Proof.left1 ℝ _ q241 q242 q19 _ q241 (@Cash.Proof.cLeaf ℝ _ q18 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azr ℝ _ q241)) (@Cash.Proof.left0 ℝ _ q237 q235 q248 _ q235 (@Cash.Proof.cLeaf ℝ _ q236 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q235)) (@Cash.Proof.aj ℝ _ q241 q235))
   have q251 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ x q55 q69 _ 1 (@Cash.Proof.preR ℝ _ y q55 _ _ 1 (@Cash.Proof.preB ℝ _ _ _ q13 q13 1 1 (@Cash.Proof.epsL ℝ q9 q13)))) rfl
   have q252 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ x q55 q71 _ 1 (@Cash.Proof.preR ℝ _ y q55 _ _ 1 (@Cash.Proof.preB ℝ _ _ _ q10 q10 1 1 (@Cash.Proof.epsL ℝ q9 q10)))) rfl
   have q253 := Cash.Proof.mulR _ _ _ _ _ _ q251 q252 (@Cash.Proof.aj ℝ _ _ _)
   have q254 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL x _ _ _ 1 q65) rfl
   have q255 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL x _ _ _ 1 q67) rfl
   let q256 := Cash.Proof.pre x 1 (Cash.Proof.pre x⁻¹ 1 q13)
   let q257 := Cash.Proof.leaf ⟨1, 0, 0⟩ q256
   let q258 := Cash.Proof.pre x 1 (Cash.Proof.pre x⁻¹ 1 q10)
   let q259 := Cash.Proof.leaf ⟨0, 1, 0⟩ q258
   have q260 := Cash.Proof.mulR _ _ _ _ _ _ q254 q255 (@Cash.Proof.aj ℝ q9 q257 q259)
   let q261 := Cash.Proof.leaf ⟨0, 1, 0⟩ q204
   let q262 := Cash.Proof.leaf ⟨1, 0, 0⟩ q206
   let q263 := Cash.Proof.node q261 q262
   let q264 := Cash.Proof.node q257 q259
   have q265 := Cash.Proof.mulR _ _ _ _ _ _ q253 q260 (@Cash.Proof.aj ℝ q9 q263 q264)
   have q266 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q69) rfl
   have q267 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q9 q71) rfl
   let q268 := Cash.Proof.leaf ⟨1, 0, 0⟩ q69
   let q269 := Cash.Proof.leaf ⟨0, 1, 0⟩ q71
   have q270 := Cash.Proof.mulR _ _ _ _ _ _ q266 q267 (@Cash.Proof.aj ℝ q9 q268 q269)
   have q271 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q9 q13) rfl
   have q272 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q10) rfl
   let q273 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   have q274 := @Cash.Proof.aj ℝ q9 q273 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
   let q275 := Cash.Proof.node q268 q269
   let q276 := Cash.Proof.node q273 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
   have q277 := Cash.Proof.mulR _ _ _ _ _ _ q270 (Cash.Proof.mulR _ _ _ _ _ _ q271 q272 q274) (@Cash.Proof.aj ℝ q9 q275 q276)
   let q278 := Cash.Proof.node q275 q276
   let q279 := Cash.Proof.node q263 q264
   have q280 := Cash.Proof.mulL _ _ _ _ _ _ q277 q265 (@Cash.Proof.ajs ℝ q9 q278 q279)
   have q281 := Cash.Proof.heqMul _ _ _ q232 (@Cash.Proof.mulL ℝ _ _ _ _ _ q259 _ q272 q255 (@Cash.Proof.ajs ℝ _ _ q259))
   have q282 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q258) (@Eq.refl Bool true)
   have q283 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q10) rfl
   let q284 := Cash.Proof.leaf ⟨1, 0, 0⟩ q258
   have q285 := Cash.Proof.mulL _ _ _ _ _ _ q282 q283 (@Cash.Proof.aj ℝ q9 q284 q15)
   have q286 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL x _ _ _ 1 q65) rfl
   let q287 := Cash.Proof.leaf ⟨0, 1, 0⟩ q256
   have q288 := Cash.Proof.mulL _ _ _ _ _ _ q62 q286 (@Cash.Proof.ajs ℝ q9 q14 q287)
   let q289 := Cash.Proof.node q287 q284
   have q290 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q287 q284) (@Cash.Proof.aj ℝ q9 q14 q15) (@Cash.Proof.aj ℝ q9 q289 q17)
   have q291 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q232 q288) (Cash.Proof.heqMul _ _ _ q281 q285) q290
   have q292 := @Cash.Proof.cLeaf ℝ q9 q256 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q293 := @Cash.Proof.cLeaf ℝ q9 q258 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q294 := @Cash.Proof.both ℝ _ q257 q259 q287 q284 Cash.Proof.z Cash.Proof.z Cash.Proof.z q292 q293 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q295 := @Cash.Proof.left1 ℝ _ q263 q264 q289 Cash.Proof.z q263 q294 (@Cash.Proof.azr ℝ q9 q263)
   have q296 := @Cash.Proof.cLeaf ℝ q9 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q297 := Cash.Proof.both _ _ _ _ _ _ _ q296 q11 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q298 := @Cash.Proof.left1 ℝ _ q275 q276 q17 Cash.Proof.z q275 q297 (@Cash.Proof.azr ℝ q9 q275)
   have q299 := @Cash.Proof.both ℝ _ q279 q278 q289 q17 q263 q275 (Cash.Proof.node q263 q275) q295 q298 (@Cash.Proof.aj ℝ q9 q263 q275)
   have q300 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q232 q280) q291 q299
   have q301 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q250 q300 (@Cash.Proof.both ℝ _ q241 q235 q263 q275 _ _ _ (@Cash.Proof.aj ℝ _ q241 q263) (@Cash.Proof.ajs ℝ _ q235 q275) (@Cash.Proof.aj ℝ _ _ _))
   have q302 := @Cash.Proof.cLeaf ℝ q9 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q303 := @Cash.Proof.cLeaf ℝ q9 q204 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q304 := @Cash.Proof.cLeaf ℝ q9 q206 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q305 := @Cash.Proof.both ℝ _ q205 q207 q261 q262 Cash.Proof.z Cash.Proof.z Cash.Proof.z q303 q304 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q306 := @Cash.Proof.both ℝ _ q79 q208 q241 q263 Cash.Proof.z Cash.Proof.z Cash.Proof.z q302 q305 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q307 := @Cash.Proof.cLeaf ℝ q9 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q308 := @Cash.Proof.cLeaf ℝ q9 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q309 := @Cash.Proof.both ℝ _ q70 q72 q268 q269 Cash.Proof.z Cash.Proof.z Cash.Proof.z q307 q308 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q310 := @Cash.Proof.cLeaf ℝ q9 q214 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q311 := @Cash.Proof.both ℝ _ q74 q215 q275 q235 Cash.Proof.z Cash.Proof.z Cash.Proof.z q309 q310 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   let q312 := Cash.Proof.node q79 q208
   let q313 := Cash.Proof.node q74 q215
   let q314 := Cash.Proof.node q241 q263
   let q315 := Cash.Proof.node q275 q235
   have q316 := @Cash.Proof.both ℝ _ q312 q313 q314 q315 Cash.Proof.z Cash.Proof.z Cash.Proof.z q306 q311 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q318 := fun (q176 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q136 q147)) => have q317 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ q199 q176 q217) q301 q316 :);
     (Cash.Proof.hfalse q317 :)
   have q320 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ x q55 q71 _ 1 (@Cash.Proof.preR ℝ _ y q55 _ _ 1 (@Cash.Proof.preB ℝ _ _ _ q10 q10 1 1 (@Cash.Proof.epsL ℝ q9 q10)))) rfl
   have q321 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preR ℝ _ x q55 q69 _ 1 (@Cash.Proof.preR ℝ _ y q55 _ _ 1 (@Cash.Proof.preB ℝ _ _ _ q13 q13 1 1 (@Cash.Proof.epsL ℝ q9 q13)))) rfl
   have q322 := Cash.Proof.mulR _ _ _ _ _ _ q320 q321 (@Cash.Proof.ajs ℝ q9 q262 q261)
   have q323 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ y q55 q18 _ 1 (@Cash.Proof.preL ℝ _ _ _ q18 q18 1 (@Cash.Proof.epsL ℝ q9 q18))) rfl
   have q324 := @Cash.Proof.mulR ℝ _ q161 q162 q179 q263 q241 q314 q322 q323 (@Cash.Proof.ajs ℝ q9 q263 q241)
   have q325 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR y _ _ _ 1 q67) rfl
   have q326 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR y _ _ _ 1 q65) rfl
   have q327 := @Cash.Proof.mulR ℝ _ q167 q168 q179 q269 q268 q275 q325 q326 (@Cash.Proof.ajs ℝ q9 q269 q268)
   have q328 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preR ℝ _ x q55 q78 _ 1 (@Cash.Proof.preR ℝ _ y q55 _ _ 1 (@Cash.Proof.preB ℝ _ _ _ q18 q18 1 1 (@Cash.Proof.epsL ℝ q9 q18)))) rfl
   have q329 := @Cash.Proof.mulR ℝ _ q169 q100 q179 q275 q235 q315 q327 q328 (@Cash.Proof.aj ℝ q9 q275 q235)
   have q330 := Cash.Proof.mulR _ _ _ _ _ _ q324 q329 (@Cash.Proof.aj ℝ q9 q314 q315)
   have q331 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q78) (@Eq.refl Bool true)
   have q332 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q18) rfl
   let q333 := Cash.Proof.node q79 q19
   have q334 := @Cash.Proof.mulL ℝ _ q241 q242 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q79 q19 q333 q331 q332 (@Cash.Proof.aj ℝ q9 q79 q19)
   have q335 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q236) (@Eq.refl Bool true)
   have q336 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q214) (@Eq.refl Bool true)
   let q337 := Cash.Proof.node q248 q215
   have q338 := @Cash.Proof.mulL ℝ _ q237 q235 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q248 q215 q337 q335 q336 (@Cash.Proof.aj ℝ q9 q248 q215)
   have q339 := Cash.Proof.mulL _ _ _ _ _ _ q334 q338 (@Cash.Proof.aj ℝ q9 q333 q337)
   have q340 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q18) rfl
   have q341 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q236) rfl
   have q342 := @Cash.Proof.mulL ℝ _ q19 q248 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q242 q237 (Cash.Proof.node q242 q237) q340 q341 (@Cash.Proof.aj ℝ q9 q242 q237)
   have q343 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q232 q249) q342
   have q344 := @Cash.Proof.cLeaf ℝ q9 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q345 := @Cash.Proof.left1 ℝ _ q79 q19 q242 Cash.Proof.z q79 q344 (@Cash.Proof.azr ℝ q9 q79)
   have q346 := @Cash.Proof.cLeaf ℝ q9 q236 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q347 := @Cash.Proof.left0 ℝ _ q248 q215 q237 Cash.Proof.z q215 q346 (@Cash.Proof.azl ℝ q9 q215)
   have q348 := @Cash.Proof.both ℝ _ q333 q337 q242 q237 q79 q215 (Cash.Proof.node q79 q215) q345 q347 (@Cash.Proof.aj ℝ q9 q79 q215)
   have q349 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q245 q339) q343 q348
   have q350 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q204) (@Eq.refl Bool true)
   have q351 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q206) (@Eq.refl Bool true)
   have q352 := @Cash.Proof.mulL ℝ _ q261 q262 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q205 q207 q208 q350 q351 (@Cash.Proof.aj ℝ q9 q205 q207)
   have q353 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q256) (@Eq.refl Bool true)
   have q354 := @Cash.Proof.mulL ℝ _ q257 q259 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q287 q284 q289 q353 q282 (@Cash.Proof.aj ℝ q9 q287 q284)
   have q355 := @Cash.Proof.mulL ℝ _ q263 q264 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q208 q289 (Cash.Proof.node q208 q289) q352 q354 (@Cash.Proof.aj ℝ q9 q208 q289)
   have q356 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q69) (@Eq.refl Bool true)
   have q357 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q71) (@Eq.refl Bool true)
   have q358 := @Cash.Proof.mulL ℝ _ q268 q269 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q70 q72 q74 q356 q357 (@Cash.Proof.aj ℝ q9 q70 q72)
   have q359 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q13) rfl
   have q360 := Cash.Proof.mulL _ _ _ _ _ _ q359 q283 (@Cash.Proof.aj ℝ q9 q14 q15)
   have q361 := @Cash.Proof.mulL ℝ _ q275 q276 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q74 q17 q89 q358 q360 (@Cash.Proof.aj ℝ q9 q74 q17)
   have q362 := Cash.Proof.mulL _ _ _ _ _ _ q355 q361 (@Cash.Proof.aj ℝ _ _ q89)
   have q363 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q232 q280) q362
   have q364 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q256) rfl
   have q365 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q13) rfl
   have q366 := @Cash.Proof.mulL ℝ _ q287 q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q257 q273 (Cash.Proof.node q257 q273) q364 q365 (@Cash.Proof.aj ℝ q9 q257 q273)
   have q367 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q232 q288) q366
   have q368 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q257 q259) q274 (@Cash.Proof.aj ℝ q9 q264 q276)
   have q369 := @Cash.Proof.cLeaf ℝ q9 q256 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q370 := @Cash.Proof.cLeaf ℝ q9 q258 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q371 := @Cash.Proof.both ℝ _ q287 q284 q257 q259 Cash.Proof.z Cash.Proof.z Cash.Proof.z q369 q370 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q372 := @Cash.Proof.left1 ℝ _ q208 q289 q264 Cash.Proof.z q208 q371 (@Cash.Proof.azr ℝ q9 q208)
   have q373 := @Cash.Proof.cLeaf ℝ q9 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q374 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q375 := Cash.Proof.both _ _ _ _ _ _ _ q373 q374 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q376 := @Cash.Proof.left1 ℝ _ q74 q17 q276 Cash.Proof.z q74 q375 (@Cash.Proof.azr ℝ q9 q74)
   have q377 := @Cash.Proof.both ℝ _ (Cash.Proof.node q208 q289) q89 q264 q276 q208 q74 (Cash.Proof.node q208 q74) q372 q376 (@Cash.Proof.aj ℝ q9 q208 q74)
   have q378 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q363 (Cash.Proof.hadd _ _ _ _ _ q367 q281 q368) q377
   have q379 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q349 q378 (@Cash.Proof.both ℝ _ q79 q215 q208 q74 q312 q313 _ (@Cash.Proof.aj ℝ _ q79 q208) (@Cash.Proof.ajs ℝ _ q215 q74) (@Cash.Proof.aj ℝ _ q312 q313))
   have q380 := @Cash.Proof.cLeaf ℝ q9 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q381 := @Cash.Proof.cLeaf ℝ q9 q204 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q382 := @Cash.Proof.cLeaf ℝ q9 q206 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q383 := @Cash.Proof.both ℝ _ q261 q262 q205 q207 Cash.Proof.z Cash.Proof.z Cash.Proof.z q381 q382 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q384 := @Cash.Proof.both ℝ _ q241 q263 q79 q208 Cash.Proof.z Cash.Proof.z Cash.Proof.z q380 q383 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q385 := @Cash.Proof.cLeaf ℝ q9 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q386 := @Cash.Proof.cLeaf ℝ q9 q71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q387 := @Cash.Proof.both ℝ _ q268 q269 q70 q72 Cash.Proof.z Cash.Proof.z Cash.Proof.z q385 q386 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q388 := @Cash.Proof.cLeaf ℝ q9 q214 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q389 := @Cash.Proof.both ℝ _ q275 q235 q74 q215 Cash.Proof.z Cash.Proof.z Cash.Proof.z q387 q388 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q390 := @Cash.Proof.both ℝ _ q314 q315 q312 q313 Cash.Proof.z Cash.Proof.z Cash.Proof.z q384 q389 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q392 := fun (q319 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q163 q172)) => have q391 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ q199 q319 q330) q379 q390 :);
     (Cash.Proof.hfalse q391 :)
   have q394 := fun (q1 : ¬q6 = q7) => Or.elim (Or.imp q150 q175 (Cash.Proof.neCases _ _ _ q1)) q318 q392
   exact Classical.byContradiction q394)

lemma glass_explicit (hy : 0 < y) (le : y ≤ x) :
    glass K x y =
      (x-y)*(log y-log x+offsetTerm K) +
        d K / 2 * x * arch (k K) (y/x) + x*ramps K (y/x) := by
  rw [glass,lens_explicit K hy le,Complex.ofReal_re]

lemma glass_sum (hx : 0 < x) (hy : 0 < y) :
    HasSum (fun w : Spectrum K => ray x y w.z) (ofReal (glass K x y)) := by
  have eg : ofReal (glass K x y) = lens K x y := by
    rcases le_total y x with xy | xy
    · rw [glass_explicit K hy xy,lens_explicit K hy xy]
    · rw [glass_symm,lens_symm,glass_explicit K hx xy,lens_explicit K hx xy]
  rw [eg]
  exact lens_sum K hx hy

lemma glass_self (hx : 0 < x) : glass K x x = 0 := by
  have h : waves K 1 = 0 := by
    simp [waves, Spectrum.signal]
  rw [glass, lens_wave K hx le_rfl, div_self hx.ne', h, mul_zero, Complex.zero_re]

def u (A : Band) := A.a⁻¹
def v (A : Band) := A.b⁻¹

lemma vp (A : Band) : 0 < v A := inv_pos.mpr A.pos'
lemma vu (A : Band) : v A < u A := inv_lt_inv₀ A.pos' A.pos |>.mpr A.lt
lemma up (A : Band) : 0 < u A := (vp A).trans (vu A)

def flash (A : Band) (z : ℂ) := ph (u A) z - ph (v A) z

def corners (A B : Band) (g : ℝ → ℝ → ℝ) :=
  g (u A) (u B) - g (v A) (u B) - g (u A) (v B) + g (v A) (v B)

def toll (A B : Band) (z : ℂ) := coin z * flash A z * flash B (1-z)

lemma corners_sum (A B : Band) :
    HasSum (fun w : Spectrum K => toll A B w.z) (ofReal (corners A B (glass K))) := by
  rw [corners,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_sub]
  refine ((((glass_sum K (up A) (up B)).sub (glass_sum K (vp A) (up B))).sub
    (glass_sum K (up A) (vp B))).add (glass_sum K (vp A) (vp B))).congr_fun (fun w => ?_)
  unfold ray toll flash
  ring

lemma u_shift (A : Band) (i : ℝ) : u (shift A i) = exp (-i) * u A := by
  rw [u, u, exp_neg, shift_a, mul_inv]
lemma v_shift (A : Band) (i : ℝ) : v (shift A i) = exp (-i) * v A := by
  rw [v, v, exp_neg, shift_b, mul_inv]

lemma flash_shift (A : Band) (i : ℝ) (z : ℂ) :
    flash (shift A i) z = Complex.exp (-i * z) * flash A z := by
  rw [flash,flash,u_shift,v_shift]
  unfold ph
  rw [log_mul (exp_pos _).ne' (up A).ne', log_mul (exp_pos _).ne' (vp A).ne', log_exp]
  simp only [Complex.ofReal_add, Complex.ofReal_neg, add_mul, Complex.exp_add,mul_sub]

def kernel (A B : Band) (i j : ℝ) :=
  exp (i/2) * exp (j/2) * corners (shift A i) (shift B j) (glass K)

def carrier (z : ℂ) (t : ℝ) := Complex.exp (t*(z-1/2))

lemma kernel_sum (A B : Band) (i j : ℝ) :
    HasSum (fun w : Spectrum K => toll A B w.z * carrier w.z (j-i)) (ofReal (kernel K A B i j)) := by
  rw [kernel, Complex.ofReal_mul]
  refine ((corners_sum K _ _).mul_left _).congr_fun (fun w => ?_)
  rw [toll, toll, flash_shift, flash_shift, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp]

  rw [carrier, show ofReal (j-i)*(w.z-1/2) =
    ofReal (i/2) + ofReal (j/2) + (-i * w.z) + (-j * (1-w.z)) by push_cast; ring]
  simp only [Complex.exp_add]
  ac_rfl

omit [IsGalois ℚ K] in
lemma kernel_symm (A B : Band) (i j : ℝ) :
    kernel K A B i j = kernel K B A j i := by
  rw [kernel,kernel, mul_comm (exp (i/2))]
  congr 1
  generalize shift A i = X; generalize shift B j = Y
  rw [corners,corners, glass_symm K (u X) (u Y),glass_symm K (u X) (v Y),
    glass_symm K (v X) (u Y),glass_symm K (v X) (v Y)]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := glass K (u Y) (u X)
   let q3 := glass K (u Y) (v X)
   let q4 := glass K (v Y) (u X)
   let q5 := glass K (v Y) (v X)
   let q6 := q2 - q3 - q4 + q5
   let q7 := q2 - q4 - q3 + q5
   let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q10 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q11 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q4) q11
   let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)
   let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) q12 (@Cash.Proof.ajs ℝ q9 q13 q14)
   let q16 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q17 := @Cash.Proof.cLeaf ℝ q9 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q3) q17
   let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
   have q20 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q14 q19) q13
   have q21 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q14 q19) q20
   have q22 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normSub _ q9 _ _ _ _ _ q15 q18 q21) (@Cash.Proof.normAtom ℝ q9 q5) (@Cash.Proof.left1 ℝ _ _ q13 _ _ _ (@Cash.Proof.aj ℝ _ q13 _) (@Cash.Proof.aj ℝ _ _ _))
   have q23 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ q4 _ q14 _ (@Cash.Proof.normSub ℝ _ q2 q3 q13 q19 _ (@Cash.Proof.normAtom ℝ q9 q2) q18 (@Cash.Proof.ajs ℝ _ q13 q19)) q12 (@Cash.Proof.left0 ℝ _ q19 q13 q14 _ _
     (@Cash.Proof.ajs ℝ _ q19 q14) q20)) (@Cash.Proof.normAtom ℝ q9 q5) (@Cash.Proof.left1 ℝ _ _ q13 _ _ _ (@Cash.Proof.aj ℝ _ q13 _) (@Cash.Proof.aj ℝ _ _ _))
   have q24 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q25 := @Cash.Proof.cLeaf ℝ q9 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q26 := Cash.Proof.both _ _ _ _ _ _ _ q24 q25 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q27 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre q5 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := Cash.Proof.both _ _ _ _ _ _ _ q27 q28 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q30 := Cash.Proof.both _ _ _ _ _ _ _ q26 q29 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q31 := Cash.Proof.normSub _ _ _ _ _ q22 (Cash.Proof.normNeg _ _ _ q23 q30) q30
   have q32 := fun (q8 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q7) => Cash.Proof.certify _ _ _ _ q31 q8
   have q35 := fun (q33 : Cash.Proof.cmp Cash.Proof.Kind.gt q7 q6) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q6 q7 _ _ _ q23 (@Cash.Proof.normNeg ℝ _ q7 _ _ q22 q30) q30) q33
   have q37 := @Cash.Proof.mzl ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q38 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q9) q37
   have q40 := fun (q36 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q39 := (Cash.Proof.hadd _ _ _ _ _ q36 q38 (@Cash.Proof.azl ℝ q9 Cash.Proof.z) :); (Cash.Proof.hfalse q39 :)
   have q43 := fun (q1 : ¬q6 = q7) => have q41 := (Or.resolve_left (Or.imp q32 q35 (Cash.Proof.neCases _ _ _ q1)) q40 :); have q42 := (Cash.Proof.hadd _ _ _ _ _ q41 (@Cash.Proof.hz ℝ q9) (@Cash.Proof.azl ℝ q9 Cash.Proof.z) :);
     (Cash.Proof.hfalse q42 :)
   exact Classical.byContradiction q43)

lemma norm_carrier (z : ℂ) (t : ℝ) :
    ‖carrier z t‖ = exp (t*(z.re-1/2)) := by
  rw [carrier,Complex.norm_exp,Complex.re_ofReal_mul]
  simp

lemma flash_ne (A : Band) {z : ℂ} (hz : 0 < z.re) : flash A z ≠ 0 := by
  rw [flash, Ne, sub_eq_zero]
  intro e
  have e' := congrArg (‖·‖) e
  rw [norm_ph,norm_ph,exp_eq_exp] at e'
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre z.re 1 Cash.Proof.eps)
   have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (log (v A)) _ _ _ 1 q3) rfl
   have q5 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (log (v A))) (@Cash.Proof.normAtom ℝ q2 z.re) q4
   have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (log (u A)) _ _ _ 1 q3) rfl
   have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (log (u A))) (@Cash.Proof.normAtom ℝ q2 z.re) q6
   have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (log (u A)) 1 (Cash.Proof.pre z.re 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normSub _ _ _ _ _ q5 (Cash.Proof.normNeg _ _ _ q7 q8) (@Cash.Proof.ajs ℝ _ _ _)
   have q10 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q9 e'
   have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (log (v A)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (log (v A))) q11
   have q13 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (u A)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (v A)) 1 Cash.Proof.eps))
   have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (log (u A))) q12 q13
   have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 (log_lt_log (vp A) (vu A))
   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q17 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre z.re 1 Cash.Proof.eps))
   have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 z.re) q16 q17
   have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 hz
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (log (v A)) _ _ _ 1 q3) rfl
   have q21 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (u A)) 1 (Cash.Proof.pre z.re 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (v A)) 1 (Cash.Proof.pre z.re 1 Cash.Proof.eps)))
   have q22 := Cash.Proof.hmul _ _ _ _ _ q15 q19 (Cash.Proof.mulL _ _ _ _ _ _ q6 q20 q21)
   have q23 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q10 q22 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z))
   exact Classical.byContradiction (fun (q1 : ¬False) => Cash.Proof.hfalse q23))

lemma toll_ne (A B : Band) (w : Spectrum K) : toll A B w.z ≠ 0 :=
  mul_ne_zero (mul_ne_zero (inv_ne_zero (mul_ne_zero w.ne w.one_sub_ne)) (flash_ne A w.strip.1))
    (flash_ne B w.strip')

variable {D : ℝ} {A B : Band}

lemma Shelf.u_le (s : Shelf D A) : u A ≤ D := by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                  let q3 := Cash.Proof.pre D 1 Cash.Proof.eps
                                                  have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q4
                                                  have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (A.a⁻¹)) q5 (@Cash.Proof.aj ℝ _ _ _)
                                                  let q8 := Cash.Proof.pre D⁻¹ 1 Cash.Proof.eps
                                                  have q9 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (D⁻¹)) q9
                                                  let q11 := Cash.Proof.pre A.a 1 Cash.Proof.eps
                                                  have q12 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                                  have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 A.a) q10 q12
                                                  have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (lo s)
                                                  let q15 := Cash.Proof.pre A.a⁻¹ 1 Cash.Proof.eps
                                                  have q16 := Cash.Proof.preR A.a _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q15)
                                                  have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                                  have q18 := Cash.Proof.preL (A.a⁻¹) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q8)
                                                  have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q18 rfl
                                                  let q20 := Cash.Proof.pre A.a 1 q15
                                                  let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                                                  have q22 := @Cash.Proof.aj ℝ q2 q21 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre A.a⁻¹ 1 q8))
                                                  have q23 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q11)
                                                  have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q23 rfl
                                                  have q25 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q8)
                                                  have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                                  have q27 := Cash.Proof.mulR _ _ _ _ _ _ q24 q26 (@Cash.Proof.ajs ℝ _ _ _)
                                                  have q28 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q17 q19 q22) q27 (@Cash.Proof.both ℝ _ q21 _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ q21 _) (@Cash.Proof.ajs ℝ _ _ _)
                                                    (@Cash.Proof.aj ℝ _ _ _))
                                                  have q30 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 A.a) q30
                                                  have q32 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                                                  have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q31 q32
                                                  have q35 := fun (q29 : A.a = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q33 q29
                                                  have q37 := Cash.Proof.preL A.a _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q15)
                                                  have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                                                  have q39 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q2 A.a) (@Cash.Proof.normAtom ℝ q2 A.a) (@Cash.Proof.normAtom ℝ q2 (A.a⁻¹))
                                                  have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 A.a) q39 q38
                                                  have q41 := @Cash.Proof.cLeaf ℝ q2 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  let q42 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
                                                  have q43 := @Cash.Proof.normNeg ℝ _ (A.a * A.a⁻¹) q21 q42 q40 q41
                                                  have q44 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q42
                                                  have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q43 q44
                                                  have q47 := fun (q36 : A.a * A.a⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q45 q36
                                                  have q48 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 A.a))
                                                  have q51 := @Cash.Proof.cLeaf ℝ q2 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q52 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                                                  have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q39 q51) q52
                                                  have q55 := fun (q50 : A.a⁻¹ ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q53 q50
                                                  have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                  have q58 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
                                                  have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 A.a) q57 q58
                                                  have q61 := fun (q56 : 0 < A.a) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q59 q56
                                                  have q62 := And.left (And.right (@Cash.Rules.inv_rule ℝ q2 A.a))
                                                  have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                  have q65 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) q64
                                                  have q67 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                  have q68 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 10) q67
                                                  have q69 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                                  have q70 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q68 q69
                                                  have q71 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q70 (large s)
                                                  have q73 := @Cash.Proof.cLeaf ℝ q2 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q76 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  let q81 := Cash.Proof.leaf ⟨0, 1, 0⟩ q3
                                                  have q82 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 (@Cash.Proof.azl ℝ q2 q81)
                                                  have q84 := fun (q80 : D = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q82 q80
                                                  let q86 := Cash.Proof.pre D 1 q8
                                                  have q87 := @Cash.Proof.cLeaf ℝ q2 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q88 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ D _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) (@Cash.Proof.invOther ℝ _ D D _ _ (@Cash.Proof.normAtom ℝ q2 D)
                                                    (@Cash.Proof.normAtom ℝ q2 D) (@Cash.Proof.normAtom ℝ q2 (D⁻¹))) (@Cash.Proof.mLeaf ℝ _ q3 q8 _ _ _ _ q25 rfl)) q87
                                                  let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ q86
                                                  have q90 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q89
                                                  have q91 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q88 q90
                                                  have q93 := fun (q85 : D * D⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q91 q85
                                                  have q94 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 D))
                                                  have q96 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q98 := fun (q95 : Cash.Proof.Holds Cash.Proof.Kind.eq q81) => have q97 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q95 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q65 q71
                                                    (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q67 (@Cash.Proof.azl ℝ _ _))) q96 :); (Cash.Proof.hfalse q97 :)
                                                  have q99 := Or.resolve_left (Or.imp q84 q93 (And.right (And.right q94))) q98
                                                  have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                  have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q86) rfl
                                                  have q102 := Cash.Proof.mulL _ _ _ _ _ _ q100 q101 (@Cash.Proof.aj ℝ _ _ _)
                                                  have q104 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                                  have q105 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q65 q71 (Cash.Proof.right0 _ _ _ _ _ q67 q104)
                                                  have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                                                  have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q25 rfl
                                                  have q108 := Cash.Proof.mulR _ _ _ _ _ _ q106 q107 (@Cash.Proof.ajs ℝ _ _ q89)
                                                  have q109 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q105 q14 q108
                                                  have q111 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) (@Cash.Proof.normAtom ℝ q2 D) (@Cash.Proof.normAtom ℝ q2 (D⁻¹))
                                                  have q112 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                                                  have q114 := fun (q110 : 0 < D⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q111 q57 q112) q110
                                                  have q117 := fun (q115 : D ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q82 q115
                                                  have q120 := fun (q118 : Cash.Proof.Holds Cash.Proof.Kind.ge q81) => have q119 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q118 q105 q96 :); (Cash.Proof.hfalse q119 :)
                                                  have q121 := Or.resolve_right (Or.imp q114 q117 (And.left q94)) q120
                                                  have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q25 rfl
                                                  have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                                                  let q124 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre A.a⁻¹ 1 q8)
                                                  have q125 := Cash.Proof.mulL _ _ _ _ _ _ q123 q122 (@Cash.Proof.ajs ℝ q2 q124 q89)
                                                  have q126 := @Cash.Proof.aLeaf ℝ q2 q86 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                  let q127 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 q11)
                                                  let q128 := Cash.Proof.leaf ⟨0, 2, 0⟩ q86
                                                  let q129 := Cash.Proof.node q127 q124
                                                  have q130 := Cash.Proof.both _ _ _ _ _ _ _ q126 (@Cash.Proof.aj ℝ q2 q127 q124) (@Cash.Proof.aj ℝ q2 q128 q129)
                                                  have q132 := @Cash.Proof.aLeaf ℝ q2 q86 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  let q133 := Cash.Proof.node q42 q89
                                                  have q134 := @Cash.Proof.left1 ℝ _ q42 (Cash.Proof.leaf ⟨1, 0, 0⟩ q86) q128 q89 q133 q132 (@Cash.Proof.aj ℝ q2 q42 q89)
                                                  have q135 := Cash.Proof.right0 _ _ _ _ _ q134 (@Cash.Proof.aj ℝ q2 q133 q129)
                                                  have q138 := fun (q1 : ¬u A ≤ D) => have q7 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ q1) :);
                                                    have q66 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q65 q7 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                    have q72 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q66 q71 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q67 (@Cash.Proof.azl ℝ _ _))
                                                    (@Cash.Proof.cLeaf ℝ _ q3 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :); have q75 := (fun (q63 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)) =>
                                                    have q74 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q63 q72 q73 :); (Cash.Proof.hfalse q74 :) :); have q78 := (fun (q49 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf
                                                    ⟨0, 1, 0⟩ q11)) => have q77 := (Cash.Proof.hadd _ _ _ _ _ q49 (Or.resolve_left (Or.imp q55 q61 q62) q75) q76 :); (Cash.Proof.hfalse q77 :) :); have q79 := (Or.resolve_left (Or.imp q35 q47
                                                    (And.right (And.right q48))) q78 :); have q103 := (Cash.Proof.hadd _ _ _ _ _ q79 (Cash.Proof.heqMul _ _ _ q99 q102) (@Cash.Proof.both ℝ _ _ q42 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                    (@Cash.Proof.aj ℝ _ q42 _) (@Cash.Proof.azl ℝ _ _)) :); have q131 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q109 (Cash.Proof.hmul _ _ _ _ _ q7 q121 q125) q130 :);
                                                    have q136 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q103 q131 q135 :); have q137 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
                                                    (Cash.Proof.hmul _ _ _ _ _ q7 q14 q28) q136 (@Cash.Proof.both ℝ _ _ _ q133 q129 _ _ _ (@Cash.Proof.both ℝ _ q21 _ q42 q89 _ _ _ q41 q87 (@Cash.Proof.azl ℝ q2 Cash.Proof.z))
                                                    (@Cash.Proof.both ℝ _ _ _ q127 q124 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :);
                                                    (Cash.Proof.hfalse q137 :)
                                                  exact Classical.byContradiction q138)

lemma Shelf.norm_flash (s : Shelf D A) {z : ℂ} (hp : 0 < z.re) (hq : z.re < 1) :
    ‖flash A z‖ ≤ 2*D := by
  refine (norm_sub_le ..).trans ((add_le_add
    (norm_ph_bound (up A) hp hq) (norm_ph_bound (vp A) hp hq)).trans ?_)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q5 := Cash.Proof.pre (max 1 (u A)) 1 Cash.Proof.eps
   have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (max 1 (u A))) q6
   let q8 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
   have q9 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q8
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q7 q9
   have q12 := fun (q3 : max 1 (u A) = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 q3
   have q15 := fun (q13 : max 1 (u A) = u A) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q8 _ (@Cash.Proof.normAtom ℝ _ _) q7 (@Cash.Proof.ajs ℝ _ _ q8)) q13
   have q16 := And.right (And.right (@Cash.Rules.max_rule ℝ q4 1 (u A)))
   let q18 := Cash.Proof.pre (u A) 1 Cash.Proof.eps
   have q19 := @Cash.Proof.cLeaf ℝ q4 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (u A)) q19
   let q21 := Cash.Proof.pre D 1 Cash.Proof.eps
   let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
   have q23 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) q22
   have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 D) q20 q23
   have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 (u_le s)
   let q26 := Cash.Proof.pre z.re 1 Cash.Proof.eps
   have q27 := @Cash.Proof.cLeaf ℝ q4 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 z.re) q27
   have q29 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
   have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q28 q29
   have q31 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 hq
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9, 0, 0⟩) (⟨9, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9, 0, 0⟩) (⟨0, 9, 0⟩) (@Cash.Proof.epsR ℝ q4 q26) rfl
   have q34 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨9, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 9, 0⟩ q26)
   have q35 := Cash.Proof.hmul _ _ _ _ _ q31 (@Cash.Proof.hpos ℝ q4 (⟨9, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q32 q33 q34)
   have q36 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨9, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) rfl
   have q37 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 9, 0⟩ q26) q8
   have q38 := Cash.Proof.both _ _ _ _ _ _ _ q36 q37 (@Cash.Proof.aj ℝ _ _ _)
   have q40 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q41 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26)
   have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 z.re) q40 q41
   have q43 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q42 hp
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9, 0, 0⟩) (⟨9, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q26) rfl
   have q45 := Cash.Proof.hmul _ _ _ _ _ q43 (@Cash.Proof.hpos ℝ q4 (⟨9, 0, 0⟩) rfl) q44
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q21) rfl
   have q47 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 D) q46
   have q48 := @Cash.Proof.cLeaf ℝ q4 q21 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q49 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (max 1 (u A))) (@Cash.Proof.normAtom ℝ q4 (max 1 (v A))) (@Cash.Proof.ajs ℝ _ _ _)
   let q50 := Cash.Proof.pre (max 1 (v A)) 1 Cash.Proof.eps
   let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
   let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
   let q53 := Cash.Proof.leaf ⟨0, 2, 0⟩ q21
   have q54 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q51 q52) q53
   have q55 := Cash.Proof.normSub _ _ _ _ _ q49 (Cash.Proof.normNeg _ _ _ q47 q48) q54
   have q58 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) q51
   have q59 := @Cash.Proof.cLeaf ℝ q4 q26 (⟨0, 9, 0⟩) (⟨9, 0, 0⟩) rfl
   have q60 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q61 := Cash.Proof.both _ _ _ _ _ _ _ q59 q60 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q62 := Cash.Proof.node (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) q51
   have q63 := Cash.Proof.both _ _ _ _ _ _ _ q58 q61 (@Cash.Proof.azr ℝ q4 q62)
   have q64 := Cash.Proof.right0 _ _ _ _ _ q63 (@Cash.Proof.aj ℝ q4 q62 q53)
   have q66 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q67 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 10) q66
   have q68 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
   have q69 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 D) q67 q68
   have q70 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q69 (large s)
   have q71 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (v A) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (v A)) q71
   let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
   let q74 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (v A) 1 Cash.Proof.eps)
   have q75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (u A)) q72 (@Cash.Proof.aj ℝ q4 q73 q74)
   have q76 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q75 (vu A)
   have q78 := @Cash.Proof.cLeaf ℝ q4 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q79 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (max 1 (v A))) q78
   let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
   have q81 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q80
   have q82 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q79 q81
   have q84 := fun (q77 : max 1 (v A) = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q82 q77
   have q87 := fun (q85 : max 1 (v A) = v A) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q80 _ (@Cash.Proof.normAtom ℝ q4 (v A)) q79 (@Cash.Proof.ajs ℝ _ _ q80)) q85
   have q88 := And.right (And.right (@Cash.Rules.max_rule ℝ q4 1 (v A)))
   let q90 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q80
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨18, 0, 0⟩) (⟨18, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨18, 0, 0⟩) (⟨0, 18, 0⟩) (@Cash.Proof.epsR ℝ q4 q26) rfl
   have q93 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨18, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 18, 0⟩ q26)
   have q94 := Cash.Proof.hmul _ _ _ _ _ q31 (@Cash.Proof.hpos ℝ q4 (⟨18, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q91 q92 q93)
   have q95 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨18, 0, 0⟩) (⟨1, 0, 0⟩) (⟨19, 0, 0⟩) rfl
   have q96 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 18, 0⟩ q26) q8
   have q97 := Cash.Proof.both _ _ _ _ _ _ _ q95 q96 (@Cash.Proof.aj ℝ _ _ _)
   have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨18, 0, 0⟩) (⟨18, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q26) rfl
   have q100 := Cash.Proof.hmul _ _ _ _ _ q43 (@Cash.Proof.hpos ℝ q4 (⟨18, 0, 0⟩) rfl) q99
   have q102 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨19, 0, 0⟩ Cash.Proof.eps) q51
   have q103 := @Cash.Proof.cLeaf ℝ q4 q26 (⟨0, 18, 0⟩) (⟨18, 0, 0⟩) rfl
   have q104 := Cash.Proof.both _ _ _ _ _ _ _ q103 q60 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q105 := Cash.Proof.node (Cash.Proof.leaf ⟨19, 0, 0⟩ Cash.Proof.eps) q51
   have q106 := Cash.Proof.both _ _ _ _ _ _ _ q102 q104 (@Cash.Proof.azr ℝ q4 q105)
   have q107 := Cash.Proof.right0 _ _ _ _ _ q106 (@Cash.Proof.aj ℝ q4 q105 q53)
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨2, 0, 0⟩) (⟨0, 20, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q21) rfl
   have q111 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 20, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q21)
   have q112 := Cash.Proof.hmul _ _ _ _ _ q70 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q109 q110 q111)
   have q113 := @Cash.Proof.cLeaf ℝ q4 q21 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q114 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨19, 0, 0⟩) (⟨0, 20, 0⟩) (⟨0, 1, 0⟩) rfl
   have q115 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q51
   have q116 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨19, 0, 0⟩ Cash.Proof.eps) q51 (Cash.Proof.leaf ⟨0, 20, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ Cash.Proof.eps) q51) q114 q115
   have q117 := @Cash.Proof.azr ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q51)
   have q119 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q120 := @Cash.Proof.cLeaf ℝ q4 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q121 := Cash.Proof.both _ _ _ _ _ _ _ q119 q120 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q126 := Cash.Proof.both _ _ _ _ _ _ _ q66 q78 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q127 := @Cash.Proof.aLeaf ℝ q4 q21 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q128 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
   have q129 := Cash.Proof.right0 _ _ _ _ _ q127 (@Cash.Proof.aj ℝ q4 q128 q73)
   have q130 := Cash.Proof.both _ _ _ _ _ _ _ q126 q129 (@Cash.Proof.azl ℝ q4 (Cash.Proof.node q128 q73))
   have q132 := @Cash.Proof.cLeaf ℝ q4 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q133 := @Cash.Proof.cLeaf ℝ q4 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q134 := Cash.Proof.both _ _ _ _ _ _ _ q132 q133 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q139 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨9, 0, 0⟩ Cash.Proof.eps) q51
   have q140 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨9, 0, 0⟩ q26) q52 (Cash.Proof.leaf ⟨0, 9, 0⟩ q26) Cash.Proof.z q52 q59 (@Cash.Proof.azl ℝ q4 q52)
   let q141 := Cash.Proof.node (Cash.Proof.leaf ⟨9, 0, 0⟩ Cash.Proof.eps) q51
   have q142 := Cash.Proof.both _ _ _ _ _ _ _ q139 q140 (@Cash.Proof.aj ℝ q4 q141 q52)
   have q143 := @Cash.Proof.aLeaf ℝ q4 q21 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   have q144 := Cash.Proof.left0 _ _ _ _ _ q143 (@Cash.Proof.aj ℝ q4 q128 q22)
   have q145 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q141 q52) (Cash.Proof.node q128 q22)
   have q147 := @Cash.Proof.cLeaf ℝ q4 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q148 := Cash.Proof.both _ _ _ _ _ _ _ q147 q133 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q149 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨9, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 1, 0⟩) rfl
   have q150 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q149 q115) q6 q117
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q18) rfl
   have q155 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q21) (Cash.Proof.leaf ⟨0, 2, 0⟩ q18)
   have q156 := Cash.Proof.hmul _ _ _ _ _ q25 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q110 q154 q155)
   have q158 := @Cash.Proof.aLeaf ℝ q4 q18 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q159 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q18) q74
   have q160 := @Cash.Proof.aj ℝ q4 q8 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q18) q74)
   have q161 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q158 q159) q160
   have q163 := Cash.Proof.both _ _ _ _ _ _ _ q120 q71 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q166 := fun (q1 : ¬max 1 (u A) + max 1 (v A) ≤ 2 * D) => have q56 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q55 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q57 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q45 q56
     (@Cash.Proof.right0 ℝ _ _ q53 _ _ _ (@Cash.Proof.right1 ℝ _ q51 q52 _ _ _ (@Cash.Proof.aj ℝ _ _ q52) (@Cash.Proof.aj ℝ _ q51 _)) (@Cash.Proof.aj ℝ _ _ q53)) :); have q101 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q100 q56
     (@Cash.Proof.right0 ℝ _ _ q53 _ _ _ (@Cash.Proof.right1 ℝ _ q51 q52 _ _ _ (@Cash.Proof.aj ℝ _ _ q52) (@Cash.Proof.aj ℝ _ q51 _)) (@Cash.Proof.aj ℝ _ _ q53)) :); have q136 := (fun (q17 : Cash.Proof.Holds Cash.Proof.Kind.eq
     (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q8)) => have q39 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q35 q17 q38 :); have q65 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q39 q57 q64 :);
     have q98 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q94 q17 q97 :); have q108 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q98 q101 q107 :);
     have q118 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q108 q112 (Cash.Proof.both _ _ _ _ _ _ _ q116 q113 q117) :); have q123 := (fun (q89 : Cash.Proof.Holds Cash.Proof.Kind.eq q90) =>
     have q122 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q89 q118 q121 :); (Cash.Proof.hfalse q122 :) :); have q124 := (Cash.Proof.hadd _ _ _ _ _ q76 (Or.resolve_left (Or.imp q84 q87 q88) q123) (@Cash.Proof.right1 ℝ _ q80 _ _ q73 _
     (@Cash.Proof.left1 ℝ _ q73 q74 _ _ q73 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q73)) (@Cash.Proof.aj ℝ _ q80 q73)) :); have q125 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q70 q124
     (@Cash.Proof.both ℝ _ _ _ q80 q73 _ _ _ (@Cash.Proof.aj ℝ _ _ q80) (@Cash.Proof.aj ℝ _ _ q73) (@Cash.Proof.aj ℝ _ _ _)) :); have q131 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q65 q125 q130 :);
     have q135 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q131 q134 :); (Cash.Proof.hfalse q135 :) :); have q146 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q35 q25
     (@Cash.Proof.aj ℝ _ _ _)) q57 (Cash.Proof.both _ _ _ _ _ _ _ q142 q144 q145) :); have q157 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q156 q56 (@Cash.Proof.right1 ℝ _ _ q53 _ _ _ (@Cash.Proof.left0 ℝ _ _ _ q53 _ _ q48
     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q165 := (fun (q137 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q8 q73)) => have q151 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q146
     (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q70 q137 (@Cash.Proof.both ℝ _ _ _ q8 q73 _ _ _ (@Cash.Proof.aj ℝ _ _ q8) (@Cash.Proof.aj ℝ _ _ q73) (@Cash.Proof.aj ℝ _ _ _))) (Cash.Proof.both _ _ _ _ _ _ _ q150 q148 q117) :); have q153 := (fun
     (q138 : Cash.Proof.Holds Cash.Proof.Kind.eq q90) => have q152 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q138 q151 q121 :); (Cash.Proof.hfalse q152 :) :);
     have q162 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q157 (Cash.Proof.hadd _ _ _ _ _ q76 q137 q161) (@Cash.Proof.both ℝ _ _ _ q8 _ q51 q74 _ (@Cash.Proof.left1 ℝ _ q51 q52 q8 _ q51 q6 (@Cash.Proof.azr ℝ _ q51))
     (@Cash.Proof.right0 ℝ _ _ q74 _ _ q74 (@Cash.Proof.cLeaf ℝ _ q18 _ _ rfl) (@Cash.Proof.azl ℝ _ q74)) (@Cash.Proof.aj ℝ _ q51 q74)) :); have q164 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left
     (Or.imp q84 q87 q88) q153) q162 q163 :); (Cash.Proof.hfalse q164 :) :); (Or.elim (Or.imp q12 q15 q16) q136 q165 :)
   exact Classical.byContradiction q166)

lemma norm_toll (s : Shelf D A) (r : Shelf D B) (w : Spectrum K) :
    ‖toll A B w.z‖ ≤ w.mass * (2*D)^2 := by
  have h := (reflect K w).strip
  rw [reflect_z] at h
  rw [toll,norm_mul,norm_mul,norm_coin,sq,← mul_assoc]
  have := w.mass_pos
  gcongr
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
       (@Cash.Proof.azr ℝ _ _)) this
     have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
     have q6 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨10, 0, 0⟩) rfl) q5
     have q7 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
     have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 10) q7
     have q9 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
     have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 D) q8 q9
     have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 (Shelf.large s)
     have q12 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps))
     have q13 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q6 q11 (Cash.Proof.right0 _ _ _ _ _ q7 q12)
     have q14 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre D 1 Cash.Proof.eps)
     have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Spectrum.mass w) _ _ _ 1 q14) rfl
     have q16 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q4 q13 q15
     let q17 := Cash.Proof.pre (Spectrum.mass w) 1 (Cash.Proof.pre D 1 Cash.Proof.eps)
     have q18 := @Cash.Proof.cLeaf ℝ q3 q17 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q14 rfl
     have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 D) q19
     have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (Spectrum.mass w) _ _ _ 1 q14) rfl
     have q22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Spectrum.mass w)) q20 q21
     have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q22 q18) (@Cash.Proof.azl ℝ _ _)
     have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q17) rfl
     have q27 := @Cash.Proof.cLeaf ℝ q3 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q29 := fun (q1 : ¬0 ≤ Spectrum.mass w * (2 * D)) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (Cash.Proof.negLE _ _ _ q1) :); have q26 := (Cash.Proof.hmul _ _ _ _ _ q24 (@Cash.Proof.hpos ℝ q3
       (⟨1, 0, 1⟩) rfl) q25 :); have q28 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q16 q26 q27 :); (Cash.Proof.hfalse q28 :)
     exact Classical.byContradiction q29)
  · exact s.norm_flash w.strip.1 w.strip.2
  · exact r.norm_flash h.1 h.2

end OAI.NumberTheory.RankCircuits.DES
