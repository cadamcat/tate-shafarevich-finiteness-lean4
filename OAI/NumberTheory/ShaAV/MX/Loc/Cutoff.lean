-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaAV.MX.Loc.Peaks
import OAI.NumberTheory.ShaAV.Inf.Fraction
import OAI.NumberTheory.ShaAV.Analytic.Gauss

/-!
## Peak cutoff bounds

We check that the rational cutoff associated to a sum over a subset
of peaks behaves approximately like the subset indicator. We work
directly in power series with Gauss bounds.

Though normalized coordinates (leading coefficient 1) need not themselves
have reasonable bounds, at each site some other affine chart does.
In the key calculation, scale all linear forms by the same series, and
look in this chart on a sufficiently tiny polydisc. The separation
of distinct sites ensures the Hermitian gap survives there.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC MvPowerSeries Real Finset

namespace SAV.MX.Loc.ArrayData

variable {X : PV} {S : Type} [Fintype S] {n : ℕ} (G : ArrayData X S n)
  {σ : Type}

private def r : ℝ := exp (-G.L^4)
private def ρ : ℝ := G.r * G.r

variable (t : X.Arc σ) (x : S)

private def ℓ (y : S) := t.form 1 (peak X G.e (G.pt y))

private def ratio (y : S) := G.ℓ t y * (G.ℓ t x)⁻¹

private def centerRatio (y : S) :=
  peak X G.e (G.pt y) (G.pt x) / peak X G.e (G.pt x) (G.pt x)

private lemma center_bound (y : S) :
    G.w.v (G.centerRatio x y) ≤ 1 - 4 * dist (G.pos x) (G.pos y) ^ 2 / G.L := by
  rw [centerRatio, map_div₀, dist_comm]
  exact (peak_decay ..).trans (sub_le_sub_left (G.metric y x) _)

private lemma ℓ_aff (y : S) (i : X.ι) :
    G.ℓ t y * Ring.inverse (t.coord i) =
      ∑ j, C (peakCoeff X G.e (G.pt y) j) * t.aff i j := by
  rw [ℓ, peak, PV.Inf.form_sum _ _
    (fun j _ => (X.forms 1).smul_mem _ (X.var_mem j)), sum_mul]
  refine sum_congr rfl (fun j _ => ?_)
  rw [PV.Inf.form_smul _ _ (X.var_mem j), PV.Inf.form_var, Algebra.smul_def,
    MvPowerSeries.algebraMap_apply, mul_assoc]
  rfl

private lemma cancel {f : MvPowerSeries σ ℂ} (hf : IsUnit f) : f * f⁻¹ = 1 :=
  MvPowerSeries.mul_inv_cancel f ((hf.map constantCoeff).ne_zero)

variable {G t x} (ht : G.Fits x t)
include ht

private lemma self_unit : IsUnit (G.ℓ t x) :=
  t.unit_form.mpr (by rw [ht.base]; exact peak_ne _ _ _)

private lemma ratio_self : G.ratio t x x = 1 :=
  cancel (self_unit ht)

private lemma self_mul_ratio (y : S) : G.ℓ t x * G.ratio t x y = G.ℓ t y := by
  rw [ratio, mul_left_comm, cancel (self_unit ht), mul_one]

variable [Finite σ]

/-- Read in the bounded affine chart, additionally scaling by a constant. -/
private lemma normalized :
    ∃ u : MvPowerSeries σ ℂ, ∀ y : S,
      constantCoeff (G.ℓ t y * u) = G.centerRatio x y ∧
      G.w.Gauss (fun _ => G.r) (G.ℓ t y * u) (2 * G.L) := by
  obtain ⟨i,hi⟩ := X.exists_peak G.w (G.pt x)
  let c := X.coord (G.pt x) i / peak X G.e (G.pt x) (G.pt x)
  have hc : G.w.v c ≤ 1 := by
    unfold c
    rw [map_div₀, hi.eq,
      div_le_one (G.w.v.pos_iff.mpr (peak_ne _ _ _))]
    exact peak_self_ge ..
  refine ⟨Ring.inverse (t.coord i) * C c, fun y => ⟨?_,?_⟩⟩
  · rw [← mul_assoc, map_mul, constantCoeff_C, ← Aug.res_series, ℓ, map_mul, t.res_form,
      Aug.map_inverse, t.reduce, ht.base, Ring.inverse_eq_inv, centerRatio]
    dsimp [c]
    field_simp [hi.ne]
  · rw [← mul_assoc, G.ℓ_aff]
    have h := G.w.gauss_sum univ (show 0 ≤ (2:ℝ) by norm_num) (fun j _ =>
      ((G.w.gauss_C _ (peakCoeff X G.e (G.pt y) j)).mul (ht.bound i hi j)).mono
        (by linarith [show G.w.v _ ≤ 1 from peakCoeff_le X G.e (G.pt y) j]))
    apply (h.mul ((G.w.gauss_C _ c).mono hc)).mono
    rw [w, World.loss_inf, card_univ]
    linarith [G.ambient]

set_option maxHeartbeats 4000000 in
private lemma ratio_bound (y : S) (hne : x ≠ y) :
    G.w.Gauss (fun _ => G.ρ) (G.ratio t x y)
      (exp (-(dist (G.pos x) (G.pos y) ^ 2 / G.L))) := by
  obtain ⟨u,hu⟩ := normalized ht
  let d z := dist (G.pos x) (G.pos z) ^ 2 / G.L
  have hc z : G.w.v (G.centerRatio x z) ≤ 1 - 4 * d z := by
    simpa [d, mul_div_assoc] using G.center_bound x z
  have hd z : 0 ≤ d z := by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 _
                             have q7 := fun (q2 : G.L⁻¹ < 0) => have q6 := (fun (q3 : 0 ≤ G.L) => have q4 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (OAI.NumberTheory.HeckeWeil.Money.DB.invSame G.L) q3 :);
                               (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q4 q2 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q6 :)
                             let q9 := dist (G.pos x) (G.pos z)
                             have q15 := fun (q8 : G.L⁻¹ * q9 ^ 2 < 0) (q10 : 0 ≤ q9 ^ 2) => have q13 := (fun (q11 : 0 ≤ G.L⁻¹) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q11 q10) q8 :);
                               (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q13 :)
                             have q16 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q9 2
                             have q17 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q16 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q9 q9 _ _
                               (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q9 1))
                             have q18 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (G.L⁻¹)
                             have q19 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q17 q18
                             have q20 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q19 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ _)
                             have q21 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv _ _) q20
                             have q22 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0) q21
                             have q27 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
                             have q28 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
                             have q29 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr G.L
                             have q30 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q28 q29
                             have q31 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q30 (@large X S qi1 n G)
                             have q32 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q27) q31
                             have q34 := fun (q1 : ¬0 ≤ d z) => have q23 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q22 q1 :); have q24 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q23 :);
                               have q25 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q15 q24 (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q9 1) :); have q26 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q7 q25 :);
                               (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q26 q32 :)
                             exact Classical.byContradiction q34)
  have hdy : d y < 1 := by linarith [hc y, G.w.v.nonneg (G.centerRatio x y)]
  (suffices q0 : (∀ (z : S), World.Gauss (w G) (fun x => ρ G) (ℓ G t z * u - DFunLike.coe C (centerRatio G x z)) (d y)) → World.Gauss (w G) (fun x => ρ G) (ratio G t x y) (rexp (-(dist (G.pos x) (G.pos y) ^ 2 / G.L))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q4 := @RingHom.instRingHomClass (MvPowerSeries σ ℂ) ℂ instSemiring.toNonAssocSemiring Complex.instSemiring.toNonAssocSemiring
      let q12 := G.L
      let q13 := q12 ^ 4
      let q14 := -q13
      have q15 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q12 4
      have q16 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q12
      have q17 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 3
      have q18 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q16 q17
      have q19 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q12 3
      have q20 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q18 q19
      have q21 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q15 q20
      have q22 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q21
      have q23 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q22
      have q24 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_lt _ (r G) _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0) q23
      have q28 := fun (q11 : ¬0 < r G) => have q25 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q24 q11 :); have q26 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q25 :);
        (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ (exp_pos q14) q26 :)
      let q30 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q14
      have q31 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q30 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q13)
      let q32 := rexp q14
      let q33 := log q32
      have q34 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 1 q33) _ q31
      have q35 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q34
      have q36 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q14
      have q37 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q36
      have q38 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q14 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q14
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q14))) q35 q37
      have q39 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (log_exp q14)
      have q40 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q33)
      let q41 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q13
      have q42 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q41 + q30) _ q40
      have q43 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q41 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q14)
      let q44 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q33
      let q45 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1) + q44
      have q46 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q45 _ q43
      have q47 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q42 q46 q39
      have q48 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q38 q47
      have q49 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
      let q50 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q14
      let q51 := q41 + q50
      have q52 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q51 + q45)
      have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log 1)
      have q54 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q53
      let q55 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1) + q44
      have q56 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q45 q55 q51 (log 1) q54
      have q57 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q52 q56 q49
      have q58 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
      have q59 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
      have q60 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q59 q16
      have q61 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q60 (@large X S qi1 n G)
      have q62 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q58 q61
      have q63 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 4 q62
      have q64 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q51 + q55)
      have q65 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q50 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q13)
      have q66 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q55 _ q65
      have q67 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q64 q66 q63
      let q70 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q13 + q50
      have q71 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q70 _ q54
      have q72 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q70 _ q40
      have q77 := fun (q29 : ¬r G ≤ 1) => have q68 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ q32 _ q23
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)) q29) :); have q69 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q68 :);
        have q73 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q71 q72 q69 :); have q74 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q67 q73 :); have q75 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q57 q74 :);
        have q76 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q48 q75 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q76 :)
      have q80 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q83 := log q12
      have q84 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 81920000 q83
      have q85 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1318617640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q84
      have q86 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 913877107532 1) _ q85
      let q87 := log q13
      let q88 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q87
      let q89 := q12 ^ 2
      let q90 := log q89
      let q91 := q88 + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q90 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
      have q92 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q91 _ q86
      let q93 := OAI.NumberTheory.HeckeWeil.Money.scale 913877107532 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1318617640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q83)
      let q94 := OAI.NumberTheory.HeckeWeil.Money.scale 913877107532 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1318617640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q83)
      have q95 := OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 4 (q93 + q91) (q94 + q91) q83 q92
      have q96 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q87
      have q97 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q90) _ q96
      have q98 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q97
      have q99 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q93 _ q98
      have q100 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q12 4)
      have q101 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q95 q99 q100
      have q102 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q90
      have q103 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q87) _ q102
      have q104 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q103
      have q105 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q93 _ q104
      have q106 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q83
      have q107 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1318617640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q106
      have q108 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 913877107532 1) _ q107
      let q109 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q87 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q90
      let q110 := q109 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
      have q111 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q110 _ q108
      let q112 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q83
      let q113 := OAI.NumberTheory.HeckeWeil.Money.scale 913877107532 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1318617640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q112)
      have q114 := OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 2 (q93 + q110) (q113 + q110) q83 q111
      have q115 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q12 2)
      have q116 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q105 q114 q115
      have q117 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q101 q116
      have q118 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1318535720000 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q119 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q112 _ q118
      have q120 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 913877107532 1) _ q119
      let q121 := q109 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
      have q122 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q121 _ q120
      let q123 := OAI.NumberTheory.HeckeWeil.Money.scale 1318535720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q112
      let q124 := OAI.NumberTheory.HeckeWeil.Money.scale 913877107532 1 + q123
      have q125 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (q124 + q121) (q113 + q121) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q122
      have q126 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
      have q127 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q126
      have q128 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q109 _ q127
      have q129 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q113 _ q128
      have q130 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q125 q129
      have q131 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
      have q132 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q131
      have q133 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q109 _ q132
      have q134 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q124 _ q133
      have q135 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q130 q134 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl))
      let q136 := q109 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
      let q137 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q123 + q136
      let q138 := q124 + q136
      have q139 := OAI.NumberTheory.HeckeWeil.Money.payScale 131853572 6931 q137 q138 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 913877107532 _ q124 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 913877107532 _ _ q123 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 913877107532 _)))
      have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1318535720000 1318535720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q141 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q112 _ q140
      have q142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q141
      have q143 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q136 _ q142
      let q144 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 2637071440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q112) + q136
      have q145 := OAI.NumberTheory.HeckeWeil.Money.payScale 131853572 10000 q137 q144 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q143
      have q146 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q139 q145 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
      have q147 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q135 q146
      have q148 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q117 q147
      have q149 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1318725930000 1318345510000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q150 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q112 _ q149
      have q151 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q150
      have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q136 _ q151
      let q153 := OAI.NumberTheory.HeckeWeil.Money.scale 1318725930000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q112
      let q154 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q153 + q136
      have q155 := OAI.NumberTheory.HeckeWeil.Money.payScale 131834551 10000 q154 q144 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q152
      let q156 := OAI.NumberTheory.HeckeWeil.Money.scale 913877107532 1 + q153 + q136
      have q157 := OAI.NumberTheory.HeckeWeil.Money.payScale 131834551 6932 q154 q156 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 913877107532 _ _ q136 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 913877107532 _ _ q153 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 913877107532 _)))
      have q158 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q155 q157 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
      have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1318535720000 190210000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q112 _ q159
      have q161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 913877107532 1) _ q160
      have q162 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q136 _ q161
      have q163 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 19021 q138 q156 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q162
      have q164 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 4096 q138 (q124 + (q109 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q136 _ q124 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q109 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ q126)))
      have q165 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
      have q166 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q163 q164 q165
      have q167 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q158 q166
      have q168 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q83
      have q169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1318535720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q168
      have q170 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 913877107532 1) _ q169
      have q171 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q110 _ q170
      have q172 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q58 q61
      have q173 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q110 _ q124 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q109 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ _ _ q131))) q171 q172
      let q174 := OAI.NumberTheory.HeckeWeil.Money.scale 913877107532 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1318535720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q83)
      let q175 := q88 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q90 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
      have q176 := OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 4 (q174 + q175) (q94 + q175) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000 _ q94 _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 81920000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000 _ _ _ _ q118)))
      have q177 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q88 _ q102
      have q178 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q177
      have q179 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q94 _ q178
      have q180 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q176 q179
      have q181 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q13
      have q182 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q89
      have q183 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q182 4
      let q185 := log q12⁻¹
      let q187 := dist (G.pos x) (G.pos y)
      let q188 := log (q187 ^ 2)
      let q189 := log q187
      let q194 := -q89
      let q196 := log (rexp q194)
      let q199 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q12
      let q200 := log q199
      let q202 := log (q12⁻¹ * q187 ^ 2)
      let q216 := q87 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 27 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q218 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 9620726743040000 20480000 q83
      let q219 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q188
      have q220 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q219 _ q218
      let q221 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q185
      have q222 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q221 _ q220
      let q223 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q194
      let q224 := q223 + OAI.NumberTheory.HeckeWeil.Money.scale 17034105218915800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q225 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q224 _ q222
      let q226 := OAI.NumberTheory.HeckeWeil.Money.scale 11763733660375104692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q13
      let q227 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q14
      let q228 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q89
      let q229 := q227 + q228
      let q230 := q226 + q229
      have q231 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q230 _ q225
      let q232 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q189
      let q233 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q202
      let q234 := q232 + q233
      let q235 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q200
      let q236 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q33
      let q237 := q235 + (OAI.NumberTheory.HeckeWeil.Money.scale 2405181685760000 q87 + q236)
      let q239 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q196
      let q240 := q239 + (OAI.NumberTheory.HeckeWeil.Money.scale 9620726702080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 9620726702080000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
      have q245 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q185
      let q246 := OAI.NumberTheory.HeckeWeil.Money.scale 9620726763520000 q83
      let q247 := q246 + q219
      have q248 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q247 _ q245
      have q249 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q224 _ q248
      have q250 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q230 _ q249
      let q254 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q185
      let q255 := q230 + (q224 + (q254 + q247))
      let q257 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q189
      let q258 := q257 + q233
      have q261 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q188
      have q262 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q246 _ q261
      have q263 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q254 _ q262
      have q264 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q224 _ q263
      have q265 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q230 _ q264
      have q269 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 9620726743040000 q83
      let q270 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q188
      have q271 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q270 _ q269
      have q272 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q254 _ q271
      have q273 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q224 _ q272
      have q274 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q230 _ q273
      let q276 := q254 + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q83 + q270)
      let q277 := q224 + q276
      let q278 := q230 + q277
      have q280 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q258 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2405181685760000 _ _ q235 q87 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2405181685760000 _ _ q236 q87
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2405181685760000 2405181685760000 q87)))
      have q284 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q14
      have q285 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q228 _ q284
      have q286 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q226 _ q285
      have q287 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q277 _ q286
      let q288 := OAI.NumberTheory.HeckeWeil.Money.scale 4810363371520000 q87
      let q289 := q288 + q236
      let q290 := q235 + q289
      have q293 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q13
      have q294 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11763733660375104692 1) _ q293
      let q295 := q30 + q228
      have q296 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q295 _ q294
      have q297 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q277 _ q296
      have q302 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q258 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ q289 q235 q33 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q44 q236 q288 q33
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q33)))
      let q304 := OAI.NumberTheory.HeckeWeil.Money.scale 11763733660375104692 1 + q41
      have q311 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q277 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q229 _ q304 q89 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q228 _ q227 q89
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q89)))
      let q312 := q288 + q44
      let q313 := q258 + (q235 + q312)
      let q317 := q227 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q89
      let q318 := q304 + q317
      have q319 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q318 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q224 _ q276 q194 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q223 _ _ q194
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q194)))
      let q323 := q318 + q277
      have q327 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q318 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 19241453404160000 _ q224 q276 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19241453404160000 _ _ q223 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014863765511640000 19241453404160000 _)))
      let q328 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q196
      let q331 := q318 + (q223 + OAI.NumberTheory.HeckeWeil.Money.scale 17014863765511640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q276)
      have q333 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 9620726702080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
      have q334 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9620726702080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q333
      have q335 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q328 _ q334
      have q340 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 9620726702080000 9620726702080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
      have q341 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q340
      have q342 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q328 _ q341
      let q347 := q328 + (OAI.NumberTheory.HeckeWeil.Money.scale 19241453404160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
      have q351 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014863765511640000 20480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q352 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q223 _ q351
      have q353 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q276 _ q352
      have q354 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q318 _ q353
      let q355 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q200
      let q356 := q355 + q312
      let q359 := q223 + OAI.NumberTheory.HeckeWeil.Money.scale 17014863765532120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q360 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q359 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ q254 q83 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ q112 q270 q83
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q83)))
      have q361 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q318 _ q360
      let q366 := q112 + q219
      have q367 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q366 _ q245
      have q368 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q359 _ q367
      have q369 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q318 _ q368
      have q371 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q318 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ q359 q188 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q366 _ q254 q188
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q219 q270 q112 q188 q261)))
      let q375 := q221 + q366
      let q376 := q359 + q375
      let q377 := q318 + q376
      let q384 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q202
      let q385 := q257 + q384
      let q386 := q385 + q356
      have q395 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q33
      have q396 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q288 _ q395
      have q397 := OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q312 q289 q355 q33 q396
      let q398 := q355 + q289
      have q399 := OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q356 q398 q385 q33 q397
      have q406 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11761328478689344692 _ q304 q317 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11761328478689344692 _ _ q41 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2405181685760000 11761328478689344692 _)))
      let q407 := q385 + q398
      let q410 := OAI.NumberTheory.HeckeWeil.Money.scale 2405181685760000 1 + q41 + q317
      have q413 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q410 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 16969165313359320000 q359 _ q375 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 16969165313359320000 _ _ q223 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014863765532120000 16969165313359320000 _)))
      have q419 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17013842032764630000 16970187046126810000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q420 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q223 _ q419
      have q421 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q375 _ q420
      have q422 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q410 _ q421
      let q424 := q223 + OAI.NumberTheory.HeckeWeil.Money.scale 17013842032764630000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q375
      have q427 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2405181685760000 11763733660375104692 1
      have q428 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q427
      have q429 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q317 _ q428
      have q430 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q424 _ q429
      let q432 := OAI.NumberTheory.HeckeWeil.Money.scale 11766138842060864692 1 + q41 + q317
      have q436 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16969165313379800000 44676719384830000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q437 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q223 _ q436
      have q438 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q375 _ q437
      have q439 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q432 _ q438
      let q441 := q223 + OAI.NumberTheory.HeckeWeil.Money.scale 16969165313379800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      let q442 := q432 + (q441 + q375)
      have q449 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q196
      have q450 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 19241453404160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 9620726702080000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q449
      let q460 := q232 + q384 + q398
      have q463 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 9620726702080000 q83
      have q464 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q219 _ q463
      have q465 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q221 _ q464
      have q466 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q441 _ q465
      have q467 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q432 _ q466
      let q472 := q221 + (OAI.NumberTheory.HeckeWeil.Money.scale 9620726743040000 q83 + q219)
      let q473 := q432 + (q441 + q472)
      let q475 := q234 + q398
      have q481 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q432 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q441 _ q472 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ q223 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 16969165313379800000 20480000 _)))
      let q484 := q432 + (q223 + OAI.NumberTheory.HeckeWeil.Money.scale 16969165313400280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q472)
      have q486 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q200
      have q487 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q289 _ q486
      have q488 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q234 _ q487
      have q493 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q234 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2405181685760000 _ q289 q235 q87 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2405181685760000 _ q288 q236 q87
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2405181685760000 2405181685760000 q87)))
      let q495 := q224 + q472
      let q496 := q318 + q495
      have q498 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q495 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2405181685760000 q304 _ q317 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2405181685760000 _ _ q41 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 11763733660375104692 2405181685760000 _)))
      have q502 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q432 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 64939905515520000 _ q224 q472 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 64939905515520000 _ _ q223 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 16969165313400280000 64939905515520000 _)))
      have q509 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q495 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17920000 q304 _ q317 q13 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17920000 q41 _ _ q13
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17920000 q13)))
      have q512 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q89
      have q513 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q227 _ q512
      let q514 := OAI.NumberTheory.HeckeWeil.Money.scale 11763733660375104692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 17920000 q13
      have q515 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q514 _ q513
      have q516 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q495 _ q515
      have q519 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17920000 2560000 q13
      have q520 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11763733660375104692 1) _ q519
      have q521 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q229 _ q520
      have q522 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q495 _ q521
      have q533 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q187 2
      have q534 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q194
      have q535 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl
      have q536 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q12
      have q537 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q536 q62
      have q538 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q537
      have q539 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q12) q62
      have q540 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q12 2
      have q541 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
      have q542 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q16 q541
      have q543 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q12 1
      have q544 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q542 q543
      have q545 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q540 q544
      have q546 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q545
      have q547 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q546
      have q548 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q187
      have q549 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q547 q548
      have q550 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q549 (@sep X _ _ n G _ _ hne)
      have q551 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (exp_pos q194) q550
      have q552 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q551
      have q553 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q539 q552
      have q554 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q553
      have q557 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (q12⁻¹)
      have q558 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q187 _)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q187 q187 _ _ q548 q541) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q187 1))) q557
      have q559 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q558 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ _)
      have q560 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv _ q12) q559
      have q566 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ (exp_pos q194) q550
      have q576 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ (exp_pos q14)
      let q579 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q12
      let q587 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q199
      have q588 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q587 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q12)
      have q589 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1379469 1) _ q588
      let q593 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q12
      let q595 := OAI.NumberTheory.HeckeWeil.Money.scale 1379469 1 + (q579 + q587)
      have q597 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 q199
      have q598 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q593 _ q597
      have q599 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1379469 1) _ q598
      let q601 := OAI.NumberTheory.HeckeWeil.Money.scale 1379469 1 + (q593 + OAI.NumberTheory.HeckeWeil.Money.scale 3 q199)
      have q606 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 1 q199
      have q607 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q593 _ q606
      have q608 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1379469 1) _ q607
      let q614 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q199
      let q615 := q593 + q614
      let q616 := OAI.NumberTheory.HeckeWeil.Money.scale 1379469 1 + q615
      let q622 := OAI.NumberTheory.HeckeWeil.Money.scale 1379269 1 + q615
      have q627 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)
      have q628 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1990000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q627
      have q639 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q614 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q12)
      have q640 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1379270 1) _ q639
      let q643 := q579 + q614
      let q644 := OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + q643
      have q647 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1990000 1990000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q648 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) _ q647
      have q657 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q199
      have q658 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q579 _ q657
      have q659 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1379469 1) _ q658
      have q670 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 1 0 q12
      have q673 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q674 := @Nat.instAtLeastTwoHAddOfNat _ (@instNeZeroNatHAdd_1 2 _ (@Nat.instNeZeroSucc 0))
      have q686 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ q181 27 q63
      have q695 := fun (q1 : S) => let q2 := (centerRatio G x q1 :); have q3 := (World.Gauss.sub' (And.right (hu q1)) (@World.gauss_C σ (w G) (fun x => r G) q2) :); have q5 := (@map_sub _ _ _ _ _ _
        (@RingHomClass.toAddMonoidHomClass _ _ _ _ _ _ q4) constantCoeff (ℓ G t q1 * u) (DFunLike.coe C q2) :); have q6 := (@congrArg _ Prop _ _ (fun (_a : ℂ) => HSub.hSub (β := ℂ) _a (DFunLike.coe (F := MvPowerSeries σ ℂ →+* ℂ)
        (α := MvPowerSeries σ ℂ) (β := fun (x : MvPowerSeries σ ℂ) => ℂ) constantCoeff (DFunLike.coe (F := ℂ →+* MvPowerSeries σ ℂ) (β := fun (x : ℂ) => MvPowerSeries σ ℂ) C q2 : MvPowerSeries σ ℂ) : ℂ) = OfNat.ofNat (nat_lit 0))
        (@And.left _ _ (hu q1)) :); have q7 := (@congrArg _ Prop _ _ (fun _a => q2 - _a = 0) (@constantCoeff_C σ ℂ Complex.instSemiring q2) :); have q8 := (@sub_self ℂ Complex.addGroupWithOne.toAddGroup q2 :); have q9 := (Eq.mpr (id
        (@congrArg _ Prop _ _ (fun _a => _a = 0) q8)) rfl :); have q10 := (Eq.mpr (id (@congrArg _ Prop _ _ (fun _a => _a = 0) q5)) (Eq.mpr (id q6) (Eq.mpr (id q7) q9)) :); have q78 := (@World.Gauss.shrink _ _ _ _ _ qi2 _ q3 q10
        (Classical.byContradiction q28) (Classical.byContradiction q77) :); let q81 := (DFunLike.coe (World.v (w G)) q2 :); let q82 := (r G * (2 * q12 + q81) :); let q204 := (q199 + q81 :); let q205 := (q204 * q32 :);
        let q206 := (log q205 :); let q207 := (log q204 :); let q238 := (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q206 + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q207 :); let q241 := (q238 + q240 :);
        let q242 := (q234 + q237 + q241 :); have q243 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q231 :); have q244 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q243 :);
        have q251 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q250 :); have q253 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q241 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q234 q237 q189
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q232 q233 q189 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q189))) :); have q256 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q255 _ q253 :);
        let q259 := (q258 + q237 + q241 :); have q260 := (OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 2 (q255 + q259) (q255 + q242) q189 q256 :); have q266 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q259 _ q265 :);
        have q275 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q259 _ q274 :); have q279 := (OAI.NumberTheory.HeckeWeil.Money.payScale 2405181685760000 4 (q278 + q259) (q230 + (q224 + (q254 + (q246 + q270))) + q259) q83 q275 :);
        have q281 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q241 _ q280 :); have q282 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q278 _ q281 :); let q291 := (q258 + q290 + q241 :);
        have q292 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q291 _ q287 :); have q298 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q291 _ q297 :); have q299 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q298 :);
        have q303 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q241 _ q302 :); have q305 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q304 + q295 + q277) _ q303 :); let q314 := (q313 + q241 :);
        have q315 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q314 _ q311 :); have q316 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q315 :); have q320 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q314 _ q319 :);
        have q322 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q313 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q240 _ q238 q196 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q239 _ _ q196
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q196))) :); have q324 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q323 _ q322 :);
        let q329 := (q313 + (q238 + (q328 + (OAI.NumberTheory.HeckeWeil.Money.scale 9620726702080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) :); have q330 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q329 _ q327 :); have q332 := (OAI.NumberTheory.HeckeWeil.Money.payScale 9620726702080000 2 (q331 + q329)
        (q323 + q329) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q330 :); have q336 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q238 _ q335 :);
        have q337 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q313 _ q336 :); have q338 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q323 _ q337 :);
        have q339 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q332 q338 :); have q343 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q238 _ q342 :);
        have q344 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q313 _ q343 :); have q345 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q331 _ q344 :); let q348 := (q238 + q347 :);
        have q349 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q348 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ q258 q200 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ q235 q312 q200
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q200))) :); have q350 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q331 _ q349 :); let q357 := (q258 + q356 + q348 :);
        have q358 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q357 _ q354 :); have q362 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q357 _ q361 :);
        have q363 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q358 q362 :); have q370 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q357 _ q369 :);
        have q372 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q357 _ q371 :); have q373 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q370 q372 :); have q374 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q348 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q258 _ q356 q202 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q233 _ q257 q202 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q202))) :);
        have q378 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q377 _ q374 :); have q387 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q386 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ q238 q347 q206
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ _ q206 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q206))) :); have q388 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q377 _ q387 :);
        have q389 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q207 :); let q390 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 q206 :); have q391 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q390 _ q389 :);
        have q392 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q347 _ q391 :); have q393 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q386 _ q392 :); have q394 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q377 _ q393 :);
        let q400 := (q390 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q207 :); let q401 := (q400 + q347 :); have q402 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q401 _ q399 :);
        have q403 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q377 _ q402 :); have q404 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q394 q403 :); let q408 := (q407 + q401 :);
        have q409 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q408 _ q406 :); let q411 := (q410 + q376 + q408 :); have q412 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1696916531335932 6931 q411 (q377 + q408) 1 q409 :);
        have q414 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q408 _ q413 :); let q415 := (q410 + (q223 + OAI.NumberTheory.HeckeWeil.Money.scale 33984029078891440000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q375) + q408 :); have q416 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1696916531335932 10000 q411 q415 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q414 :);
        have q423 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q408 _ q422 :); let q425 := (q410 + q424 + q408 :); have q426 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1697018704612681 10000 q425 q415 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q423 :); have q431 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q408 _ q430 :); let q433 := (q432 + q424 + q408 :);
        have q434 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1697018704612681 6932 q425 q433 1 q431 :); have q440 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q408 _ q439 :); let q443 := (q442 + q408 :);
        have q444 := (OAI.NumberTheory.HeckeWeil.Money.payScale 2348810230000 19021 q443 q433 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q440 :); have q445 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q407 _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 9620726702080000 q347 _ q400 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 9620726702080000 _ _ q328 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 9620726702080000 _ _ _ _ q333))) :);
        have q446 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q442 _ q445 :); have q447 := (OAI.NumberTheory.HeckeWeil.Money.payScale 2348810230000 4096 q443
        (q442 + (q407 + (q400 + (q328 + (OAI.NumberTheory.HeckeWeil.Money.scale 19241453404160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 9620726702080000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q446 :); have q451 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q400 _ q450 :);
        have q452 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q407 _ q451 :); have q453 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q442 _ q452 :); have q454 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
        (q400 + (q239 + (OAI.NumberTheory.HeckeWeil.Money.scale 19241453404160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 9620726702080000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q385 _ q398 q189 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q257 q232 q384 q189
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q189))) :); have q455 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q442 _ q454 :); have q461 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q460 _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 9620726702080000 q240 _ q400 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 9620726702080000 _ _ q239 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 9620726702080000 _ _ _ _ q340))) :);
        have q462 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q442 _ q461 :); let q468 := (q400 + q240 :); have q469 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q460 + q468) _ q467 :);
        have q471 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q468 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q234 _ q398 q202 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q233 q384 q232 q202
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q202))) :); have q474 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q473 _ q471 :); have q476 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q475 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q400 _ q240 q206 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q390 _ _ q206 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q206))) :);
        have q477 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q473 _ q476 :); have q480 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q473 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q241 _ q475 q207
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q238 _ q240 q207 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ _ q207 q389))) :); let q482 := (q475 + q241 :);
        have q483 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q482 _ q481 :); have q485 := (OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 1 (q473 + q482) (q484 + q482) (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q483 :); have q489 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q241 _ q488 :); have q490 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q484 _ q489 :);
        have q491 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q485 q490 :); have q494 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q241 _ q493 :);
        have q497 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q496 _ q494 :); let q499 := (q234 + q290 + q241 :); have q500 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q499 _ q498 :);
        have q501 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q497 q500 :); have q503 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q499 _ q502 :); let q504 := (q484 + q499 :);
        have q505 := (OAI.NumberTheory.HeckeWeil.Money.payScale 2405181685760000 27 q504 (q432 + q495 + q499) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q503 :);
        have q506 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q505 :); have q507 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q501 q506 :); have q508 := (OAI.NumberTheory.HeckeWeil.Money.payScale 17920000 134217728
        (q496 + q242) q504 q216 q507 :); have q510 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q509 :); have q517 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q516 :);
        have q518 := (OAI.NumberTheory.HeckeWeil.Money.payScale 2560000 16 (q514 + q229 + q495 + q242) (q514 + q317 + q495 + q242) q89 q517 :); have q523 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q522 :); have q532 := (fun
        (q184 : q185 = -q83) (q186 : q188 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q189) (q190 : q87 = OAI.NumberTheory.HeckeWeil.Money.scale 4 q83) (q191 : q14 = q14) (q192 : q33 = q14) (q193 : q194 = q194) (q195 : q196 = q194)
        (q197 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
        (q198 : q200 = log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q83) (q201 : q202 = q185 + q188) (q203 : q206 = q207 + q33)
        (q208 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q209 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q210 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q211 : q196 ≤ q189) (q212 : log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) ≤ q83) (q213 : q202 < q206) (q214 : q207 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q200)
        (q215 : OAI.NumberTheory.HeckeWeil.Money.scale 134217728 q216 ≤ q13) => have q252 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q244 q251 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q184) :);
        have q267 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q260 q266 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q188 _ q186) :); have q268 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q252 q267 :);
        have q283 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q279 q282 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q190) :); have q300 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q191 :);
        have q301 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q292 q299 q300 :); have q306 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q192 :); have q307 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q305
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ _ q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ q277 q14 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q295 q229 q304 q14 q285))) q306 :);
        have q308 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q301 q307 :); have q309 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q283 q308 :); have q310 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q268 q309 :);
        have q321 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q316 q320 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q193) :); have q325 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q320 q324
        (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q195) :); have q326 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q321 q325 :); have q346 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q339 q345
        (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q197) :); have q364 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q198 :); have q365 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q350 q363 q364 :);
        have q379 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q373 q378 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q202 _ q201) :); have q380 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q365 q379 :);
        have q381 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q346 q380 :); have q382 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q326 q381 :); have q383 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q310 q382 :);
        have q405 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q388 q404 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q206 _ q203) :); have q417 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q412 q416 q208 :);
        have q418 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q405 q417 :); have q435 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q426 q434 q209 :);
        have q448 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q444 q447 q210 :); have q456 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q453 q455 q211 :);
        have q457 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q448 q456 :); have q458 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q435 q457 :); have q459 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q418 q458 :);
        have q470 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q462 q469 q212 :); have q478 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q474 q477 q213 :);
        have q479 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q470 q478 :); have q492 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q480 q491 q214 :);
        have q511 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q508 q510 q215 :); have q530 := (fun (q217 : OAI.NumberTheory.HeckeWeil.Money.scale 16 q89 < q13) =>
        have q524 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q518 q523 q217 :); have q525 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q511 q524 :); have q526 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q492 q525 :);
        have q527 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q479 q526 :); have q528 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q459 q527 :); have q529 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q383 q528 :);
        (OAI.NumberTheory.HeckeWeil.Money.crash _ q529 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q530 :) :); have q555 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q32 q204 :);
        have q556 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ q32 _ q204 q23 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ q199 q81 q81
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q12 q12 q541 q16) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q81))) q555 :); have q561 := (OAI.NumberTheory.HeckeWeil.Money.Translate.r_le q82 _ _ _ q556 q560 :);
        have q567 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q204 :); have q575 := (fun (q568 : 0 < q205) (q569 : 0 ≤ q32) => have q573 := (fun (q570 : q204 ≤ 0) =>
        have q571 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q570 q569 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q571 q568 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q573 :) :);
        let q590 := (OAI.NumberTheory.HeckeWeil.Money.scale 1 q81 :); let q591 := (q590 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q204 + (OAI.NumberTheory.HeckeWeil.Money.scale 2
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1990000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) :);
        have q592 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q591 _ q589 :); let q594 := (OAI.NumberTheory.HeckeWeil.Money.scale 1379469 1 + (q593 + q587) + q591 :); have q596 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 q594
        (q595 + q591) q12 q592 :); have q600 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q591 _ q599 :); have q602 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q594 (q601 + q591) q199 q600 :);
        have q604 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1990000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q590 q204 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q204)) :);
        have q605 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q601 _ q604 :); let q609 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 q204 :); let q610 := (q590 + q609 :); let q611 := (q610 + (OAI.NumberTheory.HeckeWeil.Money.scale 2
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1990000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) :);
        have q612 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q611 _ q608 :); have q613 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1990000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q590 _ q609 q81
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q81)) :); have q617 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q616 _ q613 :); have q618 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q612 q617 :);
        let q623 := (OAI.NumberTheory.HeckeWeil.Money.scale 2 q81 + q609 :); let q624 := (q623 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1990000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) :); let q625 := (q622 + q624 :); have q626 := (OAI.NumberTheory.HeckeWeil.Money.payScale 2 100 q625 (q616 + q624) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 200 _ q616 _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 200 _ _ q615 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1379269 200 _))) :); have q629 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q623 _ q628 :);
        have q630 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q622 _ q629 :); have q631 := (OAI.NumberTheory.HeckeWeil.Money.payScale 2 1 q625 (q622 + (q623 + (OAI.NumberTheory.HeckeWeil.Money.scale 4
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1990000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) q630 :);
        have q633 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1990000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q590 _ q609 q81 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q81)) :);
        have q634 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q622 _ q633 :); have q638 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1379270 1 + q615) _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q610 _ q628) :); have q641 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q611 _ q640 :); let q645 := (q644 + q611 :);
        have q646 := (OAI.NumberTheory.HeckeWeil.Money.payScale 199 6931 q645 (OAI.NumberTheory.HeckeWeil.Money.scale 1379270 1 + q643 + q611) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1379269 _ _ q611 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1379269 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1379269 _))) :); have q649 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q610 _ q648 :);
        have q650 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q644 _ q649 :); have q651 := (OAI.NumberTheory.HeckeWeil.Money.payScale 199 10000 q645 (q644 + (q610 + (OAI.NumberTheory.HeckeWeil.Money.scale 2
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + OAI.NumberTheory.HeckeWeil.Money.scale 3980000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q650 :);
        let q654 := (OAI.NumberTheory.HeckeWeil.Money.scale 1379469 1 + q643 + q611 :); have q655 := (OAI.NumberTheory.HeckeWeil.Money.payScale 199 6932 q645 q654 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1379468 q644 _ q611 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1379468 _ _ q643 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1379468 _))) :); have q660 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q611 _ q659 :);
        have q661 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q595 + q611) q654 q199 q660 :); have q662 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q595 _ q604 :); have q669 := (fun
        (q578 : OAI.NumberTheory.HeckeWeil.Money.scale 1 q199 = q579) (q580 : q204 = q204) (q581 : OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 100 1)
        (q582 : q81 ≤ 1) (q583 : OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 ≤ q12) (q584 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q585 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
        have q603 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q596 q602 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q578) :); have q619 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q580 :);
        have q620 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q605 q618 q619 :); have q621 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q603 q620 :); have q632 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q626 q631
        (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q581) :); have q635 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q634 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q622 _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q615 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1379269 1 _))) q582 :); have q636 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q632 q635 :);
        have q637 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q621 q636 :); have q642 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q638 q641 q583 :);
        have q652 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q646 q651 q584 :); have q653 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q642 q652 :);
        have q656 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q651 q655 q585 :); have q667 := (fun (q586 : q587 ≤ q204) => have q663 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q661 q662 q586 :);
        have q664 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q656 q663 :); have q665 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q653 q664 :); have q666 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q637 q665 :);
        (OAI.NumberTheory.HeckeWeil.Money.crash _ q666 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q667 :) :); have q671 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q204 :);
        have q675 := ((by norm_num : (1 - q81 + (q81 - (1 - 4 * d q1)) + 4 * (0 - d q1) = 0)) :); have q677 := (@Mathlib.Tactic.Linarith.sub_nonpos_of_le _ _ _ instIsOrderedRing _ _ (hc q1) :);
        have q679 := (@Mathlib.Tactic.Linarith.sub_nonpos_of_le _ _ _ instIsOrderedRing _ _ (hd q1) :); have q680 := (@Mathlib.Tactic.Linarith.mul_nonpos _ _ _ instIsOrderedRing _ _ q679 (by positivity : (@LT.lt ℝ _ 0 4)) :);
        have q683 := (fun (q672 : 1 < q81) => have q676 := (@Mathlib.Tactic.Linarith.sub_neg_of_lt _ _ _ instIsOrderedRing _ _ q672 :);
        have q678 := (@Mathlib.Tactic.Linarith.add_lt_of_neg_of_le _ _ _ instIsStrictOrderedRing _ _ _ q676 q677 :); have q681 := (@Mathlib.Tactic.Linarith.add_lt_of_neg_of_le _ _ _ instIsStrictOrderedRing _ _ _ q678 q680 :);
        have q682 := (Eq.mp (@congrArg _ Prop _ _ (fun _a => _a < 0) q675) q681 :); (Mathlib.Tactic.Linarith.lt_irrefl q682 :) :); have q684 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q669 q670 q671
        (OAI.NumberTheory.HeckeWeil.Money.DB.qVal 99 0) (le_of_not_gt q683) q61 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper :); have q693 := (fun (q79 : ¬q82 ≤ d y) =>
        have q562 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q561 q79 :); have q563 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q562 :); have q564 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q553
        (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q563) :); have q565 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q564 :); have q577 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q575 q564 q576 :);
        have q685 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q567 _ q587 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q199 q200 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q199) 1) q577 q684 :);
        have q687 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q532 (log_inv q12) q533 (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q12 4) q36 (log_exp q14) q534
        (log_exp q194) q535 q538 q554 q565 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q165 q566 q172 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ q205 q553 q563) q685 q686 :);
        have q688 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q181 _ (OAI.NumberTheory.HeckeWeil.Money.scale 16 q89) _ q183 q63 q687 :); have q689 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ q110 _ q87 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ q109 _ q87 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q88 _ _ q87 q96))) q180 q688 :);
        have q690 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q173 q689 :); have q691 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q167 q690 :); have q692 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q148 q691 :);
        (OAI.NumberTheory.HeckeWeil.Money.crash _ q692 :) :); (World.Gauss.mono q78 (Classical.byContradiction q693) :)
      exact q0 q695); intro he)
  have hx := he x
  rw [centerRatio, div_self (peak_ne _ _ _), map_one] at hx
  have hy := (he y).add' (G.w.gauss_C _ (G.centerRatio x y))
  rw [sub_add_cancel] at hy
  have heq : G.ℓ t y * u * (G.ℓ t x * u)⁻¹ = G.ratio t x y := by
    have hi := cancel (hx.isUnit_one hdy (fun _ => by (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1 _ _
                                                       have q2 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ (exp_pos (-G.L ^ 4)) (exp_pos (-G.L ^ 4))
                                                       have q3 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN G.L 4
                                                       have q4 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr G.L
                                                       have q5 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 3
                                                       have q6 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q4 q5
                                                       have q7 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat G.L 3
                                                       have q8 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q6 q7
                                                       have q9 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q3 q8
                                                       have q10 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q9
                                                       have q11 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q10
                                                       have q12 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q11 q11
                                                       have q13 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_lt _ (ρ G) _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0) q12
                                                       have q17 := fun (q1 : ¬0 < ρ G) => have q14 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q13 q1 :); have q15 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q14 :);
                                                         (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q2 q15 :)
                                                       exact Classical.byContradiction q17)))
    calc
      _ = G.ratio t x y * ((G.ℓ t x * u) * (G.ℓ t x * u)⁻¹) := by
        rw [← self_mul_ratio ht y]; ring
      _ = _ := by rw [hi, mul_one]
  rw [← heq]
  apply (hy.mul (hx.inv_one hdy)).mono
  apply le_trans _ (add_one_le_exp (-(d y)))
  rw [← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < 1 - d y)]
  linarith [hc y, hd y, sq_nonneg (d y)]

private def rel (G : ArrayData X S n) (t : X.Arc σ) (x : S) (N : ℕ) (s : Finset S) :=
  ∑ y ∈ s, G.ratio t x y ^ N

omit [Finite σ] in
private lemma form_burst (N : ℕ) (s : Finset S) :
    t.form N (G.burst N s) = G.ℓ t x ^ N * G.rel t x N s := by
  have h (y : S) : peak X G.e (G.pt y) ^ N ∈ X.forms N := by
    simpa using X.pow_mem (peak_mem X G.e (G.pt y)) N
  rw [burst, rel, PV.Inf.form_sum _ _ (fun y _ => h y), mul_sum]
  refine sum_congr rfl (fun y _ => ?_)
  rw [← mul_pow, self_mul_ratio ht]
  simpa [ℓ] using t.form_pow (peak_mem X G.e (G.pt y)) N

private lemma gauss_rel (N : ℕ) (s : Finset S)
    (b : ℝ) (hb : 0 ≤ b) (hx : x ∉ s) (hs : ∀ y ∈ s, b ≤ dist (G.pos x) (G.pos y)) :
    G.w.Gauss (fun _ => G.ρ) (G.rel t x N s) (exp (G.L^3) * exp (-(N * b^2 / G.L))) := by
  have h (y) (hy : y ∈ s) : G.w.Gauss (fun _ => G.ρ)
      (G.ratio t x y ^ N) (exp (-(N * b^2 / G.L))) := by
    apply ((ratio_bound ht y (by rintro rfl; exact hx hy)).pow N).mono
    rw [← exp_nat_mul, mul_neg, ← mul_div_assoc]
    have := hs y hy
    have hL : 0 < G.L := by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 _
                             have q2 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
                             have q3 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
                             have q4 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr G.L
                             have q5 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q3 q4
                             have q6 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q5 (@large X S qi1 n G)
                             have q7 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q2 q6
                             have q9 := fun (q1 : ¬0 < G.L) => OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q7 (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1)
                             exact Classical.byContradiction q9)
    gcongr
  apply (G.w.gauss_sum s (exp_pos _).le h).mono
  rw [w, World.loss_inf]
  gcongr
  exact (Nat.cast_le.mpr (card_le_univ s)).trans G.many

set_option maxHeartbeats 4000000 in
private lemma near_one (N : ℕ) (hN : exp (G.L^4) ≤ N) :
    G.w.Gauss (fun _ => G.ρ) (G.rel t x N univ - 1) (1/2) := by
  classical
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q1 := @congrArg _ Prop _ _ (fun _a => _a - 1 = rel G t x N (erase univ x)) (@rel.eq_1 X S qi1 n σ G t x N univ)
   have q2 := @congrArg _ Prop _ _ (fun _a => ∑ y, ratio G t x y ^ N - 1 = _a) (@rel.eq_1 X S qi1 n σ G t x N (erase univ x))
   have q3 := @sum_erase_add _ (MvPowerSeries σ ℂ) MvPowerSeries.instAddCommMonoid _ _ (fun y => ratio G t x y ^ N) _ (@mem_univ S qi1 x)
   have q4 := @congrArg _ Prop _ _ (fun _a => _a - 1 = ∑ y ∈ erase univ x, ratio G t x y ^ N) (Eq.symm q3)
   have q5 := @congrArg _ Prop _ _ (fun _a => ∑ x_1 ∈ erase univ x, ratio G t x x_1 ^ N + _a ^ N - 1 = ∑ y ∈ erase univ x, ratio G t x y ^ N) (ratio_self ht)
   have q6 := @one_pow (MvPowerSeries σ ℂ) instSemiring.toMonoid N
   have q7 := @congrArg _ Prop _ _ (fun _a => ∑ x_1 ∈ erase univ x, ratio G t x x_1 ^ N + _a - 1 = ∑ y ∈ erase univ x, ratio G t x y ^ N) q6
   have q8 := @add_sub_cancel_right (MvPowerSeries σ ℂ) MvPowerSeries.instAddGroup (∑ x_1 ∈ erase univ x, ratio G t x x_1 ^ N) 1
   have q9 := @congrArg _ Prop _ _ (fun _a => _a = ∑ y ∈ erase univ x, ratio G t x y ^ N) q8
   have q10 := Eq.mpr (id q5) (Eq.mpr (id q7) (Eq.mpr (id q9) rfl))
   have q11 := Eq.mpr (id q1) (Eq.mpr (id q2) (Eq.mpr (id q4) q10))
   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q13 := @congrArg _ Prop _ _ (fun _a => World.Gauss (w G) (fun x => ρ G) _a (1 / 2)) q11
   let q14 := G.L
   let q15 := -q14 ^ 2
   have q16 := @notMem_erase S (fun a b => Classical.propDecidable (a = b)) x univ
   have q21 := fun (q17 : S) (q18 : q17 ∈ erase univ x) => have q19 := (@mem_erase S (fun a b => Classical.propDecidable (a = b)) q17 x univ :); (@sep X _ _ n G _ _ (Ne.symm (And.left (Iff.mp q19 q18))) :)
   have q22 := @gauss_rel _ _ _ _ _ _ _ _ ht qi2 N _ _ (LT.lt.le (exp_pos q15)) q16 q21
   let q24 := log q14
   have q25 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4810363371520000 10240000 q24
   let q26 := q14 ^ 2
   let q27 := -q26
   let q28 := rexp q27
   let q29 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q28)
   have q30 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ q25
   let q31 := q14⁻¹
   let q32 := OAI.NumberTheory.HeckeWeil.Money.scale 10240000 (log q31)
   have q33 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q32 _ q30
   let q34 := q14 ^ 4
   let q35 := OAI.NumberTheory.HeckeWeil.Money.scale 10240000 q34 + OAI.NumberTheory.HeckeWeil.Money.scale 8517051737228760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q36 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ q33
   let q37 := q14 ^ 3
   let q38 := OAI.NumberTheory.HeckeWeil.Money.scale 1280000 q37
   let q39 := OAI.NumberTheory.HeckeWeil.Money.scale 5881866225652632756 1 + q38
   let q40 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q27
   let q41 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q26 + q40
   let q42 := q39 + q41
   have q43 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q42 _ q36
   let q44 := q28 ^ 2
   let q45 := log q44
   let q46 := OAI.NumberTheory.HeckeWeil.Money.scale 10240000 q45
   let q47 := q44 * Nat.cast N
   let q48 := log q47
   let q49 := OAI.NumberTheory.HeckeWeil.Money.scale 10240000 q48
   let q50 := q46 + q49
   let q51 := OAI.NumberTheory.HeckeWeil.Money.scale 10240000 (log (Nat.cast N))
   let q52 := q31 * q47
   let q53 := log q52
   let q54 := OAI.NumberTheory.HeckeWeil.Money.scale 10240000 q53
   let q55 := -q52
   let q56 := log q55
   let q57 := OAI.NumberTheory.HeckeWeil.Money.scale 10240000 q56
   let q58 := q51 + (q54 + q57)
   let q59 := q50 + q58
   let q60 := log q37
   let q61 := OAI.NumberTheory.HeckeWeil.Money.scale 10240000 q60
   let q62 := log q34
   let q63 := OAI.NumberTheory.HeckeWeil.Money.scale 1202590842880000 q62
   let q64 := q61 + q63
   let q65 := log (rexp q34)
   let q66 := OAI.NumberTheory.HeckeWeil.Money.scale 10240000 q65 + (OAI.NumberTheory.HeckeWeil.Money.scale 4810363330560000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4810363330560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
   let q67 := q64 + q66
   let q68 := q59 + q67
   have q69 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q68 _ q43
   have q70 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q69
   have q71 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10240000 10240000 (log q31)
   let q72 := OAI.NumberTheory.HeckeWeil.Money.scale 4810363381760000 q24 + q29
   have q73 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q72 _ q71
   have q74 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ q73
   have q75 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q42 _ q74
   have q76 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q68 _ q75
   have q77 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (log_inv q14)
   have q78 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q70 q76 q77
   have q79 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q26
   have q80 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q40 _ q79
   have q81 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q39 _ q80
   let q82 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q31)
   let q83 := q35 + (q82 + q72)
   have q84 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q83 _ q81
   have q85 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q68 _ q84
   have q86 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q85
   have q87 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q27
   have q88 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q26) _ q87
   have q89 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q39 _ q88
   have q90 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q83 _ q89
   have q91 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q68 _ q90
   have q92 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q27
   have q93 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q86 q91 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q92)
   have q94 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q78 q93
   have q95 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 (log q28)
   have q96 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4810363381760000 q24) _ q95
   have q97 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q82 _ q96
   have q98 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ q97
   let q99 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q26 + q40
   let q100 := q39 + q99
   have q101 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q100 _ q98
   have q102 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q68 _ q101
   have q103 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (log_exp q27)
   have q104 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q91 q102 q103
   have q105 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10240000 10240000 q45
   let q106 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q45
   have q107 := OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 q46 q106 q49 q45 q105
   have q108 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q58 _ q107
   have q109 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q108
   let q110 := q100 + q83
   have q111 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q110 _ q109
   have q112 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 10240000 2 _ _ _ q102) q111 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q45 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q28 2))
   have q113 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10240000 q53
   have q114 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q57 _ q113
   have q115 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q51 _ q114
   let q116 := q106 + q49
   have q117 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q116 _ q115
   have q118 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q117
   have q119 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q110 _ q118
   have q120 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10240000 10240000 q56
   let q121 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q53
   have q122 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q121 _ q120
   have q123 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q51 _ q122
   have q124 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q116 _ q123
   have q125 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q124
   have q126 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q110 _ q125
   have q127 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (log_neg_eq_log q52)
   have q128 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q119 q126 q127
   have q129 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q112 q128
   have q130 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q104 q129
   have q131 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q94 q130
   have q132 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10240000 q60
   have q133 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q63 _ q132
   let q134 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q60
   let q135 := q134 + q63
   have q136 := OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 q135 q64 q66 q60 q133
   let q137 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q56
   let q138 := q121 + q137
   let q139 := q116 + (q51 + q138)
   have q140 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q139 _ q136
   have q141 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q110 _ q140
   have q142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30720000 q72 _ q82 q24 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30720000 _ _ q29 q24
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4810363381760000 30720000 q24)))
   have q143 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q100 _ q142
   let q144 := q139 + (q135 + q66)
   have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q144 _ q143
   let q146 := q100 + (q35 + (q82 + (OAI.NumberTheory.HeckeWeil.Money.scale 4810363412480000 q24 + q29))) + q144
   have q147 := OAI.NumberTheory.HeckeWeil.Money.payScale 10240000 3 (q110 + q144) q146 q24 q145
   have q148 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q14 3)
   have q149 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q141 q147 q148
   have q150 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4810363371520000 _ _ q82 q24 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4810363371520000 _ _ q29 q24
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 4810363371520000 q24)))
   have q151 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q100 _ q150
   have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q144 _ q151
   let q153 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q24 + q29
   let q154 := q82 + q153
   let q155 := q100 + (q35 + q154)
   have q156 := OAI.NumberTheory.HeckeWeil.Money.payScale 1202590842880000 4 (q155 + q144) q146 q24 q152
   have q157 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q139 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1202590842880000 q135 _ q66 q62 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1202590842880000 q63 _ q134 q62
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1202590842880000 1202590842880000 q62)))
   have q158 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q155 _ q157
   have q159 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q14 4)
   have q160 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q156 q158 q159
   have q161 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q149 q160
   have q162 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q100 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 _ q35 q154 q34 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 _ _ _ q34
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10240000 q34)))
   let q163 := q134 + OAI.NumberTheory.HeckeWeil.Money.scale 2405181685760000 q62
   let q164 := q163 + q66
   have q165 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q139 + q164) _ q162
   have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q139 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 q66 _ q163 q65 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 _ _ _ q65
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10240000 10240000 q65)))
   let q167 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q34
   let q168 := q167 + OAI.NumberTheory.HeckeWeil.Money.scale 8517051737228760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q169 := q100 + (q168 + q154)
   have q170 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q169 _ q166
   have q171 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (log_exp q34)
   have q172 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q165 q170 q171
   have q173 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q100 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 9620726661120000 _ q168 q154 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 9620726661120000 _ _ q167 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507431010567640000 9620726661120000 _)))
   let q174 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q65
   let q175 := q139 + (q163 + (q174 + (OAI.NumberTheory.HeckeWeil.Money.scale 4810363330560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))
   have q176 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q175 _ q173
   let q177 := q167 + OAI.NumberTheory.HeckeWeil.Money.scale 8507431010567640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q178 := q100 + (q177 + q154)
   have q179 := OAI.NumberTheory.HeckeWeil.Money.payScale 4810363330560000 2 (q178 + q175) (q169 + q175) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q176
   have q180 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4810363330560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q181 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4810363330560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q180
   have q182 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q174 _ q181
   have q183 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q163 _ q182
   have q184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q139 _ q183
   have q185 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q169 _ q184
   have q186 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q179 q185
   have q187 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4810363330560000 4810363330560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   have q188 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q187
   have q189 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q174 _ q188
   have q190 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q163 _ q189
   have q191 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q139 _ q190
   have q192 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q178 _ q191
   have q193 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q186 q192 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl))
   let q194 := q163 + (q174 + (OAI.NumberTheory.HeckeWeil.Money.scale 9620726661120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
   have q195 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q194 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 _ _ q116 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 _ q51 q138 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10240000 _)))
   have q196 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q178 _ q195
   have q197 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 _ _ q178 q45 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 _ _ _ q45
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 q50 q116 _ q45 q107))) q196
   have q198 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10240000 10240000 q48
   have q199 := OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 q49 (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q48) q46 q48 q198
   let q200 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (Nat.cast N)) + q138
   have q201 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q200 _ q199
   have q202 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q194 _ q201
   have q203 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q178 _ q202
   have q204 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 (exp_pos q27)
   have q205 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q14 4
   have q206 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q14
   have q207 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 3
   have q208 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q206 q207
   have q209 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q14 3
   have q210 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q208 q209
   have q211 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q205 q210
   have q212 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q211
   have q213 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast N)
   have q214 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q212 q213
   have q215 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q214 hN
   have q216 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (exp_pos q34) q215
   have q217 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q204 q216
   have q218 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q217
   have q219 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q197 q203 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q218)
   have q220 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q193 q219
   have q221 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q172 q220
   have q222 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q161 q221
   have q223 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q131 q222
   have q224 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q50 + q200 + q194) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 _ _ q100 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 _ q154 q177 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 q32 q82 q153 _ q71)))
   have q225 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q224 q203
   have q226 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q137 _ q113
   have q227 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (Nat.cast N))) _ q226
   have q228 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q50 _ q227
   have q229 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q194 _ q228
   let q230 := q32 + q153
   let q231 := q177 + q230
   let q232 := q100 + q231
   have q233 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q232 _ q229
   have q234 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
   have q235 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
   have q236 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q235 q206
   have q237 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q236 (@large X S qi1 n G)
   have q238 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q234 q237
   have q239 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q14) q238
   have q240 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q239 q217
   have q241 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q240
   have q242 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q225 q233 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q241)
   have q243 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q231 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5880663634809752756 _ q39 q99 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5880663634809752756 _ _ q38 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1202590842880000 5880663634809752756 _)))
   let q244 := q54 + q137
   let q245 := q50 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (Nat.cast N)) + q244)
   let q246 := q245 + q194
   have q247 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q246 _ q243
   let q248 := OAI.NumberTheory.HeckeWeil.Money.scale 1202590842880000 1 + q38 + q99
   let q249 := q248 + q231 + q246
   have q250 := OAI.NumberTheory.HeckeWeil.Money.payScale 848458178446076 6931 q249 (q232 + q246) 1 q247
   have q251 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q248 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8484581784460760000 q177 _ q230 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8484581784460760000 _ _ q167 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507431010567640000 8484581784460760000 _)))
   have q252 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q246 _ q251
   let q253 := q248 + (q167 + OAI.NumberTheory.HeckeWeil.Money.scale 16992012795028400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q230) + q246
   have q254 := OAI.NumberTheory.HeckeWeil.Money.payScale 848458178446076 10000 q249 q253 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q252
   have q255 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q250 q254 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
   have q256 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q242 q255
   have q257 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8506920144058070000 8485092650970330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q258 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q167 _ q257
   have q259 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q230 _ q258
   have q260 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q248 _ q259
   have q261 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q246 _ q260
   let q262 := q167 + OAI.NumberTheory.HeckeWeil.Money.scale 8506920144058070000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q230
   let q263 := q248 + q262 + q246
   have q264 := OAI.NumberTheory.HeckeWeil.Money.payScale 848509265097033 10000 q263 q253 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q261
   have q265 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1202590842880000 5881866225652632756 1
   have q266 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q265
   have q267 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q99 _ q266
   have q268 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q262 _ q267
   have q269 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q246 _ q268
   let q270 := OAI.NumberTheory.HeckeWeil.Money.scale 5883068816495512756 1 + q38 + q99
   let q271 := q270 + q262 + q246
   have q272 := OAI.NumberTheory.HeckeWeil.Money.payScale 848509265097033 6932 q263 q271 1 q269
   have q273 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q264 q272 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q274 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8484581784460760000 22338359597310000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q275 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q167 _ q274
   have q276 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q230 _ q275
   have q277 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q270 _ q276
   have q278 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q246 _ q277
   let q279 := q167 + OAI.NumberTheory.HeckeWeil.Money.scale 8484581784460760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q280 := q270 + (q279 + q230)
   let q281 := q280 + q246
   have q282 := OAI.NumberTheory.HeckeWeil.Money.payScale 1174405110000 19021 q281 q271 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q278
   have q283 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9620726661120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q180
   have q284 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q174 _ q283
   have q285 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q163 _ q284
   have q286 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q245 _ q285
   have q287 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q280 _ q286
   have q288 := OAI.NumberTheory.HeckeWeil.Money.payScale 1174405110000 4096 q281 (q280 + (q245 + (q163 + (q174 + (OAI.NumberTheory.HeckeWeil.Money.scale 9620726661120000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4810363330560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q287
   have q289 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
   have q290 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q282 q288 q289
   have q291 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10240000 10240000 q65
   have q292 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9620726661120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4810363330560000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q291
   have q293 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q163 _ q292
   have q294 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q245 _ q293
   have q295 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q280 _ q294
   have q296 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q163 + (OAI.NumberTheory.HeckeWeil.Money.scale 10240000 q65 + (OAI.NumberTheory.HeckeWeil.Money.scale 9620726661120000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4810363330560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 _ _ q50 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 _ q51 q244 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10240000 _)))
   have q297 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q280 _ q296
   have q298 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ (exp_pos q34) q215
   have q299 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q295 q297 q298
   have q300 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q290 q299
   have q301 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q273 q300
   have q302 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q256 q301
   let q303 := q50 + (q51 + q244)
   have q304 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q303 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4810363330560000 q66 _ q163 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4810363330560000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4810363330560000 _ _ _ _ q187)))
   have q305 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q280 _ q304
   have q306 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 4810363330560000 q24
   have q307 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ q306
   have q308 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q32 _ q307
   have q309 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q279 _ q308
   have q310 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q270 _ q309
   have q311 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q303 + q164) _ q310
   have q312 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q234 q237
   have q313 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q305 q311 q312
   have q314 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q164 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 q58 _ q50 q56 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 _ q244 q51 q56
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 q57 q137 q54 q56 q120)))
   let q315 := q32 + (OAI.NumberTheory.HeckeWeil.Money.scale 4810363371520000 q24 + q29)
   let q316 := q270 + (q279 + q315)
   have q317 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q316 _ q314
   have q318 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q270 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 q279 _ q315 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 _ _ q167 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8484581784460760000 10240000 _)))
   let q319 := q59 + q164
   have q320 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q319 _ q318
   let q321 := q270 + (q167 + OAI.NumberTheory.HeckeWeil.Money.scale 8484581784471000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q315)
   have q322 := OAI.NumberTheory.HeckeWeil.Money.payScale 10240000 1 (q316 + q319) (q321 + q319) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q320
   have q323 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q321 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 q164 _ q59 q60 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 q163 _ q66 q60
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 q134 q61 _ q60 q132)))
   have q324 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q322 q323
   have q325 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q37
   have q326 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q325 1
   let q328 := rexp q55
   let q329 := log q328
   let q331 := OAI.NumberTheory.HeckeWeil.Money.scale 3 q24
   let q333 := log (rexp q37)
   let q338 := log (q328 * rexp q37)
   let q345 := q60 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 20 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q347 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q329
   let q348 := OAI.NumberTheory.HeckeWeil.Money.scale 10485760000 q60 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q333
   have q349 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q348 _ q347
   let q350 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q338
   let q351 := q350 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))
   let q352 := q351 + (OAI.NumberTheory.HeckeWeil.Money.scale 31457280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 31457280000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
   have q353 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q352 _ q349
   let q354 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q37
   let q355 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 31457280000 q24
   let q356 := OAI.NumberTheory.HeckeWeil.Money.scale 100080642370000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q355
   have q357 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 69231025374596 1 + (q354 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q55) + q356) _ q353
   have q358 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q55
   have q359 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q354 _ q358
   have q360 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 69231025374596 1) _ q359
   have q361 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q356 _ q360
   let q362 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q329
   let q363 := q362 + q348 + q352
   have q364 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q363 _ q361
   have q367 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 31457280000 q24
   have q368 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log 1)) _ q367
   have q369 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100080642370000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q368
   let q370 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q55
   let q371 := OAI.NumberTheory.HeckeWeil.Money.scale 69231025374596 1 + (q354 + q370)
   have q372 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q371 _ q369
   have q373 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q363 _ q372
   let q374 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q24
   let q375 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log 1) + q374
   let q376 := OAI.NumberTheory.HeckeWeil.Money.scale 100080642370000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q375
   let q377 := q371 + q376
   let q378 := q371 + q356
   have q379 := OAI.NumberTheory.HeckeWeil.Money.payScale 10485760000 3 (q377 + q363) (q378 + q363) q24 q373
   have q380 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q352 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10485760000 q348 _ q362 q60 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10485760000 _ _ _ q60
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10485760000 10485760000 q60)))
   have q381 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q377 _ q380
   have q383 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q333
   let q384 := OAI.NumberTheory.HeckeWeil.Money.scale 20971520000 q60
   have q385 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q384 _ q383
   have q386 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q362 _ q385
   have q387 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q352 _ q386
   have q388 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q377 _ q387
   have q389 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20000 10000 q37
   have q390 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q370 _ q389
   have q391 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 69231025374596 1) _ q390
   have q392 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q391
   let q393 := q384 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q333
   let q394 := q362 + q393
   let q395 := q394 + q352
   have q396 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q395 _ q392
   have q401 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (log 1)
   have q402 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q374 _ q401
   have q403 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100080642370000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q402
   let q404 := OAI.NumberTheory.HeckeWeil.Money.scale 30000 q37 + q370
   let q405 := OAI.NumberTheory.HeckeWeil.Money.scale 69231025374596 1 + q404
   have q406 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q405 _ q403
   have q407 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q395 _ q406
   have q409 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100080642370000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q410 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log 1) + q374) _ q409
   have q411 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q405 _ q410
   have q412 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q395 _ q411
   have q413 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q412
   have q414 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q395 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q405 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q375 _ _ _ q402))) q413
   have q415 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))
   have q416 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q350 _ q415
   have q417 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 31457280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 31457280000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q416
   have q418 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q394 _ q417
   let q419 := q405 + (OAI.NumberTheory.HeckeWeil.Money.scale 100080642380000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q375)
   have q420 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q419 _ q418
   have q423 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100017727820000 62914560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q424 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q375 _ q423
   have q425 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q405 _ q424
   let q426 := q350 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))
   let q427 := q394 + (q426 + (OAI.NumberTheory.HeckeWeil.Money.scale 31457280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
   have q428 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q427 _ q425
   let q429 := OAI.NumberTheory.HeckeWeil.Money.scale 100017727820000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q375
   let q430 := q405 + q429
   have q431 := OAI.NumberTheory.HeckeWeil.Money.payScale 31457280000 2 (q430 + q427) (q419 + q427) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q428
   have q432 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 31457280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q433 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 31457280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q432
   have q434 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q426 _ q433
   have q435 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q394 _ q434
   have q436 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q419 _ q435
   have q437 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q431 q436
   have q438 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 31457280000 31457280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   have q439 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q438
   have q440 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q426 _ q439
   have q441 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q394 _ q440
   have q442 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q430 _ q441
   have q444 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q338
   have q445 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))) _ q444
   have q446 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 62914560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q445
   have q447 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q394 _ q446
   have q448 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q430 _ q447
   have q449 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q393 _ q347
   let q450 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q338
   let q451 := q450 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))
   let q452 := q451 + (OAI.NumberTheory.HeckeWeil.Money.scale 62914560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
   have q453 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q452 _ q449
   have q454 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q430 _ q453
   let q455 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q329
   have q456 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q455 _ q385
   have q457 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q452 _ q456
   have q458 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q430 _ q457
   have q459 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q454 q458
   let q464 := q455 + (q384 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q333)
   let q465 := q464 + q452
   have q466 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q465 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 69220539614596 _ q405 q429 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 69220539614596 _ _ q404 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10485760000 69220539614596 _)))
   let q467 := OAI.NumberTheory.HeckeWeil.Money.scale 10485760000 1 + q404
   let q468 := q467 + q429 + q465
   have q469 := OAI.NumberTheory.HeckeWeil.Money.payScale 9987092716 6931 q468 (q430 + q465) 1 q466
   have q470 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q465 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 99870927160000 q429 _ q467 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 99870927160000 _ _ q375 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100017727820000 99870927160000 _)))
   let q471 := q467 + (OAI.NumberTheory.HeckeWeil.Money.scale 199888654980000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q375) + q465
   have q472 := OAI.NumberTheory.HeckeWeil.Money.payScale 9987092716 10000 q468 q471 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q470
   have q474 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100017008450000 99871646530000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q475 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q375 _ q474
   have q476 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q467 _ q475
   have q477 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q465 _ q476
   let q478 := OAI.NumberTheory.HeckeWeil.Money.scale 100017008450000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q375
   let q479 := q467 + q478 + q465
   have q480 := OAI.NumberTheory.HeckeWeil.Money.payScale 9987164653 10000 q479 q471 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q477
   have q481 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q465 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 69231025374596 q467 _ q478 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 69231025374596 _ _ q404 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10485760000 69231025374596 _)))
   let q482 := OAI.NumberTheory.HeckeWeil.Money.scale 69241511134596 1 + q404
   let q483 := q482 + q478 + q465
   have q484 := OAI.NumberTheory.HeckeWeil.Money.payScale 9987164653 6932 q479 q483 1 q481
   have q486 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q465 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 146081280000 _ q478 q482 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 146081280000 _ _ q375 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 99870927170000 146081280000 _)))
   let q487 := q482 + (OAI.NumberTheory.HeckeWeil.Money.scale 99870927170000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q375)
   let q488 := q487 + q465
   have q489 := OAI.NumberTheory.HeckeWeil.Money.payScale 7680000 19021 q488 q483 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q486
   have q490 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q487 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 31457280000 q452 _ q464 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 31457280000 _ _ q451 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 31457280000 _ _ _ _ q432)))
   have q491 := OAI.NumberTheory.HeckeWeil.Money.payScale 7680000 4096 q488 (q487 + (q464 + (q451 + (OAI.NumberTheory.HeckeWeil.Money.scale 62914560000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 31457280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q490
   have q495 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q450 _ q415
   let q496 := q450 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))
   have q497 := OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q496 q451 (OAI.NumberTheory.HeckeWeil.Money.scale 62914560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 31457280000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)) q495
   have q498 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q464 _ q497
   have q499 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q487 _ q498
   have q500 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))) _ q444
   have q501 := OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q496 q351 (OAI.NumberTheory.HeckeWeil.Money.scale 62914560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 31457280000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) q338 q500
   have q502 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q464 _ q501
   have q503 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q487 _ q502
   have q505 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q487 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 31457280000 q352 _ q464 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 31457280000 _ _ q351 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 31457280000 _ _ _ _ q438)))
   have q508 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q352 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10485760000 q348 _ q455 q60 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10485760000 _ q384 _ q60
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10485760000 10485760000 q60)))
   let q509 := q405 + q356
   have q510 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q509 _ q508
   have q511 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 69231025374596 10485760000 1
   have q512 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q404 _ q511
   have q513 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q356 _ q512
   let q514 := q464 + q352
   have q515 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q514 _ q513
   have q516 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q510 q515
   have q517 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q514 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 209715200000 _ q356 q482 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 209715200000 _ _ q355 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 99870927170000 209715200000 _)))
   let q518 := q482 + (OAI.NumberTheory.HeckeWeil.Money.scale 99870927170000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q355) + q514
   have q519 := OAI.NumberTheory.HeckeWeil.Money.payScale 10485760000 20 q518 (q482 + q356 + q514) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q517
   have q520 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q519
   have q521 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q516 q520
   let q522 := q455 + q348 + q352
   have q523 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 1048576 (q509 + q522) q518 q345 q521
   have q524 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30000 10000 q37
   have q525 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q370 _ q524
   have q526 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 69231025374596 1) _ q525
   have q527 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q356 _ q526
   have q528 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q522 _ q527
   have q530 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20000 20000 q37
   have q531 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q370 _ q530
   have q532 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 69231025374596 1) _ q531
   have q533 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q356 _ q532
   have q534 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q522 _ q533
   have q535 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 2 (q378 + q522) (OAI.NumberTheory.HeckeWeil.Money.scale 69231025374596 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 40000 q37 + q370) + q356 + q522) q37 q534
   have q543 := fun (q327 : q329 = q55) (q330 : q60 = q331) (q332 : q333 = q37) (q334 : log 1 = 0) (q335 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) = log 1 + -log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     (q336 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     (q337 : q338 = q329 + q333) (q339 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     (q340 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q341 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q342 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) < q338)
     (q343 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) ≤ q24) (q344 : OAI.NumberTheory.HeckeWeil.Money.scale 1048576 q345 ≤ q37) => have q365 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q327 :);
     have q366 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q357 q364 q365 :); have q382 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q379 q381 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q330) :);
     have q397 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q332 :); have q398 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q388 q396 q397 :); have q399 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q382 q398 :);
     have q400 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q366 q399 :); have q408 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q407
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q334) :); have q421 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q414 q420 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q335) :);
     have q422 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q408 q421 :); have q443 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q437 q442 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q336) :);
     have q460 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q448 q459 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q338 _ q337) :); have q461 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q443 q460 :);
     have q462 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q422 q461 :); have q463 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q400 q462 :); have q473 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q469 q472 q339 :);
     have q485 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q480 q484 q340 :); have q492 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q489 q491 q341 :);
     have q493 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q485 q492 :); have q494 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q473 q493 :); have q504 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q499 q503 q342 :);
     have q506 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q505 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 31457280000 q487 _ _ q24 (@OAI.NumberTheory.HeckeWeil.Money.payRight 31457280000 _ _ q482 q24
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 31457280000 q375 q355 _ q24 q368))) q343 :); have q507 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q504 q506 :);
     have q529 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q523 q528 q344 :); have q541 := (fun (q346 : OAI.NumberTheory.HeckeWeil.Money.scale 2 q37 ≤ -q55) => have q536 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q535
     (@OAI.NumberTheory.HeckeWeil.Money.payNeg 10000 _ _ q55 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q378 q522 q55 q361)) q346 :); have q537 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q529 q536 :);
     have q538 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q507 q537 :); have q539 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q494 q538 :); have q540 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q463 q539 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q540 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q541 :)
   have q544 := OAI.NumberTheory.HeckeWeil.Money.LogConst.ratLog 0 1
   have q545 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl
   have q546 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ (exp_pos q55) (exp_pos q37)
   have q547 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q546
   have q548 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 0 1
   have q549 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q14 3
   have q550 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 2
   have q551 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q206 q550
   have q552 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q14 2
   have q553 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q551 q552
   have q554 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q549 q553
   have q555 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q554
   have q556 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (rexp q15) 2
   have q557 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q14 2
   have q558 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
   have q559 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q206 q558
   have q560 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q14 1
   have q561 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q559 q560
   have q562 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q557 q561
   have q563 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q562
   have q564 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q563
   have q565 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q564 q558
   have q566 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q28 1
   have q567 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q565 q566
   have q568 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q556 q567
   have q569 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q213 q568
   have q570 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast N) q44
   have q571 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q569 q570
   have q572 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q31
   have q573 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q571 q572
   have q574 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q47 q31
   have q575 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q573 q574
   have q576 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv _ q14) q575
   have q577 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q576
   have q578 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q577
   have q579 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q555 q578
   have q580 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (rexp q37) q328
   have q581 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q579 q580
   have q582 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv 1 2
   have q583 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q558
   have q584 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 1 0
   have q585 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q583 q584
   have q586 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q585
   have q587 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)
   have q588 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q586 q587
   have q589 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q582 q588
   have q590 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q581 q589
   have q594 := OAI.NumberTheory.HeckeWeil.Money.DB.oddSame q14 1
   have q595 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q594 q238
   have q596 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ q325 20 q595
   have q601 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1202590842880000 1202590842880000 q62
   have q602 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q61 _ q601
   have q603 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q66 _ q602
   have q604 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _ q603
   let q605 := q168 + q315
   let q606 := q100 + q605
   have q607 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q606 _ q604
   have q608 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q605 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1202590842880000 q39 _ q99 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1202590842880000 _ _ q38 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5881866225652632756 1202590842880000 _)))
   let q609 := q59 + (q61 + OAI.NumberTheory.HeckeWeil.Money.scale 2405181685760000 q62 + q66)
   have q610 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q609 _ q608
   have q611 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q607 q610
   have q612 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q270 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 32469952757760000 _ q168 q315 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 32469952757760000 _ _ q167 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8484581784471000000 32469952757760000 _)))
   have q613 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q609 _ q612
   let q614 := q321 + q609
   have q615 := OAI.NumberTheory.HeckeWeil.Money.payScale 1202590842880000 27 q614 (q270 + q605 + q609) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q613
   have q616 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q615
   have q617 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q611 q616
   have q618 := OAI.NumberTheory.HeckeWeil.Money.payScale 8960000 134217728 (q606 + q68) q614 (q62 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 27 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q617
   have q619 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q100 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8960000 q168 _ q315 q34 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8960000 q167 _ _ q34
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8960000 q34)))
   have q620 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q68 _ q619
   have q621 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q34
   have q622 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 4 q238
   have q623 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ q621 27 q622
   have q624 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q618 q620 q623
   have q625 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1280000 1280000 q37
   have q626 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5881866225652632756 1) _ q625
   have q627 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q626
   let q628 := OAI.NumberTheory.HeckeWeil.Money.scale 8960000 q34 + OAI.NumberTheory.HeckeWeil.Money.scale 8517051737228760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q315
   have q629 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q628 _ q627
   have q630 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q68 _ q629
   let q632 := log q26
   let q633 := OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q632
   have q636 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q26
   have q637 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q636 4
   have q642 := fun (q631 : q633 < q60) (q634 : 0 < q37) => have q640 := (fun (q635 : q37 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 16 q26) => have q638 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q325 _
     (OAI.NumberTheory.HeckeWeil.Money.scale 16 q26) _ q637 q634 q635 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q638 q631 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q640 :)
   have q651 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q632
   have q652 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q60) _ q651
   have q653 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q652
   let q654 := OAI.NumberTheory.HeckeWeil.Money.scale 122880000 q24
   let q655 := OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 750830120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q654)
   have q656 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q655 _ q653
   have q657 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 122880000 81920000 q24
   have q658 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 750830120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q657
   have q659 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1) _ q658
   let q660 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q632
   let q661 := q660 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q60 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
   have q662 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q661 _ q659
   let q663 := q655 + q661
   let q664 := OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 750830120000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 q24) + q661
   have q665 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 q663 q664 q24 q662
   have q668 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 81920000 122880000 q24
   have q669 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 750830120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q668
   have q670 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1) _ q669
   have q671 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q661 _ q670
   let q672 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q24
   let q673 := OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 750830120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q672)
   have q674 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 3 (q673 + q661) q664 q24 q671
   have q675 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q60
   have q676 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q660 _ q675
   have q677 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q676
   have q678 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q673 _ q677
   have q681 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 750748200000 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q682 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q672 _ q681
   have q683 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1) _ q682
   let q684 := q660 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q60
   let q685 := q684 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
   have q686 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q685 _ q683
   let q687 := OAI.NumberTheory.HeckeWeil.Money.scale 750748200000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q672
   let q688 := OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + q687
   have q689 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (q688 + q685) (q673 + q685) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q686
   have q690 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q691 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q690
   have q692 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q684 _ q691
   have q693 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q673 _ q692
   have q694 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q689 q693
   have q695 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   have q696 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q695
   have q697 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q684 _ q696
   have q698 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q688 _ q697
   let q700 := q684 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
   let q701 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q687 + q700
   have q702 := OAI.NumberTheory.HeckeWeil.Money.payScale 75066628 6931 q701 (q688 + q700) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 520286798668 _ q688 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 520286798668 _ _ q687 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 520286798668 _)))
   have q703 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 750748200000 750666280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q704 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q672 _ q703
   have q705 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q704
   have q706 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q700 _ q705
   let q707 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1501414480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q672) + q700
   have q708 := OAI.NumberTheory.HeckeWeil.Money.payScale 75066628 10000 q701 q707 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q706
   have q712 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 750856490000 750557990000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q713 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q672 _ q712
   have q714 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q713
   have q715 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q700 _ q714
   let q716 := OAI.NumberTheory.HeckeWeil.Money.scale 750856490000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q672
   let q717 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q716 + q700
   have q718 := OAI.NumberTheory.HeckeWeil.Money.payScale 75055799 10000 q717 q707 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q715
   let q719 := OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + q716 + q700
   have q720 := OAI.NumberTheory.HeckeWeil.Money.payScale 75055799 6932 q717 q719 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 520286798668 _ _ q700 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 520286798668 _ _ q716 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 520286798668 _)))
   have q722 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 750666280000 190210000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q723 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q672 _ q722
   have q724 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1) _ q723
   have q725 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q700 _ q724
   let q726 := OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 750666280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q672)
   let q727 := q726 + q700
   have q728 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 19021 q727 q719 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q725
   have q729 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 4096 q727 (q726 + (q684 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q700 _ q726 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q684 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ q690)))
   have q732 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 81920000 40960000 q24
   have q733 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 750666280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q732
   have q734 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1) _ q733
   have q735 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q684 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q734
   have q737 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 750666280000 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q738 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q654 _ q737
   have q739 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1) _ q738
   have q740 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q661 _ q739
   let q741 := OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 750666280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q654)
   have q742 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 4 (q741 + q661) q663 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q740
   have q743 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q742 q656
   have q750 := fun (q643 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) ≤ q24) (q644 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q645 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     (q646 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
     (q647 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q648 : q60 = q331)
     (q649 : q632 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q24) => have q666 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q649 :); have q667 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q656 q665 q666 :);
     have q679 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q674 q678 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q648) :); have q680 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q667 q679 :);
     have q699 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q694 q698 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q645) :); have q709 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q702 q708 q647 :);
     have q710 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q699 q709 :); have q711 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q680 q710 :); have q721 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q718 q720 q646 :);
     have q730 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q728 q729 q644 :); have q731 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q721 q730 :); have q736 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q726 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q684 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ _ _ q695))) q735 q643 :); have q748 := (fun
     (q650 : q60 ≤ q633) => have q744 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q661 _ _ q60 q677) q743 q650 :);
     have q745 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q736 q744 :); have q746 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q731 q745 :); have q747 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q711 q746 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q747 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q748 :)
   have q751 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q750 q312 q289 q545 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q14 3)
     (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q14 2)
   have q752 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q642 q751 q595
   have q753 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1280000 16 _ _ q26 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ q68 q26
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q42 q100 _ q26 q81))) q630 q752
   have q754 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q42 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1280000 _ q35 q315 q34 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1280000 _ _ _ q34
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8960000 1280000 q34)))
   have q755 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q68 _ q754
   have q763 := fun (q756 : q60 < q62) (q757 : 0 < q34) => have q761 := (fun (q758 : q34 ≤ q37) => have q759 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q621 _ _ _ q325 q757 q758 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q759 q756 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q761 :)
   have q772 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q60
   have q773 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q62) _ q772
   have q774 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q773
   let q775 := OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 163840000 q24)
   have q776 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q775 _ q774
   have q777 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 163840000 122880000 q24
   have q778 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q777
   have q779 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1) _ q778
   let q780 := q134 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q62 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
   have q781 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q780 _ q779
   let q782 := OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 q24) + q780
   have q783 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 3 (q775 + q780) q782 q24 q781
   have q786 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 122880000 163840000 q24
   have q787 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q786
   have q788 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1) _ q787
   have q789 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q780 _ q788
   let q790 := OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q654)
   have q791 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 4 (q790 + q780) q782 q24 q789
   have q792 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q62
   have q793 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q134 _ q792
   have q794 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q793
   have q795 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q790 _ q794
   have q798 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1886323240000 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q799 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q654 _ q798
   have q800 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1) _ q799
   let q801 := q134 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q62
   let q802 := q801 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
   have q803 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q802 _ q800
   let q804 := OAI.NumberTheory.HeckeWeil.Money.scale 1886323240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q654
   let q805 := OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + q804
   have q806 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (q805 + q802) (q790 + q802) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q803
   have q807 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q806 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q802 _ q790 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q801 _ q691))
   let q809 := q801 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
   let q810 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q804 + q809
   have q811 := OAI.NumberTheory.HeckeWeil.Money.payScale 188640516 6931 q810 (q805 + q809) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1307467416396 _ q805 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1307467416396 _ _ q804 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1307467416396 _)))
   have q812 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1886323240000 1886405160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q813 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q654 _ q812
   have q814 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q813
   have q815 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q809 _ q814
   let q816 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3772728400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q654) + q809
   have q817 := OAI.NumberTheory.HeckeWeil.Money.payScale 188640516 10000 q810 q816 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q815
   have q821 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1886595370000 1886133030000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q822 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q654 _ q821
   have q823 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q822
   have q824 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q809 _ q823
   let q825 := OAI.NumberTheory.HeckeWeil.Money.scale 1886595370000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q654
   let q826 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q825 + q809
   have q827 := OAI.NumberTheory.HeckeWeil.Money.payScale 188613303 10000 q826 q816 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q824
   let q828 := OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + q825 + q809
   have q829 := OAI.NumberTheory.HeckeWeil.Money.payScale 188613303 6932 q826 q828 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1307467416396 _ _ q809 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1307467416396 _ _ q825 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1307467416396 _)))
   have q831 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1886405160000 190210000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q832 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q654 _ q831
   have q833 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1) _ q832
   have q834 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q809 _ q833
   let q835 := q790 + q809
   have q836 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 19021 q835 q828 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q834
   have q837 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 4096 q835 (q790 + (q801 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q809 _ q790 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q801 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ q690)))
   have q840 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 122880000 40960000 q24
   have q841 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q840
   have q842 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1) _ q841
   have q843 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q801 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q842
   have q850 := fun (q764 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) ≤ q24) (q765 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q766 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     (q767 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
     (q768 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q769 : q62 = OAI.NumberTheory.HeckeWeil.Money.scale 4 q24)
     (q770 : q60 = q331) => have q784 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q770 :); have q785 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q776 q783 q784 :);
     have q796 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q791 q795 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q769) :); have q797 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q785 q796 :);
     have q808 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q807 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q802 _ q805 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q801 _ q696))
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q766) :); have q818 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q811 q817 q768 :); have q819 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q808 q818 :);
     have q820 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q797 q819 :); have q830 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q827 q829 q767 :);
     have q838 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q836 q837 q765 :); have q839 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q830 q838 :); have q844 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q790 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q801 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ _ _ q695))) q843 q764 :); have q848 := (fun
     (q771 : q62 ≤ q60) => have q845 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q844 (@OAI.NumberTheory.HeckeWeil.Money.payLe 40960000 _ _ _ q62 q60
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q780 _ q775 q62 q794) q776 q771) :); have q846 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q839 q845 :);
     have q847 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q820 q846 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q847 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q848 :)
   have q851 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q850 q312 q289 q545 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q14 4)
     (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q14 3)
   have q852 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q763 q851 q622
   have q853 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q630 q755 q852
   have q854 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q753 q853
   have q855 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q624 q854
   have q859 := fun (q23 : ¬rexp (q14 ^ 3) * rexp (-(Nat.cast N * rexp q15 ^ 2 / q14)) ≤ 1 / 2) => have q591 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q590 q23 :);
     have q592 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q591 :); have q593 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q548 q592 :); have q597 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q543 (log_exp q55)
     (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q14 3) (log_exp q37) log_one q544 q545 q547 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q289 q593 q312 q596 :);
     have q598 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.left q55) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q37) _ q326 (OAI.NumberTheory.HeckeWeil.Money.DB.negGt _ q240) q597 :);
     have q599 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q317 q324 q598 :); have q600 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q313 q599 :); have q856 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q600 q855 :);
     have q857 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q302 q856 :); have q858 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q223 q857 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q858 :)
   have q860 := World.Gauss.mono q22 (Classical.byContradiction q859)
   exact Eq.mpr (id q13) q860)

private lemma unit_rel (N : ℕ) (hN : exp (G.L^4) ≤ N) : IsUnit (G.rel t x N univ) :=
  (near_one ht N hN).isUnit_one (by norm_num) (fun _ => by (set_option backward.isDefEq.respectTransparency false in
                                                            rename_i qi1 _ _
                                                            have q2 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ (exp_pos (-G.L ^ 4)) (exp_pos (-G.L ^ 4))
                                                            have q3 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN G.L 4
                                                            have q4 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr G.L
                                                            have q5 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 3
                                                            have q6 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q4 q5
                                                            have q7 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat G.L 3
                                                            have q8 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q6 q7
                                                            have q9 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q3 q8
                                                            have q10 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q9
                                                            have q11 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q10
                                                            have q12 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q11 q11
                                                            have q13 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_lt _ (ρ G) _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0) q12
                                                            have q17 := fun (q1 : ¬0 < ρ G) => have q14 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q13 q1 :); have q15 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q14 :);
                                                              (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q2 q15 :)
                                                            exact Classical.byContradiction q17))

private lemma unit_burst (N : ℕ) (hN : exp (G.L^4) ≤ N) :
    IsUnit (t.form N (G.burst N univ)) := by
  rw [form_burst ht]
  exact ((self_unit ht).pow _).mul (unit_rel ht N hN)

private lemma quotient (N : ℕ) (hN : exp (G.L^4) ≤ N) (s : Finset S) :
    t.form N (G.burst N s) * (t.form N (G.burst N univ))⁻¹ =
      G.rel t x N s * (G.rel t x N univ)⁻¹ := by
  apply (unit_burst ht N hN).mul_left_cancel
  rw [mul_left_comm, cancel (unit_burst ht N hN), mul_one, form_burst ht, form_burst ht,
    mul_assoc, mul_left_comm (G.rel t x N univ), cancel (unit_rel ht N hN), mul_one]

private lemma cutoff_error (N : ℕ) (hN : exp (G.L^4) ≤ N)
    (b : ℝ) (hb : 0 ≤ b)
    (s : Finset S) (hs : ∀ y, dist (G.pos x) (G.pos y) ≤ b → (x ∈ s ↔ y ∈ s))
    [DecidableEq S] :
    G.w.Gauss (fun _ => G.ρ)
      ((if x ∈ s then 1 else 0) - t.form N (G.burst N s) * (t.form N (G.burst N univ))⁻¹)
      (exp (G.L^3) * exp (-(N * b^2 / G.L)) * 2) := by
  have hd : G.w.Gauss (fun _ => G.ρ) (G.rel t x N univ)⁻¹ 2 := by
    convert (near_one ht N hN).inv_one (by norm_num) using 1
    norm_num
  rw [quotient ht N hN]
  split
  · rename_i hx
    rw [← cancel (unit_rel ht N hN), ← sub_mul,
      show G.rel t x N univ - G.rel t x N s = G.rel t x N sᶜ from
        sub_eq_iff_eq_add.mpr (sum_compl_add_sum _ _).symm]
    exact (gauss_rel ht N sᶜ b hb (by simpa) (fun y hy => le_of_not_gt fun h =>
      mem_compl.mp hy ((hs y h.le).mp hx))).mul hd
  · rename_i hx
    rw [zero_sub]
    exact ((gauss_rel ht N s b hb hx (fun y hy => le_of_not_gt fun h =>
      hx ((hs y h.le).mpr hy))).mul hd).neg

omit ht

set_option maxHeartbeats 4000000 in
lemma cutoff (G : ArrayData X S n) : G.Cutoff where
  unit ht N hN := unit_burst ht N hN
  approx := by
    (set_option maxRecDepth 20000 in set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q8 := G.L
     let q9 := q8 ^ 4
     have q22 := @IsStrictOrderedRing.toMulPosStrictMono _ _ _ instIsStrictOrderedRing
     let q25 := q8 ^ 4
     let q26 := -q25
     have q27 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ (exp_pos q26) (exp_pos q26)
     have q28 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q8 4
     have q29 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 3
     have q30 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8) q29
     have q31 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q8 3
     have q32 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q30 q31
     have q33 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q28 q32
     have q34 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q33
     have q35 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q34
     have q36 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q35 q35
     have q37 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_lt _ (ρ G) _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0) q36
     have q41 := fun (q24 : ¬0 < ρ G) => have q38 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q37 q24 :); have q39 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q38 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q27 q39 :)
     have q43 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q44 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q51 := q8 ^ 3
     let q52 := OAI.NumberTheory.HeckeWeil.Money.scale 745580 q51
     let q61 := q26 + q26
     let q67 := q8 ^ 5
     let q68 := OAI.NumberTheory.HeckeWeil.Money.scale 5964640 q67
     let q69 := q68 + (OAI.NumberTheory.HeckeWeil.Money.scale 761964 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 8192 (log 1))
     let q70 := log q8
     let q82 := log q8⁻¹
     let q91 := log (rexp q51)
     let q98 := log q67
     let q100 := log (q8 ^ 10)
     have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 122880 8192 q70
     have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8192 8192 q82
     have q175 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (log_inv q8)
     have q222 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (log_exp q51)
     let q225 := OAI.NumberTheory.HeckeWeil.Money.scale 1491160 q51
     have q234 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q8 5)
     have q245 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8192 8192 q100
     have q251 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q8 10)
     have q255 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8192 (log 1)
     have q256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 761964 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q255
     have q257 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q68 _ q256
     have q262 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ log_one
     have q264 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 532588 229376 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q265 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q264
     have q266 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q68 _ q265
     let q271 := q68 + (OAI.NumberTheory.HeckeWeil.Money.scale 532588 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))
     let q273 := q68 + (OAI.NumberTheory.HeckeWeil.Money.scale 761964 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))
     have q276 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 114688 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     have q277 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 114688 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q276
     have q283 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 114688 114688 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     have q284 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q283
     have q340 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 532588 745580 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q341 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q340
     have q342 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q68 _ q341
     let q349 := q68 + (OAI.NumberTheory.HeckeWeil.Money.scale 1278168 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))
     have q352 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q8 3
     have q353 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 2
     have q354 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8) q353
     have q355 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q8 2
     have q356 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q354 q355
     have q357 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q352 q356
     have q358 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q357
     have q363 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
     have q371 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (q8⁻¹)
     have q384 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q29
     have q423 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
     have q424 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
     have q425 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q424 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8)
     have q426 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q425 (@large X S qi1 n G)
     have q427 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q423 q426
     have q428 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 10 q427
     have q429 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.oddSame q8 2) q427
     have q430 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q8 5
     have q431 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 4
     have q432 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8) q431
     have q433 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q8 4
     have q434 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q432 q433
     have q435 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q430 q434
     have q459 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q8) q427
     have q460 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q8 10
     have q461 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
     have q462 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8) q461
     have q463 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q8 9
     have q464 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q462 q463
     have q465 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q460 q464
     let q483 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q67
     have q488 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 745580 532588 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q489 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q488
     have q490 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q483 _ q489
     let q496 := q483 + (OAI.NumberTheory.HeckeWeil.Money.scale 745580 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))
     have q500 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 229376 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q276
     have q506 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
     have q509 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 114688 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q283
     have q514 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8192 114688 q70
     have q522 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q423 q426
     let q544 := q68 + (OAI.NumberTheory.HeckeWeil.Money.scale 745580 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))
     let q599 := OAI.NumberTheory.HeckeWeil.Money.scale 10 q70
     let q602 := -q70
     let q605 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000 q70
     let q606 := OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + OAI.NumberTheory.HeckeWeil.Money.scale 15842071400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q605
     let q612 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q82
     have q632 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 409600000 40960000 q70
     have q633 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1)) _ q632
     have q634 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + OAI.NumberTheory.HeckeWeil.Money.scale 15842071400000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q633
     have q638 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q82
     let q648 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q82
     have q656 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 409600000 q70
     have q657 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1)) _ q656
     have q658 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + OAI.NumberTheory.HeckeWeil.Money.scale 15842071400000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q657
     let q664 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q70
     have q667 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q100
     have q675 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (log 1)
     have q676 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q70) _ q675
     have q677 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + OAI.NumberTheory.HeckeWeil.Money.scale 15842071400000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q676
     have q683 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 15841334120000 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q684 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1) _ q683
     let q685 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q70
     have q686 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q685 _ q684
     let q690 := OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + OAI.NumberTheory.HeckeWeil.Money.scale 15841334120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q685
     have q694 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     have q695 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q694
     have q700 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 368640000 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     have q701 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q700
     have q707 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
     have q715 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 15841334120000 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q716 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1) _ q715
     have q717 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q685 _ q716
     let q723 := OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + OAI.NumberTheory.HeckeWeil.Money.scale 15841416040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q664
     have q774 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10980026129836 1
     have q775 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 15841416040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q774
     have q776 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q664 _ q775
     have q784 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 15841416040000 15841907560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q785 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q784
     have q786 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q664 _ q785
     have q792 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 15843701370000 15839622230000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q793 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q792
     have q794 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q664 _ q793
     have q799 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 15843701370000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q774
     have q800 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q664 _ q799
     have q808 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 15841989480000 1711890000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q809 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1) _ q808
     have q810 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q664 _ q809
     have q819 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q700
     have q823 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 368640000 q70
     have q824 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1)) _ q823
     have q825 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + OAI.NumberTheory.HeckeWeil.Money.scale 15841989480000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q824
     have q835 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 15841989480000 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q836 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1) _ q835
     have q837 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q605 _ q836
     have q853 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl
     have q854 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl
     have q858 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 745580 745580 q51
     let q870 := log q51
     let q871 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q870
     let q874 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q51
     have q896 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 614400000 40960000 q70
     have q897 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20182669240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q896
     have q898 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1) _ q897
     let q904 := OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 20182669240000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 655360000 q70)
     have q922 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q870
     have q923 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q98) _ q922
     have q927 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 655360000 122880000 q70
     have q928 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20182669240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q927
     have q929 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1) _ q928
     let q931 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q870 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q98
     have q941 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 573440000 204800000 q70
     have q942 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20182669240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q941
     have q943 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1) _ q942
     have q951 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 163840000 409600000 q70
     have q952 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20182669240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q951
     have q953 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1) _ q952
     let q958 := OAI.NumberTheory.HeckeWeil.Money.scale 163840000 q70
     have q963 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20181768120000 901120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q964 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q958 _ q963
     have q965 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1) _ q964
     let q969 := OAI.NumberTheory.HeckeWeil.Money.scale 20181768120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q958
     let q970 := OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1 + q969
     have q973 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 450560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     have q974 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 450560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q973
     have q979 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 450560000 450560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     have q980 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q979
     have q1006 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13988551271492 1
     have q1007 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q969 _ q1006
     have q1014 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20181768120000 20182587320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1015 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q958 _ q1014
     have q1016 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q1015
     have q1023 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20184679630000 20179675810000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1024 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q958 _ q1023
     have q1025 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q1024
     let q1028 := OAI.NumberTheory.HeckeWeil.Money.scale 20184679630000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q958
     have q1034 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20182587320000 2092310000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1035 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q958 _ q1034
     have q1036 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1) _ q1035
     have q1042 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 901120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q973
     have q1050 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 450560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q979
     have q1054 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 163840000 450560000 q70
     have q1055 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20182587320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1054
     have q1056 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1) _ q1055
     let q1062 := OAI.NumberTheory.HeckeWeil.Money.scale 614400000 q70
     let q1063 := OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 20182587320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1062)
     have q1070 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20182587320000 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1071 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1062 _ q1070
     have q1072 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1) _ q1071
     let q1094 := log q61
     let q1095 := log q25
     let q1096 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1095
     let q1132 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q51
     let q1133 := OAI.NumberTheory.HeckeWeil.Money.scale 229234308 1 + q1132
     let q1225 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q51
     let q1226 := OAI.NumberTheory.HeckeWeil.Money.scale 229234308 1 + q1225
     have q1250 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q91
     have q1282 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40000 229194308 1
     have q1283 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1225 _ q1282
     have q1291 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 330700000 330680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1304 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40000 229234308 1
     have q1305 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1225 _ q1304
     have q1337 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 229234308 40000 1
     have q1338 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1225 _ q1337
     have q1383 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q51
     have q1384 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 229234308 1) _ q1383
     have q1422 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q1095
     have q1423 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 409600000 q70) _ q1422
     have q1424 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5946951618684 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8580344520000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1423
     have q1429 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 409600000 163840000 q70
     let q1430 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q1095
     have q1431 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1430 _ q1429
     have q1432 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5946951618684 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8580344520000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1431
     let q1435 := q1430 + OAI.NumberTheory.HeckeWeil.Money.scale 409600000 q70
     have q1440 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 573440000 40960000 q70
     have q1441 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1430 _ q1440
     have q1442 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5946951618684 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8580344520000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1441
     have q1449 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 204800000 409600000 q70
     have q1450 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1430 _ q1449
     have q1451 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5946951618684 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8580344520000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1450
     let q1455 := q1430 + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 q70
     have q1463 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8579934920000 409600000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1464 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5946951618684 1) _ q1463
     have q1465 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1455 _ q1464
     let q1469 := OAI.NumberTheory.HeckeWeil.Money.scale 5946951618684 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8579934920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1455
     have q1472 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     have q1473 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q1472
     have q1478 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 204800000 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     have q1479 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q1478
     have q1504 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q1094
     have q1519 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5946951618684 1
     have q1520 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8579934920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1519
     have q1521 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1455 _ q1520
     have q1526 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8579934920000 8580221640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1527 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q1526
     have q1528 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1455 _ q1527
     have q1534 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8581172690000 8578983870000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1535 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q1534
     have q1536 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1455 _ q1535
     have q1541 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8581172690000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1519
     have q1542 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1455 _ q1541
     have q1549 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8580221640000 951050000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1550 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5946951618684 1) _ q1549
     have q1551 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1455 _ q1550
     have q1560 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q1478
     have q1564 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 204800000 204800000 q70
     have q1565 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1430 _ q1564
     have q1566 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5946951618684 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8580221640000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1565
     let q1572 := OAI.NumberTheory.HeckeWeil.Money.scale 5946951618684 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8580221640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1435
     have q1583 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8580221640000 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1584 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5946951618684 1) _ q1583
     have q1585 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1435 _ q1584
     let q1588 := OAI.NumberTheory.HeckeWeil.Money.scale 5946951618684 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8580303560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1435
     have q1594 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8580303560000 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1595 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5946951618684 1) _ q1594
     have q1596 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1435 _ q1595
     have q1610 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q25
     have q1611 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q1610 1
     have q1612 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 4 q427
     let q1616 := -q61
     let q1617 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q25
     have q1619 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q61) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q26)
     have q1620 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1617 _ q1619
     have q1621 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q26 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q61) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q25)
     have q1622 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1621
     have q1624 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q61) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q26)
     have q1625 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q25) _ q1624
     have q1626 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q61) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q26)
     have q1627 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q25) _ q1626
     have q1628 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1625 q1627
     have q1631 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q26) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q61)
     have q1632 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q25) _ q1631
     have q1633 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1632
     have q1639 := fun (q1613 : q26 = q26) (q1614 : q61 = q61) => have q1618 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1613 :); have q1623 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1620 q1622 q1618 :);
       have q1629 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1614 :); have q1630 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q61
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q61 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q61))) q1628 q1629 :); have q1637 := (fun (q1615 : q1616 < q1617) =>
       have q1634 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1633 (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q1617 _ q25
       (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q25))) q1615 :); have q1635 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1630 q1634 :); have q1636 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1623 q1635 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q1636 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1637 :)
     have q1640 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q26
     have q1641 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q61
     have q1642 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1639 q1640 q1641
     have q1643 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ q1617 _ q1611 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.left q61) q1612 q1642
     have q1648 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q26 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q61) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q25)
     have q1649 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1648
     have q1650 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q61) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q26)
     have q1651 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q25) _ q1650
     have q1653 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q61) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 q26)
     have q1654 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q25) _ q1653
     have q1655 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q61) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 1 q26)
     have q1656 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q25) _ q1655
     have q1657 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1654 q1656
     have q1660 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q26) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q61)
     have q1661 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1617 _ q1660
     have q1662 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1661
     have q1668 := fun (q1644 : q26 = q26) (q1645 : q61 = q61) => have q1647 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1644 :); have q1652 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1649 q1651 q1647 :);
       have q1658 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1645 :); have q1659 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1657 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q61
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q61 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q61))) q1658 :); have q1666 := (fun (q1646 : q1617 < q1616) => have q1663 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q1617 _ _ q25 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q25))) q1662 q1646 :);
       have q1664 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1659 q1663 :); have q1665 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1652 q1664 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1665 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1666 :)
     have q1669 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1668 q1640 q1641
     have q1670 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.left q61) _ q1617 _ q1611 q1643 q1669
     have q1679 := fun (q1671 : 0 < q25) (q1672 : q61 = q61) (q1673 : q26 = q26) => have q1675 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 2 _ _ _ q26 q26 q1620 q1622
       (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q26 q26 q1673)) (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q61 q61 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q61 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q61
       (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q61))) q1628 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q61 q61 q1672)) :); have q1677 := (fun (q1674 : 0 < q61) => have q1676 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1675
       (@OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 1 _ _ _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.payZero 2 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q1617 _ q25
       (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q25)) q1671) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ q61 (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _)
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q1617 q61 q1631) q1674)) :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1676 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1677 :)
     have q1680 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1679 q1612 q1641 q1640
     have q1686 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 745580 16384 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1687 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q1686
     have q1688 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q68 _ q1687
     have q1694 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) 2
     let q1714 := OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + q1132
     let q1787 := OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + q1225
     have q1854 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) _ q1383
     have q1866 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6932 1
     have q1867 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1132 _ q1866
     let q1872 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q1132
     have q1882 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1911 := @IsStrictOrderedRing.toPosMulStrictMono _ _ _ instIsStrictOrderedRing
     have q1914 := fun {q1 : Type} [q2 : Finite q1] {q3 : S} {q4 : PV.Arc X q1} (q5 : Fits G q3 q4) (q6 : ℕ) (q7 : rexp q9 ≤ Nat.cast (R := ℝ) q6) {q10 : ℝ} {q11 : ℝ} (q12 : (q8 ^ 5 ≤ q10 :)) (q13 : 0 ≤ q11) => let q15 := (Nat.cast
       (R := ℝ) q6 * q11 ^ 2 :); fun (q14 : (q10 * q8 ^ 10 ≤ q15 :)) (q16 : Finset S) (q17 : ∀ (y : S), dist (G.pos q3) (G.pos y) ≤ q11 → (q3 ∈ q16 ↔ y ∈ q16)) (q18 : q1 →₀ ℕ) => let q20 := (Nat.cast (R := ℝ)
       (DFunLike.coe Finsupp.degree q18) :); fun (q19 : q20 ≤ q10) [q21 : DecidableEq S] => have q23 := (@cutoff_error _ _ _ _ _ _ _ _ q5 q2 _ q7 _ q13 _ q17 _ :); have q42 := (@World.Gauss.coeff_uniform _ _ _ _ q2 _ q23
       (Classical.byContradiction q41) q18 :); have q45 := (@congrArg _ Prop _ _ (fun _a => rexp (q8 ^ 3) * rexp (-(q15 / q8)) * 2 ≤ rexp (-4 * q10) * _a ^ DFunLike.coe Finsupp.degree q18 :) (@ρ.eq_1 X S qi1 n G) :);
       have q46 := (@congrArg _ Prop _ _ (fun _a => rexp (q8 ^ 3) * rexp (-(q15 / q8)) * 2 ≤ rexp (-4 * q10) * (_a * _a) ^ DFunLike.coe Finsupp.degree q18 :) (@r.eq_1 X S qi1 n G) :); have q47 := (@congrArg _ Prop _ _ (fun _a => rexp
       (q8 ^ 3) * rexp (-(q15 / q8)) * 2 ≤ rexp (-4 * q10) * _a ^ DFunLike.coe Finsupp.degree q18 :) (Eq.symm (exp_add (-q9) (-q9))) :); have q48 := (exp_nat_mul (-q9 + -q9) (DFunLike.coe Finsupp.degree q18) :);
       have q49 := (@congrArg _ Prop _ _ (fun _a => rexp (q8 ^ 3) * rexp (-(q15 / q8)) * 2 ≤ rexp (-4 * q10) * _a :) (Eq.symm q48) :); let q53 := (q11 ^ 2 * Nat.cast (R := ℝ) q6 :); let q54 := (q8⁻¹ * q53 :); let q55 := (-q54 :);
       let q56 := (OAI.NumberTheory.HeckeWeil.Money.scale 745580 q55 :); let q57 := (q52 + (q56 + OAI.NumberTheory.HeckeWeil.Money.scale 5964640 q10) :); let q58 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0 * q10 :);
       let q59 := (OAI.NumberTheory.HeckeWeil.Money.scale 1491160 q58 :); let q60 := (-q58 :); let q62 := (q61 * q20 :); have q63 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 745580 q62 :);
       have q64 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2236740 q60) _ q63 :); have q65 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _ q64 :);
       have q66 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q57 _ q65 :); let q71 := (rexp q62 :); let q72 := (log q71 :); let q73 := (OAI.NumberTheory.HeckeWeil.Money.scale 745580 q72 :);
       let q74 := (OAI.NumberTheory.HeckeWeil.Money.scale 122880 q70 + q73 :); let q75 := (log (rexp q60) :); let q76 := (OAI.NumberTheory.HeckeWeil.Money.scale 745580 q75 :); let q77 := (OAI.NumberTheory.HeckeWeil.Money.scale 8192
       (log q10) + q76 :); let q78 := (q74 + q77 :); have q79 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q69 + q78) _ q66 :); let q80 := (log (q71 * rexp q60) :); let q81 := (OAI.NumberTheory.HeckeWeil.Money.scale 745580 q80 :);
       let q83 := (log q53 :); let q84 := (q81 + (OAI.NumberTheory.HeckeWeil.Money.scale 8192 q82 + OAI.NumberTheory.HeckeWeil.Money.scale 8192 q83) :); let q85 := (log q54 :); let q86 := (rexp q55 :); let q87 := (log q86 :);
       let q88 := (OAI.NumberTheory.HeckeWeil.Money.scale 745580 q87 :); let q89 := (OAI.NumberTheory.HeckeWeil.Money.scale 8192 q85 + q88 :); let q90 := (log q55 :);
       let q92 := (q89 + (OAI.NumberTheory.HeckeWeil.Money.scale 8192 q90 + OAI.NumberTheory.HeckeWeil.Money.scale 745580 q91) :); let q93 := (q86 * rexp q51 :); let q94 := (log q93 :);
       let q95 := (OAI.NumberTheory.HeckeWeil.Money.scale 745580 q94 :); let q96 := (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q93) :); let q97 := (OAI.NumberTheory.HeckeWeil.Money.scale 745580 q96 :);
       let q99 := (q95 + (q97 + OAI.NumberTheory.HeckeWeil.Money.scale 8192 q98) :); let q101 := (log (q8 ^ 10 * q10) :);
       let q102 := (OAI.NumberTheory.HeckeWeil.Money.scale 8192 q100 + OAI.NumberTheory.HeckeWeil.Money.scale 8192 q101 + (OAI.NumberTheory.HeckeWeil.Money.scale 114688 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 114688 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) :); let q103 := (q99 + q102 :); let q104 := (q84 + q92 + q103 :);
       have q105 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q79 :); have q106 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q69 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 745580 q74 _ q77 q72
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 745580 q73 _ _ q72 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 745580 745580 q72))) :); let q107 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 q62 :);
       let q108 := (OAI.NumberTheory.HeckeWeil.Money.scale 2236740 q60 + q107 :); let q109 := (q59 + q108 :); let q110 := (q57 + q109 :); have q111 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q110 _ q106 :);
       have q112 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q111 :); have q113 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (log_exp q62) :);
       have q114 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q105 q112 q113 :); have q115 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q109 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5964640 _ _ q52 q10
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 5964640 _ _ q56 q10 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5964640 q10))) :); let q116 := (OAI.NumberTheory.HeckeWeil.Money.scale 1491160 q72 :);
       let q117 := (q69 + (OAI.NumberTheory.HeckeWeil.Money.scale 122880 q70 + q116 + q77) :); have q118 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q117 _ q115 :);
       have q119 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q118 :); let q120 := (q52 + (q56 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q10) :); let q121 := (q120 + q109 + q117 + q104 :);
       have q122 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1491160 4 q121 (q110 + q117 + q104) q10 q119 :); have q123 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q117 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1491160 q109 _ q120 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1491160 q59 _ q108 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1491160 1491160 q58))) :);
       have q124 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q123 :); have q125 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1491160 1 q121
       (q120 + (OAI.NumberTheory.HeckeWeil.Money.scale 2982320 q58 + q108) + q117 + q104) q58 q124 :); have q126 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 3 0 q10 :);
       have q127 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q122 q125 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q126) :); have q128 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 745580 1491160 q60 :);
       have q129 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q107 _ q128 :); have q130 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2982320 q58) _ q129 :);
       have q131 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q120 _ q130 :); have q132 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q117 _ q131 :); have q133 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q132 :);
       have q134 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1491160 1491160 q58 :); have q135 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 745580 q60 + q107) _ q134 :);
       have q136 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q120 _ q135 :); have q137 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q117 _ q136 :); have q138 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q137 :);
       have q139 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q138 :); have q140 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q60 :); have q141 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q140 :);
       have q142 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q133 q139 q141 :); have q143 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q127 q142 :); have q144 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q114 q143 :);
       have q145 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q120 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 745580 _ _ q59 q60 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 745580 _ _ q107 q60
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 745580 q60))) :); have q146 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q117 _ q145 :); have q147 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q146 :);
       have q148 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 745580 745580 q75 :); have q149 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8192 (log q10)) _ q148 :);
       have q150 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122880 q70 + q116) _ q149 :); have q151 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q69 _ q150 :);
       let q152 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 q60 :); let q153 := (q59 + (q152 + q107) :); let q154 := (q120 + q153 :); have q155 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ q151 :);
       have q156 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q155 :); have q157 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (log_exp q60) :);
       have q158 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q147 q156 q157 :); have q160 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q159 :); let q161 := (OAI.NumberTheory.HeckeWeil.Money.scale 8192
       (log q10) + OAI.NumberTheory.HeckeWeil.Money.scale 1491160 q75 :); have q162 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q161 _ q160 :); have q163 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q69 _ q162 :);
       have q164 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ q163 :); have q165 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q164 :); have q166 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q165 :);
       have q168 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8192 q83) _ q167 :); have q169 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q81 _ q168 :);
       have q170 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q92 _ q169 :); have q171 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ q170 :);
       let q172 := (q69 + (OAI.NumberTheory.HeckeWeil.Money.scale 131072 q70 + q116 + q161) :); let q173 := (q154 + q172 :); have q174 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q173 _ q171 :);
       have q176 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q166 q174 q175 :); have q177 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q158 q176 :);
       let q178 := (OAI.NumberTheory.HeckeWeil.Money.scale 16384 q82 + OAI.NumberTheory.HeckeWeil.Money.scale 8192 q83 :); let q179 := (q81 + q178 :); have q180 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 8192 q90 + OAI.NumberTheory.HeckeWeil.Money.scale 745580 q91) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8192 _ _ q88 q85 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8192 q85)) :);
       have q181 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q179 _ q180 :); have q182 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ q181 :); have q183 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q173 _ q182 :);
       let q184 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 q85 :); have q185 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 8192 8192 q90 :); have q186 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 745580 q91) _ q185 :); have q187 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q184 + q88) _ q186 :); have q188 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q179 _ q187 :);
       have q189 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ q188 :); have q190 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q173 _ q189 :); have q191 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
       (log_neg_eq_log q54) :); have q192 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q183 q190 q191 :); let q193 := (OAI.NumberTheory.HeckeWeil.Money.scale 16384 q90 :);
       let q194 := (q193 + OAI.NumberTheory.HeckeWeil.Money.scale 745580 q91 :); have q195 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q194 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 745580 _ q88 q184 q87
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 745580 q87)) :); have q196 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q179 _ q195 :); have q197 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ q196 :);
       have q198 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q173 _ q197 :); have q199 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 745580 745580 q55 :); have q200 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 0 q10) _ q199 :); have q201 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q52 _ q200 :); have q202 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q153 _ q201 :);
       have q203 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q172 _ q202 :); let q204 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 q87 :); let q205 := (q184 + q204 :); have q206 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (q179 + (q205 + q194) + q103) _ q203 :); have q207 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (log_exp q55) :); have q208 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q198 q206 q207 :);
       have q209 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q192 q208 :); have q210 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q177 q209 :); have q211 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q144 q210 :);
       have q212 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q179 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 745580 _ q194 q205 q91 (@OAI.NumberTheory.HeckeWeil.Money.payRight 745580 _ _ q193 q91
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 745580 q91))) :); have q213 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ q212 :); let q214 := (OAI.NumberTheory.HeckeWeil.Money.scale 1491160 q55 :);
       let q215 := (q214 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q10 :); have q216 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q52 + q215 + q153 + q172) _ q213 :);
       have q217 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q172 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 745580 _ _ q153 q51 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 745580 q52 _ q215 q51
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 745580 745580 q51))) :); let q218 := (q205 + (q193 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q91) :); let q219 := (q179 + q218 :); let q220 := (q219 + q103 :);
       have q221 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q220 _ q217 :); have q223 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q216 q221 q222 :); have q224 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q69 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960 _ _ q161 q70 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960 _ _ q116 q70 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 90112 40960 q70))) :); let q226 := (q225 + q215 + q153 :);
       have q227 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q226 _ q224 :); have q228 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q220 _ q227 :);
       let q229 := (q226 + (q69 + (OAI.NumberTheory.HeckeWeil.Money.scale 90112 q70 + q116 + q161)) :); have q230 := (OAI.NumberTheory.HeckeWeil.Money.payScale 8192 5 (q229 + q220) (q226 + q172 + q220) q70 q228 :);
       have q231 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192 _ _ q95 q98 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192 _ _ q97 q98
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8192 8192 q98))) :); have q232 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q219 _ q231 :); have q233 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q229 _ q232 :);
       have q235 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q230 q233 q234 :); have q236 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q69 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920 _ _ q161 q70
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920 _ _ q116 q70 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8192 81920 q70))) :); have q237 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q226 _ q236 :);
       let q238 := (q97 + OAI.NumberTheory.HeckeWeil.Money.scale 16384 q98 :); let q239 := (q95 + q238 :); let q240 := (q219 + (q239 + q102) :); have q241 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q240 _ q237 :);
       let q242 := (OAI.NumberTheory.HeckeWeil.Money.scale 8192 q70 + q116 + q161 :); let q243 := (q226 + (q69 + q242) :); have q244 := (OAI.NumberTheory.HeckeWeil.Money.payScale 8192 10 (q243 + q240) (q229 + q240) q70 q241 :);
       have q246 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8192 q101) _ q245 :); have q247 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 114688
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 114688 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q246 :);
       have q248 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q239 _ q247 :); have q249 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q219 _ q248 :); have q250 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q243 _ q249 :);
       have q252 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q244 q250 q251 :); have q253 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q235 q252 :); have q254 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q223 q253 :);
       have q258 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q257 :); have q259 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q226 _ q258 :);
       let q260 := (OAI.NumberTheory.HeckeWeil.Money.scale 16384 q100 + OAI.NumberTheory.HeckeWeil.Money.scale 8192 q101 :); have q261 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (q219 + (q239 + (q260 + (OAI.NumberTheory.HeckeWeil.Money.scale 114688 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 114688 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) _ q259 :); have q263 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q261 (@OAI.NumberTheory.HeckeWeil.Money.payZero 8192 _) q262 :);
       have q267 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q266 :); have q268 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q226 _ q267 :);
       let q269 := (q219 + (q239 + (q260 + (OAI.NumberTheory.HeckeWeil.Money.scale 114688 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) :); have q270 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q269 _ q268 :); let q272 := (q226 + (q271 + q242) :); let q274 := (q226 + (q273 + q242) :);
       have q275 := (OAI.NumberTheory.HeckeWeil.Money.payScale 114688 2 (q272 + q269) (q274 + q269) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q270 :);
       have q278 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q260 _ q277 :); have q279 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q239 _ q278 :); have q280 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q219 _ q279 :);
       have q281 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q274 _ q280 :); have q282 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q275 q281 :);
       have q285 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q260 _ q284 :); have q286 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q239 _ q285 :); have q287 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q219 _ q286 :);
       have q288 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q272 _ q287 :); have q289 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q282 q288 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
       (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl)) :); have q290 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q263 q289 :); have q291 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 745580 745580 q72 :);
       have q292 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8192 q70) _ q291 :); have q293 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q77 _ q292 :);
       have q294 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q271 _ q293 :); have q295 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q226 _ q294 :); let q296 := (q260 + (OAI.NumberTheory.HeckeWeil.Money.scale 229376 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) :); let q297 := (q239 + q296 :); let q298 := (q219 + q297 :);
       have q299 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q298 _ q295 :); have q300 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q298 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 745580 _ _ q226 q75
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 745580 _ q242 q271 q75 (@OAI.NumberTheory.HeckeWeil.Money.payRight 745580 q77 q161 _ q75 q149))) :); have q301 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q299 q300 :);
       have q302 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q297 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 745580 q179 _ q218 q80 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 745580 q81 _ q178 q80
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 745580 745580 q80))) :); let q303 := (OAI.NumberTheory.HeckeWeil.Money.scale 8192 q70 + q73 :); let q304 := (q303 + q77 :); let q305 := (q226 + (q271 + q304) :);
       have q306 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q305 _ q302 :); have q307 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ (exp_pos q62) (exp_pos q60) :);
       have q308 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q307 :); have q309 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q301 q306 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q308) :);
       let q310 := (OAI.NumberTheory.HeckeWeil.Money.scale 1491160 q80 :); let q311 := (q310 + q178 :); have q312 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q311 + q218) _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 745580 _ q239 q296 q94 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 745580 _ q95 q238 q94 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 745580 q94))) :);
       have q313 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q305 _ q312 :); have q314 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 745580 q87 :); have q315 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q184 _ q314 :);
       have q316 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q193 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q91) _ q315 :); have q317 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q311 _ q316 :);
       let q318 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 q94 :); let q319 := (q318 + q238 + q296 :); have q320 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q319 _ q317 :);
       have q321 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q305 _ q320 :); have q322 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q184 + q88) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 745580 _ _ q193 q91
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 745580 q91)) :); have q323 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q311 _ q322 :); have q324 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q319 _ q323 :);
       have q325 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q305 _ q324 :); have q326 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q321 q325 :); have q327 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ (exp_pos q55)
       (exp_pos q51) :); have q328 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q327 :); have q329 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q328 :);
       have q330 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q313 q326 q329 :); have q331 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q309 q330 :); have q332 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q290 q331 :);
       have q333 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q254 q332 :); have q334 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q211 q333 :); have q335 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q296 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 745580 _ q238 q318 q96 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 745580 _ q97 _ q96 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 745580 q96))) :); let q336 := (q184 + q88 + q194 :);
       let q337 := (q311 + q336 :); have q338 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q337 _ q335 :); have q339 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q305 _ q338 :);
       have q343 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q304 _ q342 :); have q344 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q226 _ q343 :); let q345 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 q96 :);
       let q346 := (q345 + OAI.NumberTheory.HeckeWeil.Money.scale 16384 q98 :); have q347 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q337 + (q318 + q346 + q296)) _ q344 :);
       have q348 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q337 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 745580 _ _ q296 q94 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 745580 q318 q95 q346 q94
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 745580 q94))) :); have q350 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q226 + (q349 + q304)) _ q348 :);
       have q351 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q347 q350 :); have q359 := (OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv q15 q8 :); have q360 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast
       (R := ℝ) q6) :); have q361 := (OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q11 2 :); have q362 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q11 :);
       have q364 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q362 q363 :); have q365 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q11 1 :);
       have q366 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q364 q365 :); have q367 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q361 q366 :);
       have q368 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q360 q367 :); have q369 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast (R := ℝ) q6) (q11 ^ 2 :) :);
       have q370 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q368 q369 :); have q372 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q370 q371 :);
       have q373 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q53 (q8⁻¹) :); have q374 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q372 q373 :);
       have q375 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q359 q374 :); have q376 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q375 :);
       have q377 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q376 :); have q378 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q358 q377 :);
       have q379 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (rexp q51) q86 :); have q380 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q378 q379 :);
       have q381 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q380 q363 :); have q382 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q93 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) :);
       have q383 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q381 q382 :); have q385 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q10 :);
       have q386 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q384 q385 :); have q387 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tineg (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) q10 :);
       have q388 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q386 q387 :); have q389 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q388 :); have q390 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q62 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q20 q20 _ q61 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q20)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ q26 _ q26 q34 q34)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q20 q61)) :); have q391 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q389 q390 :);
       have q392 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (rexp q60) q71 :); have q393 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q391 q392 :);
       have q394 := (OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q383 q393 :); let q401 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q10) :); let q402 := (q401 + q76 :); let q403 := (q303 + q402 :);
       let q404 := (q226 + (q349 + q403) :); let q405 := (q95 + q346 :); have q406 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 229376 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q246 :);
       have q407 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q405 _ q406 :); have q408 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q337 _ q407 :); have q409 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q404 _ q408 :);
       have q410 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8192 (log q10) :); have q411 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q76 _ q410 :); have q412 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q303 _ q411 :);
       have q413 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q349 _ q412 :); have q414 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q226 _ q413 :); have q415 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (q337 + (q405 + q296)) _ q414 :); have q416 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q409 q415 :); have q417 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 8192 8192 q101 :);
       have q418 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8192 q100) _ q417 :); have q419 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 229376
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q418 :);
       have q420 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q405 _ q419 :); have q421 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q337 _ q420 :); have q422 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q404 _ q421 :);
       have q436 := (OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q435 q385 :); have q437 := (OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q436 q12 :);
       have q438 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q429 q437 :); have q439 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q428 q438 :); have q440 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q439 :);
       have q441 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q416 q422 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q440) :);
       let q442 := (OAI.NumberTheory.HeckeWeil.Money.scale 8192 q100 + OAI.NumberTheory.HeckeWeil.Money.scale 16384 q101 :); let q443 := (q405 + (q442 + (OAI.NumberTheory.HeckeWeil.Money.scale 229376 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) :); let q444 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 q83 :);
       have q445 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q444 _ q167 :); have q446 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q310 _ q445 :); have q447 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q336 _ q446 :);
       have q448 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q443 _ q447 :); have q449 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q404 _ q448 :); have q450 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q336 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192 _ q178 q310 q83 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192 q444 _ _ q83 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8192 q83))) :);
       have q451 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q443 _ q450 :); have q452 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q404 _ q451 :);
       have q453 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q449 q452 :); let q454 := (OAI.NumberTheory.HeckeWeil.Money.scale 8192 q82 + q444 :); let q455 := (q310 + q454 :);
       have q456 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q455 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8192 _ q89 q194 q85 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8192 q184 _ q88 q85
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8192 q85))) :); have q457 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q443 _ q456 :); have q458 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q404 _ q457 :);
       have q466 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q385 q465 :); have q467 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q10 (q8 ^ 10 :) :);
       have q468 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q466 q467 :); have q469 := (OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q468 q370 :);
       have q470 := (OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q469 q14 :); have q471 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q439 q470 :); have q472 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q459 q471 :);
       have q473 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q472 :); have q474 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q453 q458 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q473) :);
       have q475 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q441 q474 :); have q477 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q226 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5964640 _ q349 q403 q67
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5964640 _ q68 _ q67 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5964640 q67))) :); let q478 := (q89 + q194 :); let q479 := (q455 + q478 :); let q480 := (q479 + q443 :);
       have q481 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q480 _ q477 :); have q482 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q153 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5964640 q215 _ q225 q10
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 5964640 _ _ q214 q10 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5964640 q10))) :); let q484 := (q483 + (OAI.NumberTheory.HeckeWeil.Money.scale 1278168 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + q403 :); have q485 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q484 _ q482 :);
       have q486 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q480 _ q485 :); have q487 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q481 q486 q437 :);
       have q491 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q403 _ q490 :); let q492 := (q225 + (q214 + OAI.NumberTheory.HeckeWeil.Money.scale 5964640 q10) :); let q493 := (q492 + q153 :);
       have q494 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q493 _ q491 :); have q495 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q480 _ q494 :); let q497 := (q493 + (q496 + q403) :); let q498 := (q497 + q480 :);
       have q499 := (OAI.NumberTheory.HeckeWeil.Money.payScale 28 19021 q498 (q493 + q484 + q480) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q495 :);
       have q501 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q442 _ q500 :); have q502 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q405 _ q501 :); have q503 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q479 _ q502 :);
       have q504 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q497 _ q503 :); have q505 := (OAI.NumberTheory.HeckeWeil.Money.payScale 28 4096 q498 (q497 + (q479 + (q405 + (q442 + (OAI.NumberTheory.HeckeWeil.Money.scale 229376 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 114688 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q504 :);
       have q507 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q499 q505 q506 :); have q508 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q487 q507 :);
       have q510 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q442 _ q509 :); have q511 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q405 _ q510 :); have q512 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q479 _ q511 :);
       have q513 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q497 _ q512 :); have q515 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q73 _ q514 :); have q516 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q402 _ q515 :);
       have q517 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q496 _ q516 :); have q518 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q493 _ q517 :); let q519 := (q442 + (OAI.NumberTheory.HeckeWeil.Money.scale 114688 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 114688 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) :); let q520 := (q405 + q519 :);
       have q521 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q479 + q520) _ q518 :); have q523 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q513 q521 q522 :);
       have q524 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q520 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 745580 _ q455 q478 q80 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 745580 q81 q310 q454 q80
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 745580 745580 q80))) :); let q525 := (q74 + q402 :); let q526 := (q493 + (q496 + q525) :); have q527 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q526 _ q524 :);
       have q528 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 745580 q96 :); have q529 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 16384 q98) _ q528 :);
       have q530 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q95 _ q529 :); have q531 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q519 _ q530 :); let q532 := (q81 + q454 + q478 :);
       have q533 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q532 _ q531 :); have q534 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q526 _ q533 :); have q539 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q493 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5964640 q496 _ q525 q67 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5964640 q483 q68 _ q67 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5964640 q67))) :);
       have q540 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q532 + (q239 + q519)) _ q539 :); have q541 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 5964640 _) q540 q429 :);
       have q542 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q519 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192 _ q238 q95 q98 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192 _ _ q97 q98
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8192 8192 q98))) :); have q543 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q532 _ q542 :); have q545 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (q493 + (q544 + q525)) _ q543 :); have q546 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q532 + (q99 + q519)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192 _ _ q493 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192 q525 q78 q544 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192 q402 q77 q74 _ q411))) :); have q547 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q429 q437 :);
       have q548 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q545 q546 q547 :); let q549 := (q544 + q78 :); let q550 := (q493 + q549 :); have q551 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q550 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192 q103 _ q532 q101 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192 q102 q519 q99 q101 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8192 _ q442 _ q101 q418))) :);
       have q552 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q478 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192 q454 _ q81 q83 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192 q444 _ _ q83
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8192 q83))) :); have q553 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ q552 :); have q554 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q550 _ q553 :);
       have q555 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q439 q470 :); have q556 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q551 q554 q555 :);
       have q557 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q548 q556 :); have q558 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q541 q557 :); have q559 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q492 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2236740 _ q108 q59 q60 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2236740 q152 _ q107 q60 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2236740 q60))) :);
       have q560 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q549 _ q559 :); let q561 := (q84 + q478 + q103 :); have q562 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q561 _ q560 :);
       have q563 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q562 :); let q564 := (-q60 :); have q565 := (OAI.NumberTheory.HeckeWeil.Money.payScale 559185 4 (q492 + q109 + q549 + q561) (q550 + q561) q564 q563 :);
       have q566 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 931975 559185 q55 :); have q567 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5964640 q10) _ q566 :);
       have q568 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q225 _ q567 :); have q569 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q109 _ q568 :); have q570 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q549 _ q569 :);
       have q571 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q561 _ q570 :); have q572 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q571 :); let q574 := (log q60 :); let q575 := (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q574 :); let q578 := (-q55 :); let q579 := (OAI.NumberTheory.HeckeWeil.Money.scale 4 q564 :); have q583 := (fun (q573 : q575 < q90) (q576 : q55 < 0) => have q581 := (fun
       (q577 : q578 ≤ q579) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q578 q90 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.left q55) _ q579 q575
       (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q564 q574 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.left q60) 2) q576 q577) q573 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q581 :) :); let q585 := (q82 + q83 :);
       let q587 := (log q58 :); let q590 := (q100 + log q10 :); have q607 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q574 :); let q608 := (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q10) :);
       have q609 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q608 _ q607 :); have q610 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q587 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q609 :);
       have q611 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q606 _ q610 :); let q613 := (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q83 :); let q614 := (q612 + q613 :);
       let q615 := (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q85 :); let q616 := (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q90 :); let q617 := (q614 + (q615 + q616) :);
       let q618 := (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q101 :); let q619 := (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q100 + q618 :); let q620 := (q619 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) :); let q621 := (q617 + q620 :);
       have q622 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q621 _ q611 :); have q623 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q587 :); have q624 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q623 :); let q625 := (q608 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q574 :);
       have q626 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q625 _ q624 :); have q627 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q606 _ q626 :); have q628 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q621 _ q627 :);
       let q631 := (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q587 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + q625 :);
       have q635 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q631 _ q634 :); have q636 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q621 _ q635 :); have q637 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q636 :);
       have q639 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q613 _ q638 :); have q640 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q615 + q616) _ q639 :);
       have q641 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q620 _ q640 :); let q642 := (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + OAI.NumberTheory.HeckeWeil.Money.scale 15842071400000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 450560000 q70) + q631 :);
       have q643 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q642 _ q641 :); have q646 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q85 :); have q647 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q616 _ q646 :);
       have q649 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q648 + q613) _ q647 :); have q650 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q620 _ q649 :);
       have q651 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q642 _ q650 :); have q652 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q648 + q613) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q616 _ q184 q90
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q90)) :); have q653 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q620 _ q652 :); have q654 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q642 _ q653 :);
       have q659 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q631 _ q658 :); let q660 := (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q90 :); let q661 := (q648 + q613 + (q184 + q660) :); let q662 := (q661 + q620 :);
       have q663 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q662 _ q659 :); let q665 := (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + OAI.NumberTheory.HeckeWeil.Money.scale 15842071400000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q664 + q631 :); have q666 := (OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 10 (q665 + q662) (q642 + q662) q70 q663 :);
       have q668 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q618 _ q667 :); have q669 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q668 :);
       have q670 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q661 _ q669 :); have q671 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q665 _ q670 :); have q678 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q631 _ q677 :);
       let q679 := (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q100 + q618 :); have q680 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q661 + (q679 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q678 :);
       have q687 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q631 _ q686 :); let q688 := (q661 + (q679 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) :);
       have q689 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q688 _ q687 :); let q691 := (q690 + q631 :); let q692 := (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + OAI.NumberTheory.HeckeWeil.Money.scale 15842071400000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q685 + q631 :); have q693 := (OAI.NumberTheory.HeckeWeil.Money.payScale 368640000 2 (q691 + q688) (q692 + q688) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q689 :); have q696 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q679 _ q695 :); have q697 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q661 _ q696 :);
       have q698 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q692 _ q697 :); have q699 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q693 q698 :);
       have q702 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q679 _ q701 :); have q703 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q661 _ q702 :); have q704 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q691 _ q703 :);
       have q708 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q587) _ q707 :); have q709 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q625 _ q708 :);
       have q710 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q690 _ q709 :); let q711 := (q661 + (q679 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) :);
       have q712 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q711 _ q710 :); let q713 := (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q587 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) :); let q714 := (q713 + q625 :); have q718 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q714 _ q717 :);
       have q719 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q711 _ q718 :); have q720 := (OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (q690 + q714 + q711)
       (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + OAI.NumberTheory.HeckeWeil.Money.scale 15841416040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q685 + q714 + q711) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q719 :); have q721 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q720 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q711 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q714 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q685 q664 _ _ q676))) :); have q724 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q723 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q625 q713 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q401 q608 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 _))) :);
       have q725 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q711 _ q724 :); have q726 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q711 _ q100
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q661 q100 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q619 q679 _ q100 q668))) q725 :);
       have q727 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q101 :); have q728 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q100) _ q727 :);
       have q729 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q728 :); have q730 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q661 _ q729 :); let q731 := (q723 + (q713 + (q401 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q574)) :);
       have q732 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q731 _ q730 :); let q737 := (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q100 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q101 :);
       let q738 := (q737 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) :); let q739 := (q661 + q738 :); have q740 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q623 :); have q741 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q401 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q574) _ q740 :);
       have q742 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q723 _ q741 :); have q743 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q739 _ q742 :); have q744 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q587) _ q707 :); have q745 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q401 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q574) _ q744 :);
       have q746 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q723 _ q745 :); have q747 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q739 _ q746 :); have q748 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000
       (log q10) :); have q749 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q574) _ q748 :); have q750 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q587 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q749 :);
       have q751 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q723 _ q750 :); have q752 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q739 _ q751 :);
       have q753 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q747 q752 :); let q756 := (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q587 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + q625 :); let q757 := (q723 + q756 :); have q758 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q444 _ q638 :); have q759 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (q184 + q660) _ q758 :); have q760 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q738 _ q759 :); have q761 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q757 _ q760 :);
       have q762 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q83 :); have q763 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q648 _ q762 :); have q764 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (q184 + q660) _ q763 :); have q765 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q738 _ q764 :); have q766 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q757 _ q765 :);
       have q767 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q761 q766 :); have q768 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q660 _ q646 :); have q769 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (q612 + q444) _ q768 :); have q770 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q738 _ q769 :); have q771 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q757 _ q770 :);
       have q777 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q756 _ q776 :); let q778 := (q615 + q660 :); let q779 := (q612 + q444 + q778 :); let q780 := (q779 + q738 :);
       have q781 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q780 _ q777 :); let q782 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 15841416040000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q664 + q756 + q780 :); have q783 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1584190756 6931 q782 (q757 + q780) 1 q781 :);
       have q787 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q756 _ q786 :); have q788 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q780 _ q787 :);
       let q789 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 31683323600000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q664 + q756 + q780 :);
       have q790 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1584190756 10000 q782 q789 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q788 :); have q795 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q756 _ q794 :);
       have q796 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q780 _ q795 :); let q797 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 15843701370000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q664 + q756 + q780 :); have q798 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1583962223 10000 q797 q789 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q796 :);
       have q801 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q756 _ q800 :); have q802 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q780 _ q801 :);
       let q803 := (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + OAI.NumberTheory.HeckeWeil.Money.scale 15843701370000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q664 + q756 + q780 :);
       have q804 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1583962223 6932 q797 q803 1 q802 :); have q811 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q756 _ q810 :);
       have q812 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q780 _ q811 :); let q813 := (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + OAI.NumberTheory.HeckeWeil.Money.scale 15841989480000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q664 + q756 :); let q814 := (q813 + q780 :); have q815 := (OAI.NumberTheory.HeckeWeil.Money.payScale 90000 19021 q814 q803 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q812 :); have q816 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q813 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 q738 _ q779 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ q737 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ _ _ q694))) :); have q817 := (OAI.NumberTheory.HeckeWeil.Money.payScale 90000 4096 q814
       (q813 + (q779 + (q737 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q816 :); have q820 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q737 _ q819 :);
       have q821 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q779 _ q820 :); have q822 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q813 _ q821 :); have q826 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q756 _ q825 :);
       have q827 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q779 + (q737 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q826 :);
       let q830 := (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + OAI.NumberTheory.HeckeWeil.Money.scale 15841989480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q605 + q756 :);
       have q831 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q830 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q779 _ q620 q83 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q614 q778 q83
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q444 q613 q612 q83 q762))) :); have q833 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q620 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q778 q614 q90
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q616 q660 q615 q90 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q90))) :); have q834 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q830 _ q833 :);
       have q838 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q756 _ q837 :); have q839 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q621 _ q838 :); have q840 := (OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2
       (q830 + q621) (q606 + q756 + q621) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q839 :); have q841 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q840 q622 :); have q849 := (fun (q584 : q85 = q585)
       (q586 : q587 = log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) + log q10) (q588 : q101 ≤ q83) (q589 : q101 = q590) (q591 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) ≤ q70)
       (q592 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q593 : log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q594 : log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
       (q595 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
       (q596 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q597 : log 1 = 0) (q598 : q100 = q599) (q600 : q90 = q85)
       (q601 : q82 = q602) (q603 : q574 = q587) => have q629 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q603 :); have q630 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q622 q628 q629 :);
       have q644 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q637 q643 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q601) :); have q645 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q630 q644 :);
       have q655 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q651 q654 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q600) :); have q672 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q666 q671
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q598) :); have q673 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q655 q672 :); have q674 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q645 q673 :);
       have q681 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q597 :); have q682 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q680 (@OAI.NumberTheory.HeckeWeil.Money.payZero 40960000 _) q681 :);
       have q705 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q699 q704 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q594) :); have q706 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q682 q705 :);
       have q722 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q712 q721 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q593) :); have q733 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q726 q732
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q589) :); have q734 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q722 q733 :); have q735 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q706 q734 :);
       have q736 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q674 q735 :); have q754 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q586 :); have q755 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q743 q753 q754 :);
       have q772 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q767 q771 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q584) :); have q773 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q755 q772 :);
       have q791 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q783 q790 q596 :); have q805 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q798 q804 q595 :);
       have q806 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q791 q805 :); have q807 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q773 q806 :); have q818 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q815 q817 q592 :);
       have q828 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q822 q827 q591 :); have q829 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q818 q828 :); have q832 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ q101 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q620 _ q779 q101 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q619 q737 _ q101 q728))) q831 q588 :);
       have q847 := (fun (q604 : q90 ≤ q575) => have q842 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q834 q841 q604 :); have q843 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q832 q842 :);
       have q844 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q829 q843 :); have q845 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q807 q844 :); have q846 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q736 q845 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q846 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q847 :) :); have q850 := (OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 3 0 q10 :);
       have q851 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q850 q438 :); have q852 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q851 :);
       have q855 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q849 q473 q852 q555 q440 q522 q506 q853 q854 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower log_one
       (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q8 10) (log_neg_eq_log q54) (log_inv q8) (log_neg_eq_log q58) :); have q856 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q583 q855
       (OAI.NumberTheory.HeckeWeil.Money.DB.negGt _ q472) :); have q857 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q565 q572 q856 :);
       let q859 := (OAI.NumberTheory.HeckeWeil.Money.scale 931975 q55 + OAI.NumberTheory.HeckeWeil.Money.scale 5964640 q10 :); have q860 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q859 _ q858 :);
       have q861 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q109 _ q860 :); have q862 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q549 _ q861 :); have q863 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q561 _ q862 :);
       have q864 := (OAI.NumberTheory.HeckeWeil.Money.payScale 186395 4 (q52 + q859 + q109 + q549 + q561) (q225 + q859 + q109 + q549 + q561) q51 q863 :); have q865 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q109 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 186395 _ q859 q52 q55 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 186395 q56 _ _ q55 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 745580 186395 q55))) :);
       have q866 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q549 _ q865 :); have q867 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q561 _ q866 :); have q868 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q867 :);
       have q878 := (fun (q869 : q871 < q90) (q872 : q55 < 0) => have q876 := (fun (q873 : q578 ≤ q874) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q578 q90
       (@OAI.NumberTheory.HeckeWeil.Money.Bridge.left q55) _ q874 q871 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q51 q870 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q51) 2) q872 q873) q869 :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q876 :) :); let q894 := (q608 + q612 :); let q895 := (q894 + (q613 + q615) :); have q899 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q895 _ q898 :);
       let q900 := (q619 + (OAI.NumberTheory.HeckeWeil.Money.scale 450560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 450560000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) :); let q901 := (q616 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q870 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q98) + q900 :);
       have q902 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q901 _ q899 :); have q903 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q902 :); have q905 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q608 _ q638 :);
       have q906 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q613 + q615) _ q905 :); have q907 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q904 _ q906 :);
       have q908 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q901 _ q907 :); have q910 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q613 _ q646 :); have q911 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (q608 + q648) _ q910 :); have q912 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q904 _ q911 :); have q913 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q901 _ q912 :); let q914 := (q613 + q184 :);
       let q915 := (q608 + q648 + q914 :); let q916 := (q904 + q915 :); have q917 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q90 :); have q918 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q870 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q98) _ q917 :); have q919 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q900 _ q918 :);
       have q920 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q916 _ q919 :); have q924 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q660 _ q923 :); have q925 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q900 _ q924 :);
       have q926 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q916 _ q925 :); have q930 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q915 _ q929 :); let q932 := (q660 + q931 :); let q933 := (q932 + q900 :);
       have q934 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q933 _ q930 :); let q935 := (OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 20182669240000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 778240000 q70) + q915 + q933 :); have q936 := (OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 3 (q916 + q933) q935 q70 q934 :);
       have q944 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q915 _ q943 :); have q945 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q933 _ q944 :);
       let q946 := (OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 20182669240000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 573440000 q70) + q915 :); have q947 := (OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 5 (q946 + q933) q935 q70 q945 :);
       have q948 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q900 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q931 _ q660 q98 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ q98
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q98))) :); have q949 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q946 _ q948 :); have q954 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q915 _ q953 :);
       let q955 := (q660 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q870 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q98) :); let q956 := (q955 + q900 :); have q957 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q956 _ q954 :);
       let q959 := (OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 20182669240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q958) + q915 :);
       have q960 := (OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 10 (q959 + q956) (q946 + q956) q70 q957 :); have q966 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q915 _ q965 :);
       let q967 := (q955 + (q679 + (OAI.NumberTheory.HeckeWeil.Money.scale 450560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) :); have q968 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q967 _ q966 :); let q971 := (q970 + q915 :); have q972 := (OAI.NumberTheory.HeckeWeil.Money.payScale 450560000 2
       (q971 + q967) (q959 + q967) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q968 :); have q975 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q679 _ q974 :);
       have q976 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q955 _ q975 :); have q977 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q959 _ q976 :);
       have q978 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q972 q977 :); have q981 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q679 _ q980 :);
       have q982 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q955 _ q981 :); have q983 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q971 _ q982 :); have q985 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (q955 + (q679 + (OAI.NumberTheory.HeckeWeil.Money.scale 901120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q915 q970 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q914 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q401 q608 q648 _ q748))) :);
       have q986 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ q100 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q955 q100
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q619 q679 _ q100 q668))) q985 :); let q991 := (q955 + (q737 + (OAI.NumberTheory.HeckeWeil.Money.scale 901120000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) :);
       have q992 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q401 _ q638 :); have q993 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q444 + q184) _ q992 :);
       have q994 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q970 _ q993 :); have q995 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q991 _ q994 :); have q996 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q184 _ q762 :);
       have q997 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q401 + q648) _ q996 :); have q998 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q970 _ q997 :);
       have q999 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q991 _ q998 :); have q1000 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q995 q999 :);
       have q1001 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q444 _ q646 :); have q1002 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q401 + q612) _ q1001 :);
       have q1003 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q970 _ q1002 :); have q1004 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q991 _ q1003 :); let q1008 := (q444 + q615 :); let q1009 := (q401 + q612 + q1008 :);
       have q1010 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1009 _ q1007 :); have q1011 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q991 _ q1010 :);
       let q1012 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q969 + q1009 + q991 :); have q1013 := (OAI.NumberTheory.HeckeWeil.Money.payScale 2018258732 6931 q1012 (q970 + q1009 + q991) 1 q1011 :);
       have q1017 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1009 _ q1016 :); have q1018 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q991 _ q1017 :);
       let q1019 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 40364355440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q958) + q1009 + q991 :);
       have q1020 := (OAI.NumberTheory.HeckeWeil.Money.payScale 2018258732 10000 q1012 q1019 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1018 :); have q1026 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1009 _ q1025 :);
       have q1027 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q991 _ q1026 :); let q1029 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q1028 + q1009 + q991 :);
       have q1030 := (OAI.NumberTheory.HeckeWeil.Money.payScale 2017967581 10000 q1029 q1019 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1027 :);
       let q1031 := (OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1 + q1028 + q1009 + q991 :); have q1032 := (OAI.NumberTheory.HeckeWeil.Money.payScale 2017967581 6932 q1029 q1031 1
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13988551271492 _ _ q991 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13988551271492 _ _ q1009 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13988551271492 _ _ q1028 _ q1006))) :);
       have q1037 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1009 _ q1036 :); have q1038 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q991 _ q1037 :);
       let q1039 := (OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 20182587320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q958) + q1009 :);
       let q1040 := (q1039 + q991 :); have q1041 := (OAI.NumberTheory.HeckeWeil.Money.payScale 110000 19021 q1040 q1031 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1038 :);
       have q1043 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q737 _ q1042 :); have q1044 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q955 _ q1043 :);
       have q1045 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1039 _ q1044 :); have q1046 := (OAI.NumberTheory.HeckeWeil.Money.payScale 110000 4096 q1040 (q1039 + (q955 + (q737 + (OAI.NumberTheory.HeckeWeil.Money.scale 901120000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 450560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q1045 :); have q1051 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q737 _ q1050 :); have q1052 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q955 _ q1051 :);
       have q1053 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1039 _ q1052 :); have q1057 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1009 _ q1056 :); let q1058 := (q737 + (OAI.NumberTheory.HeckeWeil.Money.scale 450560000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 450560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) :);
       have q1059 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q955 + q1058) _ q1057 :); have q1061 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1058 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q931 _ q660 q98
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ q98 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q98))) :); have q1064 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q1063 + q1009) _ q1061 :);
       have q1065 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q932 + q1058) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q1009 _ q1063 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q894 q1008 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q401 q608 q612 _ q748))) :); have q1068 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q933 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q895 q1063 q83
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q1008 _ q894 q83 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q444 q613 q615 q83 q762))) :); have q1073 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q895 _ q1072 :);
       let q1074 := (q616 + q931 + q900 :); have q1075 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1074 _ q1073 :); let q1076 := (q1063 + q895 :);
       let q1077 := (OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 20182669240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1062) + q895 :);
       have q1078 := (OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (q1076 + q1074) (q1077 + q1074) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1075 :);
       have q1079 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1077 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q900 q870 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q931 _ q616 q870 q923)) :);
       have q1080 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1078 q1079 :); have q1088 := (fun (q879 : q85 = q585) (q880 : q101 ≤ q83) (q881 : q101 = q590) (q882 : q98 ≤ log q10) (q883 : log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) ≤ q70) (q884 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q885 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) (q886 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
       (q887 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q888 : q100 = q599)
       (q889 : q98 = OAI.NumberTheory.HeckeWeil.Money.scale 5 q70) (q890 : q870 = OAI.NumberTheory.HeckeWeil.Money.scale 3 q70) (q891 : q90 = q85) (q892 : q82 = q602) =>
       have q909 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q903 q908 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q892) :); have q921 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q913 q920
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q891) :); have q937 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q890 :); have q938 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q926 q936 q937 :);
       have q939 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q921 q938 :); have q940 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q909 q939 :); have q950 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q947 q949
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q889) :); have q961 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q960 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q956 _ q959 q100
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q900 _ q955 q100 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q619 q679 _ q100 q668))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q888) :);
       have q962 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q950 q961 :); have q984 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q978 q983 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q885) :);
       have q987 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q986 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ q101 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q955 q101
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q619 q737 _ q101 q728))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q881) :); have q988 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q984 q987 :);
       have q989 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q962 q988 :); have q990 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q940 q989 :); have q1005 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1000 q1004
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q879) :); have q1021 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1013 q1020 q887 :); have q1022 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1005 q1021 :);
       have q1033 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1030 q1032 q886 :); have q1047 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1041 q1046 q884 :);
       have q1048 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1033 q1047 :); have q1049 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1022 q1048 :);
       have q1060 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1053 q1059 q883 :); have q1066 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1064 q1065 q882 :);
       have q1067 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1060 q1066 :); have q1069 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q933 _ _ q101
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q900 q1058 q932 q101 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q619 q737 _ q101 q728))) q1068 q880 :); have q1086 := (fun (q893 : q90 ≤ q871) =>
       have q1081 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q933 _ q90 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q932 q900 q90
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q616 q660 q931 q90 q917))) q1080 q893 :); have q1082 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1069 q1081 :);
       have q1083 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1067 q1082 :); have q1084 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1049 q1083 :); have q1085 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q990 q1084 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q1085 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1086 :) :);
       have q1089 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1088 q473 q555 q440 q547 q522 q506 q854 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
       (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q8 10) (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q8 5) (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q8 3) (log_neg_eq_log q54) (log_inv q8) :);
       have q1090 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q878 q1089 (OAI.NumberTheory.HeckeWeil.Money.DB.negGt _ q472) :); have q1091 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q864 q868 q1090 :);
       have q1092 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q857 q1091 :); let q1097 := (log q20 :); let q1098 := (log q62 :); let q1099 := (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1098 :); let q1109 := (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q94 :); let q1111 := (q87 + q91 :); let q1113 := (q72 + q75 :);
       let q1134 := (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q55 :); let q1135 := (q1133 + (q1134 + OAI.NumberTheory.HeckeWeil.Money.scale 40000 q10) :);
       let q1136 := (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q58 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 q60 :); have q1137 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q62 :);
       have q1138 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40000 q20) _ q1137 :); have q1139 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1136 _ q1138 :);
       have q1140 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1135 _ q1139 :); let q1141 := (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q72 :); let q1142 := (OAI.NumberTheory.HeckeWeil.Money.scale 330690000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1141 :); let q1143 := (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q75 :); let q1144 := (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q80 :); let q1145 := (q1143 + q1144 :);
       let q1146 := (q1142 + q1145 :); let q1147 := (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q87 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q91 :); let q1148 := (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q94 :);
       let q1149 := (q1148 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q96 :); let q1150 := (q1147 + q1149 :); let q1151 := (q1146 + q1150 :); have q1152 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1151 _ q1140 :);
       have q1153 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1150 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q1142 _ q1145 q72 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1141 _ _ q72
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q72))) :); let q1154 := (OAI.NumberTheory.HeckeWeil.Money.scale 40000 q20 + q107 :); let q1155 := (q1136 + q1154 :); let q1156 := (q1135 + q1155 :);
       have q1157 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1156 _ q1153 :); have q1160 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1155 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40000 _ _ q1133 q10
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40000 _ _ q1134 q10 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40000 q10))) :); let q1161 := (OAI.NumberTheory.HeckeWeil.Money.scale 20000 q72 :);
       let q1162 := (OAI.NumberTheory.HeckeWeil.Money.scale 330690000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1161 :); let q1163 := (q1162 + q1145 + q1150 :);
       have q1164 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1163 _ q1160 :); let q1165 := (q1134 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q10 :); let q1166 := (q1133 + q1165 :); let q1167 := (q1166 + q1155 + q1163 :);
       have q1168 := (OAI.NumberTheory.HeckeWeil.Money.payScale 10000 4 q1167 (q1156 + q1163) q10 q1164 :); have q1169 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1166 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q1136 _ q1154 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q58))) :);
       have q1170 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1163 _ q1169 :); have q1171 := (OAI.NumberTheory.HeckeWeil.Money.payScale 10000 1 q1167
       (q1166 + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 q58 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 q60 + q1154) + q1163) q58 q1170 :); have q1175 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q60 :);
       have q1176 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000 q58) _ q1175 :); have q1177 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1154 _ q1176 :);
       have q1178 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1166 _ q1177 :); have q1179 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1163 _ q1178 :);
       have q1180 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q58 :); have q1181 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q60) _ q1180 :);
       have q1182 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1154 _ q1181 :); have q1183 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1166 _ q1182 :);
       have q1184 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1163 _ q1183 :); have q1185 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1184 :); have q1188 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q60 :);
       have q1189 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q58) _ q1188 :); have q1190 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1154 _ q1189 :);
       have q1191 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1166 _ q1190 :); have q1192 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1163 _ q1191 :); have q1193 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1150 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1145 _ q1162 q75 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q1143 _ q1144 q75 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q75))) :);
       let q1194 := (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q58 + q152 :); let q1195 := (q1194 + q1154 :); let q1196 := (q1166 + q1195 :); have q1197 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1196 _ q1193 :);
       let q1202 := (OAI.NumberTheory.HeckeWeil.Money.scale 20000 q75 + q1144 :); let q1203 := (q1162 + q1202 :); have q1204 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1203 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q1147 q1149 q87 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q204 _ _ q87 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q87))) :);
       have q1205 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1196 _ q1204 :); have q1206 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1195 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1165 _ q1133 q55
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q1134 _ _ q55 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q55))) :); let q1207 := (q204 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q91 + q1149 :);
       have q1208 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1203 + q1207) _ q1206 :); have q1211 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1203 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q1149 q91
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q204 q91 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q91))) :); let q1212 := (OAI.NumberTheory.HeckeWeil.Money.scale 20000 q55 :);
       let q1213 := (q1212 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q10 :); have q1214 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q1133 + q1213 + q1195) _ q1211 :);
       have q1215 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1195 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q1133 _ q1213 q51 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1132 _ _ q51
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q51))) :); let q1216 := (q204 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q91 + q1149 :); have q1217 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1203 + q1216) _ q1215 :);
       have q1221 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q72 :); have q1222 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 330690000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1221 :); have q1223 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1145 _ q1222 :); have q1224 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1216 _ q1223 :);
       let q1227 := (q1226 + q1213 :); let q1228 := (q1227 + q1195 :); have q1229 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1228 _ q1224 :); have q1230 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1162 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q1143 _ q1144 q75 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q75)) :); have q1231 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1216 _ q1230 :);
       have q1232 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1228 _ q1231 :); have q1233 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1229 q1232 :);
       have q1234 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1216 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1145 _ q1142 q80 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1144 _ q1143 q80
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q80))) :); have q1235 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1228 _ q1234 :); let q1238 := (q1143 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 q80 :);
       let q1239 := (q1142 + q1238 :); have q1240 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q94 :); have q1241 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q96) _ q1240 :);
       have q1242 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q204 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q91) _ q1241 :); have q1243 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1239 _ q1242 :);
       have q1244 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1228 _ q1243 :); have q1245 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q87 :); have q1246 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 0 q91) _ q1245 :); have q1247 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q318 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q96) _ q1246 :);
       have q1248 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1239 _ q1247 :); have q1249 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1228 _ q1248 :); have q1251 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q87) _ q1250 :); have q1252 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q318 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q96) _ q1251 :);
       have q1253 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1239 _ q1252 :); have q1254 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1228 _ q1253 :);
       have q1255 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1249 q1254 :); have q1261 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1239 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q1147 q96
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q345 _ q318 q96 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q96))) :); have q1262 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1228 _ q1261 :);
       let q1263 := (q1147 + (q318 + q345) :); have q1264 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1263 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q1142 _ q1238 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q1141 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 330690000 10000 _))) :); have q1265 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1228 _ q1264 :);
       let q1266 := (OAI.NumberTheory.HeckeWeil.Money.scale 330700000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1141 + q1238 :); have q1267 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1266 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q1147 q94 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q318 q1148 q345 q94 q1240)) :); have q1268 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1228 _ q1267 :);
       have q1269 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1265 q1268 :); have q1272 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1227 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40000 _ q1154 q1194 q20
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40000 _ _ q107 q20 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40000 q20))) :); let q1273 := (q1147 + (q1148 + q345) :); let q1274 := (q1266 + q1273 :);
       have q1275 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1274 _ q1272 :); let q1276 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 q20 + q107 :); let q1277 := (q1194 + q1276 :);
       have q1278 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1277 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40000 q1213 _ q1226 q10 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40000 _ _ q1212 q10
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40000 q10))) :); have q1279 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1274 _ q1278 :); let q1284 := (q1212 + OAI.NumberTheory.HeckeWeil.Money.scale 40000 q10 :);
       have q1285 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1284 _ q1283 :); have q1286 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1277 _ q1285 :);
       have q1287 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1274 _ q1286 :); let q1288 := (OAI.NumberTheory.HeckeWeil.Money.scale 40000 1 + q1225 + q1284 + q1277 :); let q1289 := (q1288 + q1274 :);
       have q1290 := (OAI.NumberTheory.HeckeWeil.Money.payScale 33068 6931 q1289 (q1226 + q1284 + q1277 + q1274) 1 q1287 :); have q1292 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1141 _ q1291 :);
       have q1293 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1238 _ q1292 :); have q1294 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1273 _ q1293 :);
       have q1295 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1288 _ q1294 :); let q1296 := (q1288 + (OAI.NumberTheory.HeckeWeil.Money.scale 661380000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1141 + q1238 + q1273) :); have q1297 := (OAI.NumberTheory.HeckeWeil.Money.payScale 33068 10000 q1289 q1296 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1295 :);
       have q1299 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1273 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 330690000 q1142 _ q1238 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 330690000 _ _ q1141 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 330690000 330690000 _))) :); have q1300 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1288 _ q1299 :); let q1301 := (q1239 + q1273 :); let q1302 := (q1288 + q1301 :);
       have q1303 := (OAI.NumberTheory.HeckeWeil.Money.payScale 33069 10000 q1302 q1296 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1300 :); have q1306 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1284 _ q1305 :);
       have q1307 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1277 _ q1306 :); have q1308 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1301 _ q1307 :);
       let q1309 := (OAI.NumberTheory.HeckeWeil.Money.scale 229274308 1 + q1225 + q1284 :); let q1310 := (q1309 + q1277 :); have q1311 := (OAI.NumberTheory.HeckeWeil.Money.payScale 33069 6932 q1302 (q1310 + q1301) 1 q1308 :);
       have q1315 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1142 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1144 _ q1143 q80 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q80)) :);
       have q1316 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1273 _ q1315 :); have q1317 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1310 _ q1316 :); have q1318 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1146 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q1149 q1147 q96 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q345 _ q1148 q96 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q96))) :);
       have q1319 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1310 _ q1318 :); have q1321 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20000 q60 :); have q1322 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q58) _ q1321 :); have q1323 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1276 _ q1322 :); have q1324 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1309 _ q1323 :);
       have q1325 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1151 _ q1324 :); have q1326 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1325 :); let q1327 := (q1136 + q1276 :);
       have q1328 := (OAI.NumberTheory.HeckeWeil.Money.payScale 5000 4 (q1309 + q1327 + q1151) (q1310 + q1151) q564 q1326 :); have q1329 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 15000 5000 q55 :);
       have q1330 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40000 q10) _ q1329 :); have q1331 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 229274308 1 + q1225) _ q1330 :); have q1332 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1327 _ q1331 :); have q1333 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1151 _ q1332 :);
       have q1334 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1333 :); have q1339 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 15000 q55 + OAI.NumberTheory.HeckeWeil.Money.scale 40000 q10) _ q1338 :); have q1340 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1327 _ q1339 :);
       have q1341 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1151 _ q1340 :); have q1342 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40000 q20 :); have q1343 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q107 _ q1342 :);
       have q1344 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1136 _ q1343 :); let q1345 := (q1226 + (OAI.NumberTheory.HeckeWeil.Money.scale 15000 q55 + OAI.NumberTheory.HeckeWeil.Money.scale 40000 q10) :);
       have q1346 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1345 _ q1344 :); have q1347 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1151 _ q1346 :); have q1348 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q20 :);
       have q1349 := (OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ q1348 :); have q1357 := (fun (q1350 : q62 < 0) (q1351 : q61 ≤ 0) => have q1355 := (fun (q1352 : q20 ≤ 0) =>
       have q1353 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBB _ _ q1351 q1352 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q1353 q1350 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1355 :) :);
       let q1361 := (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q62 :); let q1362 := (q1136 + (OAI.NumberTheory.HeckeWeil.Money.scale 40000 q20 + q1361) :); let q1363 := (-q62 :);
       have q1364 := (OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 (q1345 + q1362 + q1151) (q1345 + q1155 + q1151) q1363 (@OAI.NumberTheory.HeckeWeil.Money.payNeg 10000 _ _ q62
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q1151 q62 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1155 _ q1345 q62 q1139))) :); have q1365 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 12500 2500 q55 :);
       have q1366 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40000 q10) _ q1365 :); have q1367 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1226 _ q1366 :);
       have q1368 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1362 _ q1367 :); have q1369 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1151 _ q1368 :); have q1370 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1369 :);
       have q1377 := (fun (q1371 : q1099 < q90) (q1372 : q55 < 0) => have q1375 := (fun (q1373 : q578 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4 q1363) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _
       (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q578 q90 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.left q55) _ _ q1099 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q1363 q1098
       (@OAI.NumberTheory.HeckeWeil.Money.Bridge.left q62) 2) q1372 q1373) q1371 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1375 :) :);
       let q1385 := (OAI.NumberTheory.HeckeWeil.Money.scale 12500 q55 + OAI.NumberTheory.HeckeWeil.Money.scale 40000 q10 :); have q1386 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1385 _ q1384 :);
       have q1387 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1362 _ q1386 :); have q1388 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1151 _ q1387 :); have q1389 := (OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4
       (q1133 + q1385 + q1362 + q1151) (q1226 + q1385 + q1362 + q1151) q51 q1388 :); have q1390 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1362 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2500 _ q1385 q1133 q55
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2500 q1134 _ _ q55 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 2500 q55))) :); have q1391 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1151 _ q1390 :);
       have q1392 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1391 :); have q1401 := (fun (q1093 : q1094 ≤ q1096 → q1097 ≤ log q10 → q1098 = q1094 + q1097 → q85 = q585 → q101 ≤ q83 → q101 = q590 → log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) ≤ q70 → OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) → log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0) → OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 → OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → q100 = q599 → q90 = q85 → q82 = q602 → q1095 = OAI.NumberTheory.HeckeWeil.Money.scale 4 q70 → q1099 < q90) (q1100 : q874 < q578) (q1101 : q1094 ≤ q1096) (q1102 : q579 < q578)
       (q1103 : q61 ≤ 0) (q1104 : q55 < 0) (q1105 : q85 = q585) (q1106 : q101 ≤ q83) (q1107 : q101 = q590) (q1108 : q96 = q1109) (q1110 : q94 = q1111) (q1112 : q80 = q1113) (q1114 : q80 < q96) (q1115 : log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) ≤ q70) (q1116 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q1117 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) (q1118 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
       (q1119 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q1120 : q20 ≤ q10) (q1121 : q100 = q599) (q1122 : q91 = q51)
       (q1123 : q87 = q55) (q1124 : q90 = q85) (q1125 : q82 = q602) (q1126 : q75 = q60) (q1127 : q60 = q60) (q1128 : OAI.NumberTheory.HeckeWeil.Money.scale 1 q58 = OAI.NumberTheory.HeckeWeil.Money.scale 4 q10) (q1129 : q72 = q62)
       (q1130 : q1095 = OAI.NumberTheory.HeckeWeil.Money.scale 4 q70) => have q1158 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1129 :); have q1159 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1152 q1157 q1158 :);
       have q1172 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1128 :); have q1173 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1168 q1171 q1172 :); have q1174 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1159 q1173 :);
       have q1186 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1127 :); have q1187 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1179 q1185 q1186 :); have q1198 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1126 :);
       have q1199 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1192 q1197 q1198 :); have q1200 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1187 q1199 :);
       have q1201 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1174 q1200 :); have q1209 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1123 :);
       have q1210 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1205 q1208 q1209 :); have q1218 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1122 :);
       have q1219 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1214 q1217 q1218 :); have q1220 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1210 q1219 :); have q1236 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1112 :);
       have q1237 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1233 q1235 q1236 :); have q1256 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1110 :);
       have q1257 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1244 q1255 q1256 :); have q1258 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1237 q1257 :);
       have q1259 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1220 q1258 :); have q1260 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1201 q1259 :); have q1270 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1108 :);
       have q1271 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1262 q1269 q1270 :); have q1280 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1275 q1279 q1120 :);
       have q1281 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1271 q1280 :); have q1298 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1290 q1297 q1119 :);
       have q1312 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1303 q1311 q1118 :); have q1313 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1298 q1312 :);
       have q1314 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1281 q1313 :); have q1320 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1317 q1319 q1114 :);
       have q1335 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1328 q1334 q1102 :); have q1336 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1320 q1335 :);
       have q1393 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1389 q1392 q1100 :); have q1399 := (fun (q1131 : q62 < 0) => have q1358 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1357 q1131 q1103 :);
       have q1359 := (OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ q1349 q1358 :); have q1360 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1341 q1347 q1359 :);
       have q1378 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q1358 q1120 :); have q1379 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogM _ _ q1131 :);
       have q1380 := (q1093 q1101 q1378 q1379 q1105 q1106 q1107 q1115 q1116 q1117 q1118 q1119 q1121 q1124 q1125 q1130 :); have q1381 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1377 q1380 q1104 :);
       have q1382 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1364 q1370 q1381 :); have q1394 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1382 q1393 :);
       have q1395 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1360 q1394 :); have q1396 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1336 q1395 :); have q1397 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1314 q1396 :);
       have q1398 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1260 q1397 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1398 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1399 :) :);
       let q1418 := (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q1098 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q1094 :); let q1419 := (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q1097 :); let q1420 := (q1419 + q608 :);
       let q1421 := (q1418 + q1420 :); have q1425 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1421 _ q1424 :); let q1426 := (q619 + (OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) :); let q1427 := (q617 + q1426 :);
       have q1428 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1427 _ q1425 :); have q1433 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1421 _ q1432 :);
       have q1434 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1427 _ q1433 :); let q1436 := (OAI.NumberTheory.HeckeWeil.Money.scale 5946951618684 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8580344520000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1435 + q1421 + q1427 :); have q1437 := (OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 4 q1436
       (OAI.NumberTheory.HeckeWeil.Money.scale 5946951618684 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8580344520000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (q1430 + OAI.NumberTheory.HeckeWeil.Money.scale 573440000 q70) + q1421 + q1427) q70 q1434 :); have q1443 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1421 _ q1442 :);
       have q1444 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1427 _ q1443 :); have q1445 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1444 :); have q1452 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1421 _ q1451 :);
       let q1453 := (q661 + q1426 :); have q1454 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1453 _ q1452 :);
       let q1456 := (OAI.NumberTheory.HeckeWeil.Money.scale 5946951618684 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8580344520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1455 + q1421 :);
       let q1457 := (OAI.NumberTheory.HeckeWeil.Money.scale 5946951618684 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8580344520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (q1430 + q1062) + q1421 :);
       have q1458 := (OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 10 (q1456 + q1453) (q1457 + q1453) q70 q1454 :); have q1466 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1421 _ q1465 :);
       let q1467 := (q661 + (q679 + (OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) :); have q1468 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1467 _ q1466 :); let q1470 := (q1469 + q1421 :);
       have q1471 := (OAI.NumberTheory.HeckeWeil.Money.payScale 204800000 2 (q1470 + q1467) (q1456 + q1467) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1468 :);
       have q1474 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q679 _ q1473 :); have q1475 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q661 _ q1474 :);
       have q1476 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1456 _ q1475 :); have q1477 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1471 q1476 :);
       have q1480 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q679 _ q1479 :); have q1481 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q661 _ q1480 :);
       have q1482 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1470 _ q1481 :); have q1484 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q661 + (q679 + (OAI.NumberTheory.HeckeWeil.Money.scale 409600000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q1421 q1469 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q1420 q1418 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q401 q608 q1419 _ q748))) :); have q1485 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ q100 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q661 q100 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q619 q679 _ q100 q668))) q1484 :);
       let q1490 := (q1469 + (q1418 + (q1419 + q401)) :); let q1491 := (q737 + (OAI.NumberTheory.HeckeWeil.Money.scale 409600000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) :); have q1492 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1491 _ q759 :); have q1493 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1490 _ q1492 :);
       have q1494 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1490 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q661 q1491 q83 q764) :); have q1495 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1493 q1494 :);
       have q1496 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1490 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q779 q1491 q85 q769) :); have q1498 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q1098 :);
       have q1499 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q1094) _ q1498 :); have q1500 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1419 + q401) _ q1499 :);
       have q1501 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1469 _ q1500 :); let q1502 := (q779 + q1491 :); have q1503 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1502 _ q1501 :);
       have q1505 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q1098) _ q1504 :); have q1506 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1419 + q401) _ q1505 :);
       have q1507 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1469 _ q1506 :); have q1508 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1502 _ q1507 :);
       let q1509 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 q1098 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q1094 :); have q1510 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1509 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q1419 _ q401 q1097 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q1097)) :); have q1511 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1469 _ q1510 :);
       have q1512 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1502 _ q1511 :); have q1513 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1508 q1512 :);
       let q1518 := (q1509 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q1097 + q401) :); have q1522 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1518 _ q1521 :);
       have q1523 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1502 _ q1522 :); let q1524 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8579934920000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1455 + q1518 + q1502 :); have q1525 := (OAI.NumberTheory.HeckeWeil.Money.payScale 858022164 6931 q1524 (q1469 + q1518 + q1502) 1 q1523 :);
       have q1529 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1518 _ q1528 :); have q1530 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1502 _ q1529 :);
       let q1531 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 17160156560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1455 + q1518 + q1502 :);
       have q1532 := (OAI.NumberTheory.HeckeWeil.Money.payScale 858022164 10000 q1524 q1531 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1530 :); have q1537 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1518 _ q1536 :);
       have q1538 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1502 _ q1537 :); let q1539 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8581172690000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1455 + q1518 + q1502 :); have q1540 := (OAI.NumberTheory.HeckeWeil.Money.payScale 857898387 10000 q1539 q1531 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1538 :);
       have q1543 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1518 _ q1542 :); have q1544 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1502 _ q1543 :);
       let q1545 := (OAI.NumberTheory.HeckeWeil.Money.scale 5946951618684 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8581172690000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1455 + q1518 + q1502 :);
       have q1546 := (OAI.NumberTheory.HeckeWeil.Money.payScale 857898387 6932 q1539 q1545 1 q1544 :); have q1552 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1518 _ q1551 :);
       have q1553 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1502 _ q1552 :); let q1554 := (OAI.NumberTheory.HeckeWeil.Money.scale 5946951618684 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8580221640000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1455 + q1518 :); let q1555 := (q1554 + q1502 :); have q1556 := (OAI.NumberTheory.HeckeWeil.Money.payScale 50000 19021 q1555 q1545 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1553 :); have q1557 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1554 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 204800000 q1491 _ q779 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 204800000 _ _ q737 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 204800000 _ _ _ _ q1472))) :); have q1558 := (OAI.NumberTheory.HeckeWeil.Money.payScale 50000 4096 q1555
       (q1554 + (q779 + (q737 + (OAI.NumberTheory.HeckeWeil.Money.scale 409600000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q1557 :); have q1561 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q737 _ q1560 :);
       have q1562 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q779 _ q1561 :); have q1563 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1554 _ q1562 :);
       have q1567 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1518 _ q1566 :); have q1568 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q779 + (q737 + (OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q1567 :); let q1573 := (q1572 + q1518 :);
       have q1574 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1573 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q779 _ q1426 q83 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q614 q778 q83
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q444 q613 q612 q83 q762))) :); let q1576 := (q614 + q778 + q1426 :); have q1577 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1576 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q1572 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q1420 q1509 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q401 q608 q1419 _ q748))) :);
       let q1580 := (q1509 + q1420 :); let q1581 := (q1572 + q1580 :); have q1582 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1581 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q617 _ q1426 q90
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q778 q614 q90 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q616 q660 q615 q90 q917))) :); have q1586 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1580 _ q1585 :);
       have q1587 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1427 _ q1586 :); have q1589 := (OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (q1581 + q1427) (q1588 + q1580 + q1427) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1587 :); have q1590 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1427 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q1580 _ q1588 q1098
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q1509 _ q1420 q1098 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ _ q1098 q1498))) :); have q1591 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1589 q1590 :);
       have q1593 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1427 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q1421 _ q1588 q1094 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q1418 _ q1420 q1094
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ q1094 q1504))) :); have q1597 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1421 _ q1596 :);
       have q1598 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1427 _ q1597 :); have q1599 := (OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 1 (q1588 + q1421 + q1427) q1436 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1598 :); have q1600 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1599 q1428 :); have q1608 := (fun (q1402 : q1094 ≤ q1096) (q1403 : q1097 ≤ log q10)
       (q1404 : q1098 = q1094 + q1097) (q1405 : q85 = q585) (q1406 : q101 ≤ q83) (q1407 : q101 = q590) (q1408 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) ≤ q70) (q1409 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q1410 : log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
       (q1411 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
       (q1412 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q1413 : q100 = q599) (q1414 : q90 = q85) (q1415 : q82 = q602)
       (q1416 : q1095 = OAI.NumberTheory.HeckeWeil.Money.scale 4 q70) => have q1438 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1416 :); have q1439 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1428 q1437 q1438 :);
       have q1446 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1415 :); have q1447 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1445 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q1427 _ _ q82
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q617 _ q1426 q82 q640)) q1446 :); have q1448 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1439 q1447 :); have q1459 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1413 :);
       have q1460 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1458 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q1453 _ q1456 q100 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q1426 _ q661 q100
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q619 q679 _ q100 q668))) q1459 :); have q1461 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 40960000 _ _ _ q85 q90
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ q85 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q1426 q85 q649)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ q90
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q661 q1426 q90 q652)) (@OAI.NumberTheory.HeckeWeil.Money.flipEq q90 q85 q1414)) q1460 :); have q1462 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1448 q1461 :);
       have q1483 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1477 q1482 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1410) :); have q1486 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1407 :);
       have q1487 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1485 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ q101 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q661 q101
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q619 q737 _ q101 q728))) q1486 :); have q1488 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1483 q1487 :); have q1489 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1405 :);
       have q1497 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1495 q1496 q1489 :); have q1514 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1503 q1513 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q1098 _ q1404) :);
       have q1515 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1497 q1514 :); have q1516 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1488 q1515 :); have q1517 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1462 q1516 :);
       have q1533 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1525 q1532 q1412 :); have q1547 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1540 q1546 q1411 :);
       have q1548 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1533 q1547 :); have q1559 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1556 q1558 q1409 :);
       have q1569 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1563 q1568 q1408 :); have q1570 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1559 q1569 :);
       have q1571 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1548 q1570 :); have q1575 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ q101
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q1426 _ q779 q101 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q619 q737 _ q101 q728))) q1574 q1406 :); have q1578 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q1573 _ q1097 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q1518 q1572 q1097 q1510)) q1577 q1403 :);
       have q1579 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1575 q1578 :); have q1601 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1593 q1600 q1402 :); have q1606 := (fun (q1417 : q90 ≤ q1099) =>
       have q1592 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1582 q1591 q1417 :); have q1602 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1592 q1601 :);
       have q1603 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1579 q1602 :); have q1604 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1571 q1603 :); have q1605 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1517 q1604 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q1605 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1606 :) :); have q1609 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1608 :);
       let q1683 := (q57 + (q59 + (OAI.NumberTheory.HeckeWeil.Money.scale 2236740 q60 + OAI.NumberTheory.HeckeWeil.Money.scale 745580 q62)) :); let q1684 := (q1683 + q549 :);
       have q1685 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1684 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8192 _ _ q103 q90 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192 q92 q478 q84 q90
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192 _ q194 q89 q90 q186))) :); have q1689 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q78 _ q1688 :);
       have q1690 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1683 _ q1689 :); have q1691 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q1690 :); have q1692 := (OAI.NumberTheory.HeckeWeil.Money.payScale 8192 2
       (q1684 + q104) (q1683 + (q273 + q78) + q104) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1691 :); have q1693 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1692
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8192 _ _ q104 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192 _ _ q1683 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8192 q273 q69 q78 _ q257))) :);
       let q1712 := (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1141 :); let q1713 := (q1712 + q1145 + q1150 :);
       let q1715 := (q1134 + OAI.NumberTheory.HeckeWeil.Money.scale 52272 q10 :); let q1716 := (q1714 + q1715 :); have q1717 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 52272 q67) _ q1137 :);
       let q1718 := (OAI.NumberTheory.HeckeWeil.Money.scale 13068 q58 + OAI.NumberTheory.HeckeWeil.Money.scale 23068 q60 :); have q1719 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1718 _ q1717 :);
       have q1720 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1716 _ q1719 :); have q1721 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1713 _ q1720 :);
       let q1722 := (q107 + OAI.NumberTheory.HeckeWeil.Money.scale 52272 q67 :); let q1723 := (q1718 + q1722 :); let q1724 := (q1716 + q1723 :); have q1725 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1724 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q1150 q72 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q1712 _ q1145 q72 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1141 q1161 _ q72 q1221))) :);
       have q1728 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 52272 q10 :); have q1729 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1134 _ q1728 :); have q1730 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1714 _ q1729 :);
       have q1731 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1723 _ q1730 :); let q1732 := (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1161 :);
       let q1733 := (q1732 + q1145 + q1150 :); have q1734 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1733 _ q1731 :); let q1735 := (q1714 + q1165 :); let q1736 := (q1735 + q1723 + q1733 :);
       have q1737 := (OAI.NumberTheory.HeckeWeil.Money.payScale 13068 4 q1736 (q1724 + q1733) q10 q1734 :); have q1738 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1735 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13068 q1718 _ q1722 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13068 _ _ _ q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 13068 13068 q58))) :);
       have q1739 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1733 _ q1738 :); have q1740 := (OAI.NumberTheory.HeckeWeil.Money.payScale 13068 1 q1736
       (q1735 + (OAI.NumberTheory.HeckeWeil.Money.scale 26136 q58 + OAI.NumberTheory.HeckeWeil.Money.scale 23068 q60 + q1722) + q1733) q58 q1739 :); have q1744 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 13068 q60 :);
       have q1745 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 26136 q58) _ q1744 :); have q1746 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1722 _ q1745 :);
       have q1747 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1735 _ q1746 :); have q1748 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1733 _ q1747 :);
       have q1749 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 13068 13068 q58 :); have q1750 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q60) _ q1749 :);
       have q1751 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1722 _ q1750 :); have q1752 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1735 _ q1751 :);
       have q1753 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1733 _ q1752 :); have q1754 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1753 :); have q1757 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 13068 q58) _ q1188 :); have q1758 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1722 _ q1757 :); have q1759 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1735 _ q1758 :);
       have q1760 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1733 _ q1759 :); have q1761 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1732 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q1143 _ q1144 q75
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q75)) :); have q1762 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1150 _ q1761 :); let q1763 := (OAI.NumberTheory.HeckeWeil.Money.scale 13068 q58 + q152 :);
       let q1764 := (q1763 + q1722 :); let q1765 := (q1735 + q1764 :); have q1766 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1765 _ q1762 :); let q1771 := (q1732 + q1202 :);
       have q1772 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1771 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q1147 q1149 q87 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q204 _ _ q87 q1245)) :);
       have q1773 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1765 _ q1772 :); have q1774 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q55 :); have q1775 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 0 q10) _ q1774 :); have q1776 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1714 _ q1775 :); have q1777 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1764 _ q1776 :);
       have q1778 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1771 + q1207) _ q1777 :); have q1781 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1771 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q1149 q91
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q204 q91 q1250)) :); have q1782 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q1714 + q1213 + q1764) _ q1781 :);
       have q1783 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1771 + q1216) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q1764 q51 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q1714 _ q1213 q51
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1132 q1225 _ q51 q1383))) :); let q1788 := (q1787 + q1213 :); let q1789 := (q1788 + q1764 :); have q1790 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1789 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q1216 q72 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q1712 q1732 q1145 q72 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1141 q1161 _ q72 q1221))) :);
       have q1791 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1790 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q1789 q75 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q1771 q1216 q75 q1761)) :);
       have q1792 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1712 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1144 _ q1143 q80 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q80)) :);
       have q1793 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1216 _ q1792 :); have q1794 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1789 _ q1793 :); let q1798 := (q1712 + q1238 :);
       have q1799 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1798 _ q1242 :); have q1800 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1789 _ q1799 :); have q1801 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q1789 q87 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q1798 q87 q1247)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q1789 q91
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q1798 q91 q1252)) :); have q1806 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1798 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q1147 q96
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q345 _ q318 q96 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q96))) :); have q1807 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1789 _ q1806 :);
       have q1808 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1263 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q1712 _ q1238 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q1141 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _))) :); have q1809 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1789 _ q1808 :); let q1810 := (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1141 :); let q1811 := (q1810 + q1238 :); have q1812 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1811 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q1147 q94
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q318 q1148 q345 q94 q1240)) :); have q1813 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1789 _ q1812 :);
       have q1814 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1809 q1813 :); have q1817 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1788 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 52272 _ q1722 q1763 q67
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 52272 q483 _ q107 q67 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 52272 q67))) :); let q1818 := (q1811 + q1273 :);
       have q1819 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1818 _ q1817 :); let q1820 := (q1763 + (q107 + q483) :); have q1821 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1820 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 52272 q1213 _ q1787 q10 (@OAI.NumberTheory.HeckeWeil.Money.payRight 52272 _ _ q1212 q10 q1728)) :); have q1822 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1818 _ q1821 :);
       have q1825 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1810 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1144 _ q1143 q80 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q80)) :);
       have q1826 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1273 _ q1825 :); let q1827 := (q1787 + (q1212 + OAI.NumberTheory.HeckeWeil.Money.scale 52272 q10) :); let q1828 := (q1827 + q1820 :);
       have q1829 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1828 _ q1826 :); let q1830 := (q1810 + q1145 :); have q1831 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1830 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q1149 q1147 q96 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q345 _ q1148 q96 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q96))) :);
       have q1832 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1828 _ q1831 :); have q1834 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1827 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 52272 _ q1722 q1763 q67
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 52272 q483 _ q107 q67 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 52272 q67))) :); let q1835 := (q1830 + q1150 :);
       have q1836 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1835 _ q1834 :); have q1840 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 23068 q60 :); have q1841 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 13068 q58) _ q1840 :); have q1842 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1722 _ q1841 :); have q1843 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1827 _ q1842 :);
       have q1844 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1835 _ q1843 :); have q1845 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1844 :); have q1846 := (OAI.NumberTheory.HeckeWeil.Money.payScale 5767 4
       (q1827 + q1723 + q1835) (q1827 + q1764 + q1835) q564 q1845 :); have q1847 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 14233 5767 q55 :); have q1848 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 52272 q10) _ q1847 :); have q1849 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1787 _ q1848 :); have q1850 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1723 _ q1849 :);
       have q1851 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1835 _ q1850 :); have q1852 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1851 :);
       let q1855 := (OAI.NumberTheory.HeckeWeil.Money.scale 14233 q55 + OAI.NumberTheory.HeckeWeil.Money.scale 52272 q10 :); have q1856 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1855 _ q1854 :);
       have q1857 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1723 _ q1856 :); have q1858 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1835 _ q1857 :); have q1859 := (OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4
       (q1714 + q1855 + q1723 + q1835) (q1787 + q1855 + q1723 + q1835) q51 q1858 :); have q1860 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1723 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2500 _ q1855 q1714 q55
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2500 _ _ _ q55 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 11733 2500 q55))) :); have q1861 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1835 _ q1860 :);
       have q1862 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1861 :); let q1865 := (q1718 + (q1361 + OAI.NumberTheory.HeckeWeil.Money.scale 52272 q67) :);
       let q1868 := (OAI.NumberTheory.HeckeWeil.Money.scale 11733 q55 + OAI.NumberTheory.HeckeWeil.Money.scale 52272 q10 :); have q1869 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1868 _ q1867 :);
       have q1870 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1865 _ q1869 :); have q1871 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1835 _ q1870 :); let q1873 := (q1714 + q1868 :);
       have q1874 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1733 4 (q1872 + q1868 + q1865 + q1835) (q1873 + q1865 + q1835) 1 q1871 :); have q1875 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 1733 q55 :);
       have q1876 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 52272 q10) _ q1875 :); have q1877 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1872 _ q1876 :);
       have q1878 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1865 _ q1877 :); have q1879 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1835 _ q1878 :); have q1880 := (OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1879 :);
       have q1883 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1141 _ q1882 :); have q1884 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1145 _ q1883 :);
       have q1885 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1150 _ q1884 :); let q1886 := (q1872 + q1715 + q1865 :); have q1887 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1886 _ q1885 :); let q1888 := (q1886 + q1713 :);
       have q1889 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q1888 (q1886 + q1835) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1887 :); have q1890 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q1888
       (q1716 + q1865 + q1713) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q1886 _ q1713 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ q1716 q1865 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q1872 q1714 q1715 _ q1867))) :); have q1899 := (fun (q1695 : q72 = q62) (q1696 : OAI.NumberTheory.HeckeWeil.Money.scale 1 q58 = OAI.NumberTheory.HeckeWeil.Money.scale 4 q10)
       (q1697 : q60 = q60) (q1698 : q75 = q60) (q1699 : q87 = q55) (q1700 : q91 = q51) (q1701 : q80 = q1113) (q1702 : q94 = q1111) (q1703 : q96 = q1109) (q1704 : q67 ≤ q10) (q1705 : q80 < q96) (q1706 : 0 < q67) (q1707 : q579 < q578)
       (q1708 : q874 < q578) (q1709 : 0 ≤ q62) (q1710 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
       have q1726 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1695 :); have q1727 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1721 q1725 q1726 :); have q1741 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1696 :);
       have q1742 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1737 q1740 q1741 :); have q1743 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1727 q1742 :);
       have q1755 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1697 :); have q1756 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1748 q1754 q1755 :); have q1767 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1698 :);
       have q1768 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1760 q1766 q1767 :); have q1769 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1756 q1768 :);
       have q1770 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1743 q1769 :); have q1779 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1699 :);
       have q1780 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1773 q1778 q1779 :); have q1784 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1700 :);
       have q1785 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1782 q1783 q1784 :); have q1786 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1780 q1785 :); have q1795 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1701 :);
       have q1796 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1791 q1794 q1795 :); have q1797 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1702 :);
       have q1802 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1800 q1801 q1797 :); have q1803 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1796 q1802 :);
       have q1804 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1786 q1803 :); have q1805 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1770 q1804 :); have q1815 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1703 :);
       have q1816 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1807 q1814 q1815 :); have q1823 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1819 q1822 q1704 :);
       have q1824 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1816 q1823 :); have q1833 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1829 q1832 q1705 :); have q1837 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 52272 _) q1836 q1706 :); have q1838 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1833 q1837 :); have q1839 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1824 q1838 :);
       have q1853 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1846 q1852 q1707 :); have q1863 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1859 q1862 q1708 :);
       have q1864 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1853 q1863 :); have q1891 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1889 q1890 q1710 :); have q1897 := (fun
       (q1711 : OAI.NumberTheory.HeckeWeil.Money.scale 4 1 < q578) => have q1881 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1874 q1880 q1711 :); have q1892 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1881 q1891 :);
       have q1893 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ q62 (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _)
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q1835 q62 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1723 _ _ q62 q1719)) q1709) q1892 :); have q1894 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1864 q1893 :);
       have q1895 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1839 q1894 :); have q1896 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1805 q1895 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1896 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1897 :) :); have q1908 := (fun (q50 : (¬rexp (q8 ^ 3) * rexp (-(q15 / q8)) * 2 ≤ rexp (-4 * q10) * rexp (q20 * (-q9 + -q9)) :)) =>
       have q395 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q394 q50 :); have q396 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q395 :); have q397 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q307
       (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q396) :); have q398 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q397 :); have q399 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q398 :);
       have q400 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q339 q351 q399 :); have q476 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q400 q475 :); have q535 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q527 q534
       (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q307 q396) :); have q536 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q523 q535 :); have q537 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q508 q536 :);
       have q538 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q476 q537 :); have q1681 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1401 q1609 q1090 q1670 q856 q1680
       (OAI.NumberTheory.HeckeWeil.Money.DB.negGt _ q472) q473 q555 q440 q398 q328 q308
       (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q307 q396) q522 q506 q854 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower q19 (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q8 10)
       (log_exp q51) (log_exp q55) (log_neg_eq_log q54) (log_inv q8) (log_exp q60) q140 q126 (log_exp q62) (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q8 4) :); have q1682 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 745580 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 745580 _ _ q561 q62 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 745580 q110 _ q549 q62 q66)) q1681 :);
       have q1900 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1899 (log_exp q62) q126 q140 (log_exp q60) (log_exp q55) (log_exp q51) q308 q328 q398 q437
       (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q307 q396) q429 q856 q1090 q1681 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper :); have q1901 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.Bridge.left q55) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 1) _ q1694 (OAI.NumberTheory.HeckeWeil.Money.DB.negGt _ q472) q1900 :);
       have q1902 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1685 q1693 q1901 :); have q1903 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1682 q1902 :);
       have q1904 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1092 q1903 :); have q1905 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q558 q1904 :); have q1906 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q538 q1905 :);
       have q1907 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q334 q1906 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1907 :) :); have q1909 := (Eq.mpr (id q49) (Classical.byContradiction q1908) :); have q1910 := (Eq.mpr (id q45)
       (Eq.mpr (id q46) (Eq.mpr (id q47) q1909)) :); have q1912 := (@pow_pos _ _ _ _ q1911 Real.instZeroLEOneClass (Classical.byContradiction q41) (DFunLike.coe Finsupp.degree q18) :);
       (@le_of_mul_le_mul_right _ _ _ _ _ _ _ (@MulPosStrictMono.toMulPosReflectLE _ _ _ _ q22) (LE.le.trans q42 q1910) q1912 :)
     exact @q1914)

end SAV.MX.Loc.ArrayData
