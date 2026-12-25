-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Seed.Inner.Contraction
public import OAI.NumberTheory.ShaAV.Analytic.Defs
import OAI.NumberTheory.ShaAV.Analytic.UltraLip
import OAI.NumberTheory.ShaAV.Analytic.Cauchy

/-!
# Weighted jet criterion for a stable inner patch

In the open unit polydisc at a finite world, we prescribe a target
system with weighted jets `X_i^(n i) - c`, for unit exponents and
small nonzero `c`.

The intended zeros have coordinate absolute values `ρ i = |c|^(1/(n i))`.
We use two estimates on the error (deviation from the exact diagonal
system): integrality at radius 1, and smallness compared to `|c|` at
radius `ρ`. For the second, high-weight terms are cheap because of the
scaling; the low-weight terms are controlled using the jet prescription
and the precision to which the target is achieved.

Then:
* On the closed inner polydisc, the contraction result applies.
* There are no zeros in the rest of the open unit polydisc, by
  interpolation of coefficient bounds.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.RankCircuits.EC.World
open MvPowerSeries
namespace SAV.Inner

variable {ι : Type*} {w : World} {n : ι → ℕ} {c : ℂ}
    {ρ : ι → ℝ} {f : ι → (ι → ℂ) → ℂ} {B : ℝ}

private theorem swap_pow {x : ℝ} (hx : 0 ≤ x) (t : ℝ) (k : ℕ) :
    (x ^ t) ^ k = (x ^ k) ^ t := by
  rw [← Real.rpow_mul_natCast hx, mul_comm, Real.rpow_natCast_mul hx]

private theorem coeff_unit {F : MvPowerSeries ι ℂ} (h : w.CoeffBound (fun _ => 1) F 1)
    (α : ι →₀ ℕ) : w.v (coeff α F) ≤ 1 := by
  simpa only [monomialValue_const, one_pow, mul_one] using h α

/-- Interpolate coefficient bounds between the unit and inner radii. -/
private theorem interpolate (hρ : ∀ i, 0 ≤ ρ i) {F : MvPowerSeries ι ℂ}
    (h₁ : w.CoeffBound (fun _ => 1) F 1) (h₂ : w.CoeffBound ρ F B)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    w.CoeffBound (fun i => ρ i ^ t) F (B ^ t) := by
  intro α
  have hmono : monomialValue α (fun i => ρ i ^ t) = monomialValue α ρ ^ t := by
    unfold monomialValue Finsupp.prod
    rw [← Real.finsetProd_rpow _ _ (fun i _ => pow_nonneg (hρ i) _)]
    exact Finset.prod_congr rfl fun i _ => swap_pow (hρ i) _ _
  have hm := monomialValue_nonneg α hρ
  have ha := w.v.nonneg (coeff α F)
  rw [hmono]
  apply le_trans _ (Real.rpow_le_rpow (mul_nonneg ha hm) (h₂ α) ht)
  rw [Real.mul_rpow ha hm]
  gcongr
  exact (Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge_of_imp ha (coeff_unit h₁ α) ht' (by simp))

/-- Conclusions of the analytic patch argument. -/
structure Patch (w : World) (n : ι → ℕ) (c : ℂ)
    (ρ : ι → ℝ) (f : ι → (ι → ℂ) → ℂ) : Prop where
  near : ∃ B, NearDiagonal w n c ρ f B
  inside (i) : ρ i < 1
  all_in {x} : x ∈ w.disc (fun _ => 1) → (∀ i, f i x = 0) → x ∈ w.cdisc ρ

private theorem patch_of_coeff [Fintype ι] [Mist.Ultra w.v]
    (hn : ∀ i, 0 < n i) (hu : ∀ i, w.v (n i : ℂ) = 1)
    (hp : ∀ i, 0 < ρ i) (hs : ∀ i, ρ i ^ n i = w.v c)
    (hr : ∀ i, ρ i < 1) (hB : 0 ≤ B) (hB' : B < w.v c)
    (h : ∀ i, ∃ E, w.HasSeries (fun _ => 1) (error n c f i) E ∧
      w.CoeffBound (fun _ => 1) E 1 ∧ w.CoeffBound ρ E B) :
    Patch w n c ρ f := by
  choose E serr e₁ e₂ using h
  have summ {x} (hx : x ∈ w.cdisc ρ) (i) := serr i x (cdisc_subset_disc _ hr hx)
  refine ⟨⟨B, hn, hu, hB', hB, hp, hs,
    fun hx i => (e₂ i).ultra_value hx (summ hx i),
    fun hx hy _ hd hxy i => (e₂ i).ultra_lip hx hy (summ hx i) (summ hy i) hd hxy⟩,
    hr, ?_⟩
  intro x hx hz j
  apply le_of_pow_le_pow_left₀ (hn j).ne' (hp j).le
  rw [hs]
  obtain ⟨i, -, hmax⟩ := Finset.univ.exists_max_image
    (fun i => w.v (x i) ^ n i) ⟨j, Finset.mem_univ _⟩
  apply (hmax j (Finset.mem_univ _)).trans
  by_contra! hc
  -- Interpolate precisely to a polydisc just containing this putative outer zero.
  obtain ⟨t, ⟨ht, ht'⟩, htval⟩ : w.v (x i) ^ n i ∈
      (fun t : ℝ => w.v c ^ t) '' Set.Ioo 0 1 := by
    have := (hB.trans_lt hB').ne'
    exact intermediate_value_Ioo' zero_le_one (by fun_prop (disch := exact Or.inl this))
      ⟨(Real.rpow_one _).trans_lt hc, (pow_lt_one₀ (w.v.nonneg _) (hx i)
        (hn i).ne').trans_eq (Real.rpow_zero _).symm⟩
  change w.v c ^ t = _ at htval
  have hd : x ∈ w.cdisc (fun i => ρ i ^ t) := by
    intro k
    refine le_of_pow_le_pow_left₀ (hn k).ne' (Real.rpow_nonneg (hp k).le _) ?_
    rw [swap_pow (hp k).le, hs, htval]
    exact hmax k (Finset.mem_univ _)
  have hint := interpolate (fun i => (hp i).le) (e₁ i) (e₂ i) ht.le ht'.le
  have he := (hint.ultra_value hd (serr i x hx)).trans_lt
    ((Real.rpow_lt_rpow hB hB' ht).trans_eq htval)
  rw [error, hz, zero_sub, w.v.map_neg] at he
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := DFunLike.coe (v w) (x i) ^ n i
   let q3 := DFunLike.coe (v w) c
   let q4 : ℝ := Tropic.Op.sub Mist.kit q2 q3
   let q5 := DFunLike.coe (v w) (x i ^ n i)
   let q6 : ℝ := Tropic.Op.sub Mist.kit q2 (DFunLike.coe (v w) (x i ^ n i - c))
   let q7 : (Tropic.Basis Mist.kit) := { base := 11, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => q3) (Tropic.fork Mist.kit 2 (fun h => q2) fun h => Tropic.Op.sub Mist.kit q5 q3))
                                           (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q5) fun h => q6) (Tropic.fork Mist.kit 6 (fun h => DFunLike.coe (v w) (x i ^ n i - c)) fun h => Tropic.Op.sub Mist.kit (DFunLike.coe (v w)
     (x i ^ n i - c)) q5)) }
   have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q7 0 q4 11 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q7 1 q3 11 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q7 2 q2 11 rfl rfl) (Tropic.Op.subRow Mist.kit q2 q3)
   have q9 := @Mist.Abs.pow ℂ Complex.instField (v w) (x i) (n i)
   have q10 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q7 4 q5 11 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q7 2 q2 11 rfl rfl) q9
   have q11 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q7 3 _ 11 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q7 1 q3 11 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q7 4 q5 11 rfl rfl) (Tropic.Op.subRow Mist.kit q5 q3)
   have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ (Tropic.Lin.rzPlus _ _ _ q11 _ q10)
   have q14 := Tropic.spot_intro Mist.kit q7 7 (Tropic.Op.sub Mist.kit (DFunLike.coe (v w) (x i ^ n i - c)) q5 :) 11 rfl rfl
   have q15 := Tropic.spot_intro Mist.kit q7 6 (DFunLike.coe (v w) (x i ^ n i - c) :) 11 rfl rfl
   have q16 := Tropic.Op.subRow Mist.kit (DFunLike.coe (v w) (x i ^ n i - c) :) q5
   have q17 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro Mist.kit q7 4 q5 11 rfl rfl) _ _ q15 q16
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q10
   have q19 := Tropic.Op.subRow Mist.kit q2 (DFunLike.coe (v w) (x i ^ n i - c) :)
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q7 5 q6 11 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro Mist.kit q7 2 q2 11 rfl rfl) q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q18
   have q23 := Tropic.Op.eqSub Mist.kit (DFunLike.coe (v w) (x i ^ n i - c) :) q5
   have q28 := Tropic.Op.ltNot Mist.kit (DFunLike.coe (v w) (x i ^ n i - c) :) q2
   have q29 := Tropic.Op.leSub Mist.kit q2 (DFunLike.coe (v w) (x i ^ n i - c) :)
   have q31 := fun (q27 : Tropic.Good Mist.kit true true q6) => have q30 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q6) q29 q27 :); (Iff.mp q28 he q30 :)
   have q33 := fun (q13 : ¬q5 ≤ DFunLike.coe (v w) c) => have q22 := (Tropic.Op.orElim _ _ (@And.right _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ _ _ c qi1))) q13 :); have q24 := (@Iff.mp _ (Tropic.Good Mist.kit false false
     (Tropic.Op.sub Mist.kit (DFunLike.coe (v w) (x i ^ n i - c)) q5) :) q23 q22 :); have q25 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q14 (Tropic.Step.of_zero _ _ false q24) :); have q26 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q6 _ q21) (Tropic.Pack.spot (Nat.pow 11 7)) q25 :); (Tropic.Lin.finish Mist.kit q7 true q6 true (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro Mist.kit q7 5 q6 11 rfl rfl) (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 6)))
                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                        (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                        (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 7))) q26 0
                                                                                        (@Tropic.checked _ q7 _ 11 rfl rfl) q31 :)
   have q34 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q3)) (Tropic.Op.leSub Mist.kit q5 q3) (Classical.byContradiction q33)
   have q35 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro _ q7 3 _ 11 rfl rfl) q34
   have q36 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q12) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q35
   have q39 := fun (q37 : Tropic.Good Mist.kit true true q4) => have q38 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q4) (Tropic.Op.leSub Mist.kit q2 q3) q37 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q3 q2) hc q38 :)
   have q40 := Tropic.Lin.finish Mist.kit q7 true q4 true (Tropic.Pack.spot (Nat.pow 11 0)) (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) q36 0
     (@Tropic.checked _ q7 _ 11 rfl rfl) q39
   exact Classical.byContradiction (fun (q1 : ¬False) => q40))

/-- At the inner radii, monomials of weight above the cutoff are uniformly small. -/
private theorem high_decay (hn : ∀ i, 0 < n i)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hp : ∀ i, 0 < ρ i) (hs : ∀ i, ρ i ^ n i = r)
    {wt : ι → ℕ} {N : ℕ} (hN : 0 < N) (hw : ∀ i, n i * wt i ≤ N) :
    ∃ D, 0 ≤ D ∧ D < r ∧ ∀ α : ι →₀ ℕ, N < α.weight wt → monomialValue α ρ ≤ D := by
  let s := r ^ (N : ℝ)⁻¹
  have hpos : 0 < s := Real.rpow_pos_of_pos hr _
  have hlt : s < 1 := Real.rpow_lt_one hr.le hr' (by positivity)
  have he : s ^ N = r := Real.rpow_inv_natCast_pow hr.le hN.ne'
  have hm : ρ ≤ fun i => s ^ wt i := by
    intro i
    apply le_of_pow_le_pow_left₀ (hn i).ne' (pow_nonneg hpos.le _)
    rw [hs, ← he, ← pow_mul, mul_comm]
    exact pow_le_pow_of_le_one hpos.le hlt.le (hw i)
  refine ⟨s ^ (N + 1), pow_nonneg hpos.le _,
    (pow_lt_pow_right_of_lt_one₀ hpos hlt N.lt_succ_self).trans_eq he, fun α hα => ?_⟩
  apply (monomialValue_mono α (fun i => (hp i).le) hm).trans
  apply le_trans _ (pow_le_pow_of_le_one hpos.le hlt.le (show N + 1 ≤ α.weight wt from hα))
  rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact le_of_eq (Finset.prod_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm, pow_mul])

/-- Weighted jet criterion. The actual system `f` is bounded by one;
on the inner polydisc it closely approximates a target `t` having the
specified jets. -/
theorem patch_of_jets [Fintype ι] [Mist.Ultra w.v]
    (hn : ∀ i, 0 < n i) (hu : ∀ i, w.v (n i : ℂ) = 1)
    (hc : 0 < w.v c) (hc' : w.v c < 1)
    (hp : ∀ i, 0 < ρ i) (hs : ∀ i, ρ i ^ n i = w.v c)
    {wt : ι → ℕ} {N : ℕ} (hN : 0 < N) (hw : ∀ i, n i * wt i ≤ N)
    {t : ι → (ι → ℂ) → ℂ} {F T : ι → MvPowerSeries ι ℂ}
    (hf : ∀ i, w.HasSeries (fun _ => 1) (f i) (F i))
    (ht : ∀ i, w.HasSeries (fun _ => 1) (t i) (T i))
    (jets : ∀ i (α : ι →₀ ℕ), α.weight wt ≤ N →
      coeff α (T i) = coeff α (X i ^ n i - C c))
    (bound : ∀ i, ∀ x ∈ w.disc (fun _ => 1), w.v (f i x) ≤ 1)
    (hB : B < w.v c)
    (approx : ∀ i, ∀ x ∈ w.disc ρ, w.v (f i x - t i x) ≤ B) :
    Patch w n c ρ f := by
  obtain ⟨D, hD, hD', decay⟩ := high_decay hn hc hc' hp hs hN hw
  have hr i : ρ i < 1 := lt_of_not_ge fun h => hc'.not_ge ((one_le_pow₀ h).trans_eq (hs i))
  refine patch_of_coeff hn hu hp hs hr (hD.trans (le_max_left D B)) (max_lt hD' hB)
    (fun i => ?_)
  let M : MvPowerSeries ι ℂ := X i ^ n i - C c
  have m : w.HasSeries (fun _ => 1) (fun x => x i ^ n i - c) M := by
    have mx := w.hasSeries_poly (fun _ => 1) (MvPolynomial.X i ^ n i)
    simp only [map_pow, MvPolynomial.eval_X, MvPolynomial.coe_pow, MvPolynomial.coe_X] at mx
    exact mx.sub (w.hasSeries_C _ c)
  have hunit := (((hf i).sub m).gauss (B := 1) (fun x hx => by
    have := pow_le_one₀ (w.v.nonneg _) (hx i).le (n := n i)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := x i ^ n i
     let q3 := q2 - c
     let q4 := DFunLike.coe (v w) (f i x - q3)
     have q5 := Tropic.Op.subRow Mist.kit q4 (Tropic.Step.one Mist.kit)
     let q6 : ℝ := Tropic.Op.sub Mist.kit q4 (Tropic.Step.one Mist.kit)
     let q7 := DFunLike.coe (v w) (f i x)
     let q8 := DFunLike.coe (v w) c
     let q9 := DFunLike.coe (v w) q3
     let q10 : (Tropic.Basis Mist.kit) := { base := 19, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q6) (Tropic.fork Mist.kit 1 (fun h => Tropic.Step.one Mist.kit) fun h => q4))
                                              (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit q7 (Tropic.Step.one Mist.kit)) fun h => q7) (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit q4 q7)
                                              fun h => Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q8))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => q8) fun h => Tropic.Op.sub Mist.kit q9 q4)
       (Tropic.fork Mist.kit 9 (fun h => q9) fun h => Tropic.Op.sub Mist.kit q8 q9)) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (DFunLike.coe (v w) (x i) ^ n i) (Tropic.Step.one Mist.kit)) fun h =>
       DFunLike.coe (v w) (x i) ^ n i) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit q9 (DFunLike.coe (v w) q2)) fun h => DFunLike.coe (v w) q2))) }
     have q11 := Tropic.spot_intro Mist.kit q10 1 (Tropic.Step.one Mist.kit) 19 rfl rfl
     have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q10 0 q6 19 rfl rfl) _ _ q11 _ _ (Tropic.spot_intro Mist.kit q10 2 q4 19 rfl rfl) q5
     have q13 := Tropic.Op.subRow Mist.kit q7 (Tropic.Step.one Mist.kit)
     have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q10 3 _ 19 rfl rfl) _ _ q11 _ _ (Tropic.spot_intro Mist.kit q10 4 q7 19 rfl rfl) q13
     have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q10 5 _ 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q10 4 q7 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q10 2 q4 19 rfl rfl) (Tropic.Op.subRow Mist.kit q4 q7)
     have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
     have q17 := Tropic.Op.leSub Mist.kit q7 (Tropic.Step.one Mist.kit)
     have q18 := @Iff.mp (q7 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 (Tropic.Step.one Mist.kit))) q17 (bound i _ hx)
     have q19 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro _ q10 3 _ 19 rfl rfl) q18
     have q21 := Tropic.spot_intro Mist.kit q10 14 (DFunLike.coe (v w) q2) 19 rfl rfl
     have q22 := Tropic.Op.subRow Mist.kit q9 (DFunLike.coe (v w) q2)
     have q23 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q10 13 _ 19 rfl rfl) _ _ q21 _ _ (Tropic.spot_intro Mist.kit q10 9 q9 19 rfl rfl) q22
     have q24 := Tropic.spot_intro Mist.kit q10 12 (DFunLike.coe (v w) (x i) ^ n i :) 19 rfl rfl
     have q25 := @Mist.Abs.pow ℂ Complex.instField (v w) (x i) (n i)
     have q26 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q21 _ _ q24 q25)
     have q27 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q10 8 _ 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q10 2 q4 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q10 9 q9 19 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q4)
     have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) _ (Tropic.Lin.rzPlus _ _ _ q23 _ q26)
     have q29 := Tropic.Op.subRow Mist.kit (DFunLike.coe (v w) (x i) ^ n i :) (Tropic.Step.one Mist.kit)
     have q30 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q10 11 _ 19 rfl rfl) _ _ q11 _ _ q24 q29
     have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q30
     have q32 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q28)
     have q33 := Tropic.spot_intro Mist.kit q10 11 (Tropic.Op.sub Mist.kit (DFunLike.coe (v w) (x i) ^ n i) (Tropic.Step.one Mist.kit) :) 19 rfl rfl
     have q34 := Tropic.Op.leSub Mist.kit (DFunLike.coe (v w) (x i) ^ n i :) (Tropic.Step.one Mist.kit)
     have q35 := @Iff.mp (DFunLike.coe (v w) (x i) ^ n i ≤ 1 :) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (DFunLike.coe (v w) (x i) ^ n i) (Tropic.Step.one Mist.kit)) :) q34 this
     have q36 := Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q33 q35)
     have q39 := Tropic.Op.leSub Mist.kit q9 (DFunLike.coe (v w) q2)
     have q41 := Tropic.Op.subRow Mist.kit (Tropic.Step.one Mist.kit) q8
     have q42 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q10 6 _ 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q10 7 q8 19 rfl rfl) _ _ q11 q41
     have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ (Tropic.Lin.rzNeg _ _ _ q42)
     have q44 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q10 10 _ 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q10 9 q9 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q10 7 q8 19 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q9)
     have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) _ (Tropic.Lin.rzNeg _ _ _ q44)
     have q46 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q45)
     have q48 := Tropic.Op.ltNot Mist.kit q8 (Tropic.Step.one Mist.kit)
     have q49 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q8
     have q51 := fun (q47 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q8)) => have q50 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q8)) q49
       (@Tropic.Step.sign_cover _ _ q47) :); (@Iff.mp (q8 < 1) _ q48 hc' q50 :)
     have q52 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro _ q10 6 _ 19 rfl rfl) (Classical.byContradiction q51)
     have q53 := Tropic.Lin.plus _ _ _ _ _ q46 (Tropic.Pack.spot (Nat.pow 19 6)) q52
     have q58 := Tropic.Op.leSub Mist.kit q4 (Tropic.Step.one Mist.kit)
     have q73 := fun (q1 : ¬q4 ≤ 1) => have q60 := (fun (q57 : Tropic.Good Mist.kit true true q6) => have q59 := (@Iff.mpr (q4 ≤ 1) (Tropic.Good Mist.kit true true q6) q58 q57 :); (q1 q59 :) :); have q67 := (fun (q20 : ¬DFunLike.coe (v w)
       (f i x - q3) ≤ DFunLike.coe (v w) (f i x)) => have q37 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q9 q4)) (Tropic.Op.eqSub Mist.kit q9 q4) (@Tropic.Op.orElim _ _ (@And.left _ _
       (@Mist.Ultra.sub _ _ _ _ q3 qi1)) q20) :); have q38 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro _ q10 8 _ 19 rfl rfl) (Tropic.Step.of_zero _ _ false q37) :); have q62 := (fun (q40 : ¬DFunLike.coe (v w)
       (q2 - c) ≤ DFunLike.coe (v w) q2) => have q54 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q8 q9)) (Tropic.Op.eqSub Mist.kit q8 q9) (@Tropic.Op.orElim _ _ (@And.left _ _
       (@Mist.Ultra.sub _ _ _ q2 c qi1)) q40) :); have q55 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro _ q10 10 _ 19 rfl rfl) (Tropic.Step.of_zero _ _ false q54) :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 19 8)) q38 (Tropic.Pack.spot (Nat.pow 19 10)) q55 :); (Tropic.Lin.finish Mist.kit q10 true q6 true (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro Mist.kit q10 0 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot
       (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))))) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 10))))
       (Tropic.Lin.plus _ _ _ _ _ q53 _ q56) 0 (@Tropic.checked _ q10 _ 19 rfl rfl) q60 :) :); have q63 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 (DFunLike.coe (v w) q2))) q39
       (Classical.byContradiction q62) :); have q64 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro _ q10 13 _ 19 rfl rfl) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 8)) q38 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 19 13))) q64 :); (Tropic.Lin.finish Mist.kit q10 true q6 true (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro Mist.kit q10 0 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8))
       (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q65) 0 (@Tropic.checked _ q10 _ 19 rfl rfl) q60 :) :); have q68 := (@Iff.mp _
       (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q7)) (Tropic.Op.leSub Mist.kit q4 q7) (Classical.byContradiction q67) :); have q69 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro _ q10 5 _ 19 rfl rfl) q68 :);
       have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q6 _ q16) _ q70 :); (Tropic.Lin.finish Mist.kit q10 true q6 true (Tropic.Pack.spot (Nat.pow 19 0)) (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) q71 0 (@Tropic.checked _ q10 _ 19 rfl rfl) q60 :)
     exact Classical.byContradiction q73))).coeffBound (fun _ => zero_lt_one)
  refine ⟨_, (hf i).sub m, hunit, fun α => ?_⟩
  rcases le_or_gt (α.weight wt) N with hlo | hhi
  · have hle : ρ ≤ fun _ => 1 := fun i => (hr i).le
    have hsmall := ((((hf i).sub (ht i)).restrict hle).gauss
      (approx i)).coeffBound hp α
    rw [map_sub, jets i α hlo] at hsmall
    rw [map_sub]
    exact hsmall.trans (le_max_right ..)
  · have := monomialValue_nonneg α (fun i => (hp i).le)
    exact ((mul_le_of_le_one_left this (coeff_unit hunit α)).trans
      (decay α hhi)).trans (le_max_left ..)

end SAV.Inner
