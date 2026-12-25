-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaAV.Metric.Size
public import OAI.NumberTheory.ShaAV.Metric.Slack
public import OAI.NumberTheory.ShaAV.AV.Act
import OAI.NumberTheory.ShaAV.PV.Basepoint
public import OAI.NumberTheory.ShaAV.PV.Forms

/-!
# Adelic bounds on systems of forms

For a finite family of algebraic forms of degree d on X, the supremum
of their values is bounded by a slack times size^d. If the system has
no base point the reverse holds up to slack. We use the Nullstellensatz
to write a high power of any coordinate as a combination of the forms.
To descend, take an independent subset of the spanning family and
observe that the expansion coefficients are fixed, hence algebraic.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness
open scoped Pointwise

namespace SAV.PV

variable (X : PV)

/-- Extend a bound from a family of algebraic functions to an algebraic
function in their span. -/
lemma bound_of_span (s : Set (X → ℂ))
    (hs : ∀ f ∈ s, ∀ g, Fixes g alg → X.gal g f = f)
    (B : World → X → ℝ) (hB : ∀ w x, 0 ≤ B w x)
    (hb : ∀ f ∈ s, ∀ w x, w.v (f x) ≤ B w x)
    (F : X → ℂ) (hF : F ∈ Submodule.span ℂ s)
    (hf : ∀ g, Fixes g alg → X.gal g F = F) :
    ∃ c : Slack, ∀ w x, w.v (F x) ≤ c w * B w x := by
  obtain ⟨s', hs', hF⟩ := Submodule.mem_span_finite_of_mem_span hF
  obtain ⟨t, ht, he, hi⟩ := exists_linearIndependent ℂ (s' : Set (X → ℂ))
  letI : Fintype t := (s'.finite_toSet.subset ht).fintype
  have ht' (i : t) : i.val ∈ s := hs' (ht i.property)
  rw [← he, ← Subtype.range_val (s := t), Submodule.mem_span_range_iff_exists_fun] at hF
  obtain ⟨a, rfl⟩ := hF
  have ha (i : t) : a i ∈ alg := by
    refine mem_iff_fixed.mpr fun g hg => ?_
    exact Fintype.linearIndependent_iffₛ.mp hi (fun j => g (a j)) a
      (by simpa only [map_sum, gal_smul, fun j => hs _ (ht' j) g hg] using hf g hg) i
  obtain ⟨c, hc⟩ := Slack.exists_majorant_v_finite ha
  refine ⟨Slack.arch (Fintype.card t) * c, fun w x => ?_⟩
  rw [Slack.mul_apply, Finset.sum_apply, mul_assoc]
  refine (w.v_sum _ _ (mul_nonneg (c.nonneg w) (hB w x)) ?_).trans ?_
  · intro i _
    rw [Pi.smul_apply, smul_eq_mul, map_mul]
    exact mul_le_mul (hc w i) (hb _ (ht' i) w x) (w.v.nonneg _) (c.nonneg w)
  · rw [Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (Slack.loss_le_arch ..)
      (mul_nonneg (c.nonneg w) (hB w x))

variable (hX : X.Defined alg) {d : ℕ}
include hX

private lemma coord_pow_bound {f : X → ℂ} (hf : f ∈ Set.range X.var ^ d) :
    (∀ g, Fixes g alg → X.gal g f = f) ∧
    ∀ w x, w.v (f x) ≤ X.size w x ^ d := by
  induction d generalizing f with
  | zero =>
    rw [pow_zero, Set.mem_one] at hf
    simp [hf]
  | succ d ih =>
    rw [pow_succ, Set.mem_mul] at hf
    obtain ⟨f, hf, _, ⟨i,rfl⟩, rfl⟩ := hf
    exact ⟨fun g hg => by rw [map_mul, (ih hf).1 g hg, (hX hg).gal_var],
      fun w x => by
        rw [Pi.mul_apply, map_mul, pow_succ]
        exact mul_le_mul ((ih hf).2 w x) (X.le_size w x i) (w.v.nonneg _)
          (pow_nonneg (X.size_pos w x).le d)⟩

lemma form_bound {f : X → ℂ} (hf : f ∈ X.forms d)
    (ha : ∀ g, Fixes g alg → X.gal g f = f) :
    ∃ c : Slack, ∀ w x, w.v (f x) ≤ c w * X.size w x ^ d := by
  rw [← X.forms_pow, X.forms_one, Submodule.span_pow] at hf
  exact X.bound_of_span _ (fun _ h => (X.coord_pow_bound hX h).1)
    _ (fun w x => pow_nonneg (X.size_pos w x).le d)
    (fun _ h => (X.coord_pow_bound hX h).2) _ hf ha

variable {ι : Type*} [Finite ι] (f : ι → X → ℂ)
  (hf : ∀ i, f i ∈ X.forms d)
  (ha : ∀ i g, Fixes g alg → X.gal g (f i) = f i)

include hf ha

lemma form_sup_upper :
    ∃ c : Slack, ∀ w x, w.sup (fun i => f i x) ≤ c w * X.size w x ^ d := by
  choose c hc using fun i => X.form_bound hX (hf i) (ha i)
  obtain ⟨c', hc'⟩ := Slack.uniform c
  refine ⟨c', fun w x => ?_⟩
  have h0 := pow_nonneg (X.size_pos w x).le d
  exact w.sup_le (mul_nonneg (c'.nonneg _) h0) fun i =>
    (hc i w x).trans (mul_le_mul_of_nonneg_right (hc' i w) h0)

/-- Adelic projective Nullstellensatz. -/
lemma form_sup_lower (hbase : ∀ x, ∃ i, f i x ≠ 0) :
    ∃ c : Slack, ∀ w x, X.size w x ^ d ≤ c w * w.sup (fun i => f i x) := by
  obtain ⟨n, hn⟩ := (X.eventually_mul_forms_eq (d := d)
    (Submodule.span ℂ (Set.range f))
    (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hf i))
    (fun x => by
      obtain ⟨i, hi⟩ := hbase x
      exact ⟨f i, Submodule.subset_span (Set.mem_range_self _), hi⟩)).exists
  rw [← X.forms_pow n, X.forms_one, Submodule.span_pow, Submodule.span_mul_span] at hn
  let B (w : World) (x : X) := w.sup (fun i => f i x) * X.size w x ^ n
  have h (j : X.ι) : ∃ c : Slack, ∀ w x,
      w.v ((X.var j ^ (d+n)) x) ≤ c w * B w x := by
    refine X.bound_of_span (Set.range f * Set.range X.var ^ n) ?_ B ?_ ?_ _ ?_ ?_
    · simp only [Set.mem_mul]
      rintro _ ⟨_, ⟨i,rfl⟩, F, hF, rfl⟩ g hg
      rw [map_mul, ha i g hg, (X.coord_pow_bound hX hF).1 g hg]
    · exact fun w x => mul_nonneg (w.sup_nonneg _) (pow_nonneg (X.size_pos w x).le n)
    · simp only [Set.mem_mul]
      rintro _ ⟨_, ⟨i,rfl⟩, F, hF, rfl⟩ w x
      rw [Pi.mul_apply, map_mul]
      exact mul_le_mul (w.le_sup (fun i => f i x) i) ((X.coord_pow_bound hX hF).2 w x)
        (w.v.nonneg _) (w.sup_nonneg _)
    · rw [hn]
      simpa only [one_mul] using X.pow_mem (X.var_mem j) (d+n)
    · exact fun g hg => by rw [map_pow, (hX hg).gal_var]
  choose c hc using h
  obtain ⟨c', hc'⟩ := Slack.uniform c
  refine ⟨c', fun w x => ?_⟩
  obtain ⟨j, hj⟩ := X.exists_peak w x
  have hh := hc j w x
  change w.v ((X.coord x j) ^ (d+n)) ≤ c j w * (_ * X.size w x ^ n) at hh
  rw [map_pow, hj.eq, pow_add] at hh
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := size X w x ^ d
   let q3 := c'.toFun w
   let q4 := World.sup w fun i => f i x
   let q5 := Real.log q3
   let q6 := Real.log q4
   let q7 : ℝ := Tropic.Op.add Mist.kit q5 q6
   let q8 : ℝ := Tropic.Op.mul Mist.kit q3 q4
   let q9 := Real.log q8
   let q10 : ℝ := Tropic.Op.sub Mist.kit q7 q9
   let q11 := Real.log q2
   let q12 : ℝ := Tropic.Op.sub Mist.kit q11 q9
   let q13 := size X w x ^ n
   let q14 := Real.log q13
   let q15 : ℝ := Tropic.Op.add Mist.kit q11 q14
   let q16 : ℝ := Tropic.Op.mul Mist.kit q2 q13
   let q17 := Real.log q16
   let q18 : ℝ := Tropic.Op.sub Mist.kit q15 q17
   let q19 : ℝ := Tropic.Op.add Mist.kit q6 q14
   let q20 : ℝ := Tropic.Op.mul Mist.kit q4 q13
   let q21 := Real.log q20
   let q22 : ℝ := Tropic.Op.sub Mist.kit q19 q21
   let q23 := (c j).toFun w
   let q24 : ℝ := Tropic.Op.add Mist.kit (Real.log q23) q21
   let q25 : ℝ := Tropic.Op.mul Mist.kit q23 q20
   let q26 := Real.log q25
   let q27 : ℝ := Tropic.Op.sub Mist.kit q24 q26
   let q28 : (Tropic.Basis Mist.kit) := { base := 41, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => q6) (Tropic.fork Mist.kit 2 (fun h => q7)
                                            (Tropic.fork Mist.kit 3 (fun h => q10) fun h => q9))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q12) fun h => q11) (Tropic.fork Mist.kit 7 (fun h => q14) (Tropic.fork Mist.kit 8
                                            (fun h => q15) fun h => q18)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q17) fun h => q19) (Tropic.fork Mist.kit 12 (fun h => q22)
     (Tropic.fork Mist.kit 13 (fun h => q21) fun h => Real.log q23))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => q24) fun h => q27) (Tropic.fork Mist.kit 17 (fun h => q26) (Tropic.fork Mist.kit 18 (fun h =>
     Tropic.Op.sub Mist.kit q17 q26) fun h => Tropic.Op.sub Mist.kit (Real.log q23) q5)))) }
   have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q28 0 q5 41 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q28 1 q6 41 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q28 2 q7 41 rfl rfl) (@Eq.refl ℝ q7)
   have q30 := Tropic.Lin.radd Mist.kit q28 q10 (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.spot_intro Mist.kit q28 3 q10 41 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.spot_intro Mist.kit q28 4 q9 41 rfl rfl) q7 (Tropic.Pack.spot
     (Nat.pow 41 2)) (Tropic.spot_intro Mist.kit q28 2 q7 41 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q9)
   have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q29) _ q30
   have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q28 9 q18 41 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q28 10 q17 41 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q28 8 q15 41 rfl rfl) (Tropic.Op.subRow Mist.kit q15 q17)
   have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q28 6 q11 41 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q28 7 q14 41 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q28 8 q15 41 rfl rfl) (@Eq.refl ℝ q15)
   have q34 := Tropic.Lin.rzNeg Mist.kit q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8)))) q33
   have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q28 5 q12 41 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q28 4 q9 41 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q28 6 q11 41 rfl rfl) (Tropic.Op.subRow Mist.kit q11 q9)
   have q36 := Tropic.Lin.rzNeg Mist.kit q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6)))) q35
   have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzPlus _ _ _ q34 _ q32)
   have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q28 1 q6 41 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q28 7 q14 41 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q28 11 q19 41 rfl rfl) rfl
   have q39 := Tropic.spot_intro Mist.kit q28 14 (Real.log q23) 41 rfl rfl
   have q40 := Tropic.Lin.radd _ _ _ _ q39 _ _ (Tropic.spot_intro Mist.kit q28 13 q21 41 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q28 15 q24 41 rfl rfl) rfl
   have q41 := Tropic.Lin.radd Mist.kit q28 q22 (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.spot_intro Mist.kit q28 12 q22 41 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 41 13)) (Tropic.spot_intro Mist.kit q28 13 q21 41 rfl rfl) q19
     (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.spot_intro Mist.kit q28 11 q19 41 rfl rfl) (Tropic.Op.subRow Mist.kit q19 q21)
   have q42 := Tropic.Lin.rzNeg Mist.kit q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.Pack.spot (Nat.pow 41 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11)))) q41
   have q43 := Tropic.Lin.rzPlus _ _ _ q38 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q40)
   have q44 := Tropic.Lin.radd Mist.kit q28 q27 (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.spot_intro Mist.kit q28 16 q27 41 rfl rfl) q26 (Tropic.Pack.spot (Nat.pow 41 17)) (Tropic.spot_intro Mist.kit q28 17 q26 41 rfl rfl) q24
     (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.spot_intro Mist.kit q28 15 q24 41 rfl rfl) (Tropic.Op.subRow Mist.kit q24 q26)
   have q45 := Tropic.Lin.rzNeg Mist.kit q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.Pack.spot (Nat.pow 41 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15)))) q44
   have q46 := Tropic.spot_intro Mist.kit q28 18 (Tropic.Op.sub Mist.kit q17 q26) 41 rfl rfl
   have q47 := Tropic.Lin.radd _ _ _ _ q46 _ _ (Tropic.spot_intro Mist.kit q28 17 q26 41 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q28 10 q17 41 rfl rfl) (Tropic.Op.subRow Mist.kit q17 q26)
   have q48 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q28 19 _ 41 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q28 0 q5 41 rfl rfl) _ _ q39 (Tropic.Op.subRow Mist.kit (Real.log q23) q5)
   have q49 := Tropic.Lin.rzPlus _ _ _ q45 _ (Tropic.Lin.rzPlus _ _ _ q47 _ q48)
   have q50 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q31 _ q37) _ (Tropic.Lin.rzPlus _ _ _ q43 _ q49)
   have q52 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q3
   have q53 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q3)) q52 (Slack.one_le c' w)
   have q55 := fun (q51 : Tropic.Good Mist.kit false false q3) => have q54 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q3 true q53 (Tropic.Step.of_zero Mist.kit q3 true q51) :); (Tropic.Step.pos_one _ q54 :)
   let q59 : ℝ := Tropic.Op.sub Mist.kit q2 q8
   have q64 := fun (q62 : ¬Tropic.Good Mist.kit true false q3) => have q63 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q3 true q53 (Tropic.Step.sign_cover _ _ q62) :); (Tropic.Step.pos_one _ q63 :)
   have q65 := Tropic.Step.prod_sign Mist.kit q3 q4 q8 (@Eq.refl ℝ q8) false false (Classical.byContradiction q64) (@World.sup_nonneg w _ qi1 (fun i => f i x))
   have q69 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q13
   have q70 := @IsStrictOrderedRing.toPosMulStrictMono _ _ _ Real.instIsStrictOrderedRing
   have q71 := @pow_pos _ _ _ _ q70 Real.instZeroLEOneClass (size_pos X w x) n
   have q73 := fun (q68 : Tropic.Good Mist.kit false false q13) => @Iff.mp (0 < size X w x ^ n :) (¬Tropic.Good Mist.kit true true q13) q69 q71 (Tropic.Step.of_zero Mist.kit q13 true q68)
   have q80 := fun (q78 : ¬Tropic.Good Mist.kit true false q13) => @Iff.mp (0 < size X w x ^ n :) (¬Tropic.Good Mist.kit true true q13) q69 q71 (Tropic.Step.sign_cover _ _ q78)
   have q83 := Tropic.Step.prod_sign Mist.kit q4 q13 q20 (@Eq.refl ℝ q20) false false (@World.sup_nonneg w _ qi1 (fun i => f i x)) (Classical.byContradiction q80)
   have q85 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q16 q25)) (Tropic.Op.leSub Mist.kit q16 q25) hh
   have q118 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q23 q3)) (Tropic.Op.leSub Mist.kit q23 q3) (hc' j w)
   have q124 := Tropic.spot_intro Mist.kit q28 19 (Tropic.Op.sub Mist.kit (Real.log q23) q5) 41 rfl rfl
   have q132 := fun (q1 : ¬q2 ≤ q3 * q4) => have q61 := (fun (q58 : Tropic.Good Mist.kit true true q59) => have q60 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q59) (Tropic.Op.leSub Mist.kit q2 q8) q58 :); (q1 q60 :) :); have q67 := (fun
     (q57 : Tropic.Good Mist.kit false false q2) => Mist.Rule.bridge_pn q2 q8 false q61 q65 (Tropic.Step.of_zero Mist.kit q2 true q57) :); have q76 := (fun (q74 : ¬Tropic.Good Mist.kit true false q59) => have q75 := (@Iff.mpr _
     (Tropic.Good Mist.kit true true q59) (Tropic.Op.leSub Mist.kit q2 q8) (Tropic.Step.sign_cover _ _ q74) :); (q1 q75 :) :); have q77 := (Mist.Rule.bridge_nn q2 q8 false (Classical.byContradiction q76) q65 :);
     have q81 := (Tropic.Step.prod_sign Mist.kit q2 q13 q16 (@Eq.refl ℝ q16) false false q77 (Classical.byContradiction q80) :); have q88 := (fun (q82 : ¬Tropic.Good Mist.kit true false q23) =>
     have q84 := (Tropic.Step.prod_sign _ q23 _ q25 rfl true false (Tropic.Step.sign_cover _ _ q82) q83 :); have q86 := (Tropic.Step.sign_zero _ _ q81 (Mist.Rule.bridge_nn q16 q25 true q85 q84) :);
     (Tropic.Step.prod_nz Mist.kit q2 q13 q16 rfl q67 q73 q86 :) :); have q93 := (fun (q56 : Tropic.Good Mist.kit false false q4) => have q89 := (Tropic.Step.prod_sign _ _ _ q20 rfl _ _ (Tropic.Step.of_zero Mist.kit q4 true q56)
     (Classical.byContradiction q80) :); have q90 := (Tropic.Step.prod_sign _ _ _ q25 rfl _ true (Classical.byContradiction q88) q89 :); have q91 := (Tropic.Step.sign_zero _ _ q81 (Mist.Rule.bridge_nn q16 q25 true q85 q90) :);
     (Tropic.Step.prod_nz Mist.kit q2 q13 q16 rfl q67 q73 q91 :) :); have q94 := (Tropic.Step.prod_nz Mist.kit q3 q4 q8 rfl q55 q93 :); have q95 := (Tropic.Step.of_zero Mist.kit q10 true (Mist.Rule.log_mul _ _ _ rfl q94) :);
     have q96 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro Mist.kit q28 3 q10 41 rfl rfl) q95 :); have q97 := (Tropic.Step.prod_nz Mist.kit q2 q13 q16 rfl q67 q73 :); have q98 := (Tropic.Step.of_zero Mist.kit q18 true
     (Mist.Rule.log_mul _ _ _ rfl q97) :); have q99 := (Tropic.Lin.ofGood Mist.kit q28 true q12 true q18 (Tropic.Pack.spot (Nat.pow 41 9)) (Tropic.spot_intro Mist.kit q28 9 q18 41 rfl rfl) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3))) q96 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))) q99 :); have q101 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q50) _ q100 :);
     have q102 := (Tropic.Step.prod_nz Mist.kit q4 q13 q20 rfl q93 q73 :); have q103 := (Tropic.Step.of_zero Mist.kit q22 false (Mist.Rule.log_mul _ _ _ rfl q102) :); have q104 := (Tropic.Lin.ofGood Mist.kit q28 true q12 false q22
     (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.spot_intro Mist.kit q28 12 q22 41 rfl rfl) q103 :); have q109 := (fun (q105 : Tropic.Good Mist.kit false false q23) => have q106 := (Tropic.Step.prod_sign _ _ _ q25 rfl _ false
     (Tropic.Step.of_zero Mist.kit q23 true q105) q83 :); have q107 := (Tropic.Step.sign_zero _ _ q81 (Mist.Rule.bridge_nn q16 q25 true q85 q106) :); (Tropic.Step.prod_nz Mist.kit q2 q13 q16 rfl q67 q73 q107 :) :);
     have q110 := (Tropic.Step.prod_nz Mist.kit q23 q20 q25 rfl q109 q102 :); have q111 := (Tropic.Step.of_zero Mist.kit q27 false (Mist.Rule.log_mul _ _ _ rfl q110) :); have q112 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
     (Tropic.spot_intro Mist.kit q28 16 q27 41 rfl rfl) q111 :); have q113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 12)) q104 (Tropic.Pack.spot (Nat.pow 41 16)) q112 :); have q116 := (fun
     (q114 : Tropic.Good Mist.kit true true q16) => Tropic.Step.prod_nz Mist.kit q2 q13 q16 rfl q67 q73 (Tropic.Step.sign_zero _ _ q81 q114) :); have q117 := (Tropic.Lin.ofGood _ _ true q12 true _ _ q46
     (Mist.Rule.bridge_lr q16 q25 false q85 q116) :); have q123 := (fun (q119 : Tropic.Good Mist.kit true true q23) => have q120 := (Tropic.Step.prod_sign _ _ _ q25 rfl _ false q119 q83 :); have q121 := (Tropic.Step.sign_zero _ _ q81
     (Mist.Rule.bridge_nn q16 q25 true q85 q120) :); (Tropic.Step.prod_nz Mist.kit q2 q13 q16 rfl q67 q73 q121 :) :); have q125 := (Tropic.Lin.ofGood _ _ true q12 true _ _ q124 (Mist.Rule.bridge_lr q23 q3 false q118 q123) :);
     have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18))) q117 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 19))) q125 :); have q127 := (Tropic.Lin.plus _ _ _ _ _ q101 _
     (Tropic.Lin.plus _ _ _ _ _ q113 _ q126) :); have q130 := (fun (q128 : Tropic.Good Mist.kit true true q8) => Tropic.Step.prod_nz Mist.kit q3 q4 q8 rfl q55 q93 (Tropic.Step.sign_zero _ _ q65 q128) :);
     (Tropic.Lin.finish Mist.kit q28 true q12 true (Tropic.Pack.spot (Nat.pow 41 5)) (@Tropic.spot_intro _ _ 5 _ 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3))
        (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.spot (Nat.pow 41 4)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 41 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 9)) (Tropic.Pack.spot (Nat.pow 41 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.Pack.spot (Nat.pow 41 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.spot
        (Nat.pow 41 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.Pack.spot (Nat.pow 41 17)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 18)) (Tropic.Pack.spot (Nat.pow 41 17))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 41 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 19)) (Tropic.Pack.spot (Nat.pow 41 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 14)))))))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 41 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.Pack.spot (Nat.pow 41 16))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 41 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 19)))))) q127 0 (@Tropic.checked _ q28 _ 41 rfl rfl) (Mist.Rule.bridge_s q2 q8 false q61 q130) :)
   exact Classical.byContradiction q132)

end SAV.PV
