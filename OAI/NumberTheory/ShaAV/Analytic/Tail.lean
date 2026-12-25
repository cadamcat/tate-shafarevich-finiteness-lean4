-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaAV.Analytic.Convergence
public import OAI.NumberTheory.ShaAV.Metric.Sup

/-! ## Nonarchimedean estimates from convergent expansions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

open MvPowerSeries

variable {w : World} [Mist.Ultra w.v]

lemma HasSum.ultra_tail {α : Type*} {f : α → ℂ} {y : ℂ} (h : w.HasSum f y)
    {t : Finset α} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∉ t, w.v (f i) ≤ B) :
    w.v (y - ∑ i ∈ t, f i) ≤ B := by
  classical
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  obtain ⟨s,hs⟩ := h ε (hB.trans_lt hε)
  specialize hs ((s \ t) ∪ t) (by intro i hi; simp [hi])
  rw [Finset.sum_union Finset.sdiff_disjoint, add_sub_assoc] at hs
  have : w.v (∑ i ∈ s \ t, f i) ≤ B := by
    simpa only [w.loss_ultra, one_mul] using
      w.v_sum (s \ t) f hB fun i hi ↦ hf i (Finset.mem_sdiff.mp hi).2
  rw [w.v.map_sub]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := DFunLike.coe (v w) (∑ i ∈ t, f i - y)
   let q3 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log ε)
   let q4 := ∑ x ∈ s \ t, f x
   let q5 := ∑ x ∈ t, f x - y
   let q6 := DFunLike.coe (v w) (q4 + q5)
   let q7 := DFunLike.coe (v w) q4
   let q8 : (Tropic.Basis Mist.kit) := { base := 17, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q3) fun h => Real.log ε) (Tropic.fork Mist.kit 2 (fun h => Real.log q2) (Tropic.fork Mist.kit 3
                                           (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log ε)) fun h => Real.log q6))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6))
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log ε) (Real.log B)) fun h => Real.log B)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log B)) (Tropic.fork Mist.kit 9 (fun h =>
     Real.log q7) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q2)))) }
   have q9 := Tropic.spot_intro Mist.kit q8 1 (Real.log ε) 17 rfl rfl
   have q10 := Tropic.spot_intro Mist.kit q8 2 (Real.log q2) 17 rfl rfl
   have q11 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log ε)
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q8 0 q3 17 rfl rfl) _ _ q9 _ _ q10 q11
   have q13 := Tropic.spot_intro Mist.kit q8 3 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log ε)) 17 rfl rfl
   have q14 := Tropic.spot_intro Mist.kit q8 4 (Real.log q6) 17 rfl rfl
   have q15 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log ε)
   have q16 := Tropic.spot_intro Mist.kit q8 5 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)) 17 rfl rfl
   have q17 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q6)
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q9 _ _ q14 q15) _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q14 _ _ q10 q17)
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q18
   have q25 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 ε)) (Tropic.Op.leSub Mist.kit q6 ε) hs
   have q26 := @Mist.Abs.basic ℂ Complex.instField (v w) (q4 + q5)
   have q28 := fun (q24 : ¬Tropic.Good Mist.kit true false ε) => Mist.Rule.bridge_np q6 ε true q25 q24 (And.left q26)
   have q30 := Tropic.spot_intro Mist.kit q8 6 (Tropic.Op.sub Mist.kit (Real.log ε) (Real.log B)) 17 rfl rfl
   have q31 := Tropic.spot_intro Mist.kit q8 7 (Real.log B) 17 rfl rfl
   have q32 := Tropic.Op.subRow Mist.kit (Real.log ε) (Real.log B)
   have q33 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q30 _ _ q31 _ _ q9 q32)
   have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q33
   have q35 := Tropic.spot_intro Mist.kit q8 8 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log B)) 17 rfl rfl
   have q36 := Tropic.spot_intro Mist.kit q8 9 (Real.log q7) 17 rfl rfl
   have q37 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log B)
   have q38 := Tropic.spot_intro Mist.kit q8 10 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q2)) 17 rfl rfl
   have q39 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q2)
   have q40 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q38 _ _ q10 _ _ q36 q39)
   have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q35 _ _ q31 _ _ q36 q37) _ q40
   have q42 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzPlus _ _ _ q34 _ q41)
   have q45 := fun (q43 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit ε B)) => have q44 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit ε B)) (Tropic.Op.leSub Mist.kit ε B)
     (Tropic.Step.sign_cover _ _ q43) :); (Iff.mp (Tropic.Op.ltNot Mist.kit B ε) hε q44 :)
   have q50 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 B)) (Tropic.Op.leSub Mist.kit q7 B) this
   have q61 := fun (q59 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit ε B)) => Iff.mp (Tropic.Op.ltNot Mist.kit B ε) hε (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit ε B) q59)
   have q64 := fun (q62 : ¬Tropic.Good Mist.kit true false B) => Mist.Rule.bridge_np q7 B true q50 q62 (@And.left _ _ (@Mist.Abs.basic _ _ _ q4))
   have q65 := Mist.Rule.bridge_pn ε B false q61 (Classical.byContradiction q64)
   have q76 := fun (q1 : ¬q2 ≤ ε) => have q23 := (fun (q21 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 ε)) => have q22 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 ε))
     (Tropic.Op.leSub Mist.kit q2 ε) q21 :); (q1 q22 :) :); have q49 := (Mist.Rule.bridge_pn q2 ε false q23 (Classical.byContradiction q28) :); have q67 := (fun (q29 : ¬DFunLike.coe (v w) q5 ≤ DFunLike.coe (v w) (q4 + q5)) =>
     have q47 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.add _ _ _ q4 q5 qi1))) q29 :); have q48 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q7 q2))
     (Tropic.Op.eqSub Mist.kit q7 q2) q47 :); have q52 := (fun (q46 : Tropic.Good Mist.kit true true B) => Mist.Rule.bridge_np q7 q2 false (Tropic.Step.of_zero _ _ false q48) q49 (Mist.Rule.bridge_nn q7 B true q50 q46) :);
     have q53 := (Mist.Rule.bridge_l ε B false (Classical.byContradiction q45) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ _ q42 (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Lin.ofGood _ _ true q3 false _ _ q30 q53) :);
     have q55 := (Mist.Rule.bridge_np q7 q2 false (Tropic.Step.of_zero _ _ false q48) q49 :); have q56 := (Tropic.Lin.ofGood _ _ true q3 true _ _ q35 (Mist.Rule.bridge_lr q7 B false q50 q55) :); have q57 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q2)) false (Mist.Rule.bridge_eq _ _ q48) :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q56 (Tropic.Pack.spot (Nat.pow 17 10))
     (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q38 q57) :); (Tropic.Lin.finish Mist.kit q8 true q3 true (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro Mist.kit q8 0 q3 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8))
     (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 9))))))) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.spot (Nat.pow 17 10)))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q58) 0
     (@Tropic.checked _ q8 _ 17 rfl rfl) (Mist.Rule.bridge_s q2 ε false q23 q65) :) :); have q68 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) (Tropic.Op.leSub Mist.kit q2 q6)
     (Classical.byContradiction q67) :); have q70 := (fun (q20 : Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_pn q2 ε false q23 (Classical.byContradiction q28) (Mist.Rule.bridge_nn q2 q6 true q68 q20) :);
     have q71 := (Tropic.Lin.ofGood _ _ true q3 true _ _ q13 (Mist.Rule.bridge_lr q6 ε false q25 q70) :); have q72 := (Tropic.Lin.ofGood _ _ true q3 true _ _ q16 (Mist.Rule.bridge_lr q2 q6 false q68 q49) :);
     have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q71 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q72 :); have q74 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q3 _ q19) _ q73 :); (Tropic.Lin.finish Mist.kit q8 true q3 true (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) q74 0 (@Tropic.checked _ q8 _ 17 rfl rfl) (Mist.Rule.bridge_s q2 ε false q23 q65) :)
   exact Classical.byContradiction q76)

variable {ι : Type*} {F : MvPowerSeries ι ℂ} {x : ι → ℂ} {y : ℂ}

/-- Discarding terms of degree at least n. -/
lemma Sums.ultra_tail (h : w.Sums F x y) {r : ι → ℝ} {B : ℝ} (hF : w.CoeffBound r F B)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : x ∈ w.cdisc (fun i => a * r i))
    {n : ℕ} {t : Finset (ι →₀ ℕ)} (ht : ∀ d : ι →₀ ℕ, d.degree < n → d ∈ t) :
    w.v (y - ∑ d ∈ t, coeff d F * monomialValue d x) ≤ B * a ^ n := by
  apply HasSum.ultra_tail (sums_iff.mp h) (mul_nonneg hF.nonneg (pow_nonneg ha _))
  intro d hd
  exact (hF.term_le_mul ha hx d).trans <| mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ha ha' (not_lt.mp fun h ↦ hd (ht d h))) hF.nonneg

/-- Testing low-degree coefficients for smallness suffices. -/
lemma Sums.ultra_small (h : w.Sums F x y) (hF : ∀ d, w.v (coeff d F) ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : ∀ i, w.v (x i) ≤ r)
    {n : ℕ} (hsmall : ∀ d : ι →₀ ℕ, d.degree < n → w.v (coeff d F) ≤ r ^ n) :
    w.v y ≤ r ^ n := by
  suffices w.v (y - ∑ d ∈ ∅, coeff d F * monomialValue d x) ≤ r ^ n by simpa
  apply HasSum.ultra_tail (sums_iff.mp h) (pow_nonneg hr _)
  intro d _
  rw [map_mul]
  have hb : w.v (monomialValue d x) ≤ r ^ d.degree := by
    rw [← monomialValue_const]
    exact v_monomialValue_le d hx
  rcases lt_or_ge d.degree n with hd|hd
  · exact (mul_le_of_le_one_right (w.v.nonneg _) <|
      hb.trans (pow_le_one₀ hr hr')).trans (hsmall _ hd)
  · apply (mul_le_of_le_one_left (w.v.nonneg _) (hF d)).trans
    exact hb.trans (pow_le_pow_of_le_one hr hr' hd)

/-- Linearization with quadratic error. -/
lemma Sums.ultra_linear_aux [Fintype ι] (h : w.Sums F x y)
    {r : ι → ℝ} {B : ℝ} (hF : w.CoeffBound r F B)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : x ∈ w.cdisc (fun i => a * r i)) :
    w.v (y - (constantCoeff F + ∑ i, coeff (Finsupp.single i 1) F * x i))
      ≤ B * a ^ 2 := by
  classical
  let t := Finset.univ.image (fun i : ι => Finsupp.single i (1 : ℕ))
  have ht : ∀ d : ι →₀ ℕ, d.degree < 2 → d ∈ insert 0 t := by
    intro d hd
    rw [Finset.mem_insert]
    rcases (show d.degree = 0 ∨ d.degree = 1 by omega) with e|e
    · exact .inl ((Finsupp.degree_eq_zero_iff d).mp e)
    · right
      have : d ∈ Set.range (fun i => Finsupp.single i 1) := by
        rw [Finsupp.range_single_one]; exact e
      simpa [t, Set.mem_range] using this
  have hh := h.ultra_tail hF ha ha' hx ht
  rw [Finset.sum_insert (by simp [t]), Finset.sum_image
    (Finsupp.single_left_injective one_ne_zero).injOn] at hh
  simpa [monomialValue] using hh

lemma Sums.ultra_linear [Fintype ι] (h : w.Sums F x y)
    (hF : ∀ d, w.v (coeff d F) ≤ 1) (hx : w.sup x ≤ 1) :
    w.v (y - (constantCoeff F + ∑ i, coeff (Finsupp.single i 1) F * x i))
      ≤ w.sup x ^ 2 := by
  have hbound : w.CoeffBound (fun _ => 1) F 1 := by
    intro d
    simpa [monomialValue_const] using hF d
  simpa using h.ultra_linear_aux hbound (w.sup_nonneg _) hx (fun i => by simpa using w.le_sup x i)

end OAI.NumberTheory.RankCircuits.EC.World
