-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Compact
public import OAI.NumberTheory.HeckeWeil.Money

/-!
# Counting to get graphs

For the expander estimates of `Radix/Expand.lean`, we want
uniform probability in elementary form, with a union bound and iid sampling.
Everything is formulated with masks (= Prop-arrays, as used for the
routing algorithms). Also prove the small support count estimate here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

variable {I J Ω : Type}

lemma pop_univ [Finite I] : pop (fun _ : I => True) = Nat.card I := by
  let := Fintype.ofFinite I; simp [pop_eq, Nat.card_eq_fintype_card]

lemma pop_mono [Finite I] {a b : I → Prop} (h : a ≤ b) : pop a ≤ pop b :=
  Nat.card_le_card_of_injective (fun i : {i // a i} => (⟨i, h i i.2⟩ : {i // b i}))
    (by intro i j eq; exact Subtype.ext (congrArg (fun x : Subtype b => x.val) eq))

lemma pop_prod [Finite I] [Finite J] (a : I → Prop) (b : J → Prop) :
    pop (fun ij : I × J => a ij.1 ∧ b ij.2) = pop a * pop b := by
  unfold pop
  rw [← Nat.card_prod]
  exact Nat.card_congr
    ⟨fun ij => (⟨ij.1.1, ij.2.1⟩, ⟨ij.1.2, ij.2.2⟩),
      fun ij => ⟨(ij.1, ij.2), ij.1.2, ij.2.2⟩, fun _ => rfl, fun _ => rfl⟩

lemma pop_lift [Finite I] [Finite J] (a : I → Prop) :
    pop (fun ij : I × J => a ij.1) = pop a * Nat.card J := by
  simpa [pop_univ] using pop_prod a (fun _ : J => True)

lemma pop_sdiff_add [Finite I] {p q : I → Prop} (h : q ≤ p) :
    pop (fun i => p i ∧ ¬ q i) + pop q = pop p := by
  let := Fintype.ofFinite I
  rw [pop_eq, pop_eq, pop_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : q i
  · simp [e, h _ e]
  · simp [e]

lemma pop_zero [Finite I] {p : I → Prop} : pop p = 0 ↔ ∀ i, ¬ p i := by
  let := Fintype.ofFinite I
  rw [pop_eq, Finset.sum_eq_zero_iff_of_nonneg (by intros; omega)]
  simp

lemma pop_ex [Finite Ω] [Fintype I] (p : I → Ω → Prop) :
    pop (fun ω => ∃ i, p i ω) ≤ ∑ i, pop (p i) := by
  let := Fintype.ofFinite Ω
  simp only [pop_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : ∃ i, p i ω
  · simp only [if_pos h]
    obtain ⟨i, hi⟩ := h
    exact le_trans (by simp [hi]) (Finset.single_le_sum (by intros; omega) (Finset.mem_univ i))
  · simp [h]

lemma pop_lt [Finite Ω] {p : Ω → Prop} (h : pop p < Nat.card Ω) : ∃ ω, ¬ p ω := by
  by_contra! all
  refine (not_le_of_gt h) ?_
  rw [← pop_univ]
  exact pop_mono fun i _ => all i

/-- Density. For probability use nonempty finite `Ω`. -/
def prob (p : Ω → Prop) : ℝ := pop p / (Nat.card Ω : ℝ)

lemma prob_mono [Finite Ω] {p q : Ω → Prop} (h : p ≤ q) : prob p ≤ prob q := by
  unfold prob; gcongr; exact pop_mono h

lemma prob_lt [Finite Ω] [Nonempty Ω] {p : Ω → Prop} (h : prob p < 1) : ∃ ω, ¬ p ω := by
  unfold prob at h
  rw [div_lt_one (by exact_mod_cast Nat.card_pos)] at h
  apply pop_lt; exact_mod_cast h

/-- Union bound. -/
lemma prob_ex [Finite Ω] [Fintype I] (p : I → Ω → Prop) :
    prob (fun ω => ∃ i, p i ω) ≤ ∑ i, prob (p i) := by
  unfold prob
  rw [← Finset.sum_div, ← Nat.cast_sum]
  gcongr
  exact pop_ex p

lemma prob_ex_le [Finite Ω] [Finite I] (p : I → Ω → Prop) {b : ℝ}
    (h : ∀ i, prob (p i) ≤ b) :
    prob (fun ω => ∃ i, p i ω) ≤ (Nat.card I : ℝ) * b := by
  let := Fintype.ofFinite I
  refine (prob_ex p).trans ?_
  simpa [Nat.card_eq_fintype_card] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

lemma prob_univ [Finite I] [Nonempty I] : prob (fun _ : I => True) = 1 := by
  unfold prob
  have h : 0 < (Nat.card I : ℝ) := by exact_mod_cast Nat.card_pos
  rw [pop_univ, div_self h.ne']

lemma prob_not [Finite I] [Nonempty I] (p : I → Prop) :
    prob (fun i => ¬ p i) = 1 - prob p := by
  rw [eq_sub_iff_add_eq, ← prob_univ (I := I)]
  unfold prob
  rw [← add_div, ← Nat.cast_add]
  congr 2
  simpa only [true_and] using pop_sdiff_add (q := p) (p := fun _ => True) (fun _ _ => trivial)

lemma prob_pi [Fintype I] (q : I → J → Prop) :
    prob (fun f : I → J => ∀ i, q i (f i)) = ∏ i, prob (q i) := by
  let e : {f : I → J // ∀ i, q i (f i)} ≃ (∀ i, Subtype (q i)) :=
    ⟨fun f i => ⟨f.1 i, f.2 i⟩, fun g => ⟨fun i => g i, fun i => (g i).2⟩,
     fun _ => rfl, fun _ => rfl⟩
  unfold prob pop
  rw [Nat.card_congr e, Nat.card_pi, Nat.card_pi, Nat.cast_prod, Nat.cast_prod,
    Finset.prod_div_distrib]

lemma prob_const [Finite I] (b : J → Prop) :
    prob (fun f : I → J => ∀ i, b (f i)) = (prob b) ^ Nat.card I := by
  let := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using prob_pi (fun _ : I => b)

/-- Probability that a specified mask maps inside another under iid sampling. -/
lemma prob_cut [Finite I] [Finite J] [Nonempty J] (a : I → Prop) (b : J → Prop) :
    prob (fun f : I → J => ∀ i, a i → b (f i)) = (prob b) ^ pop a := by
  let := Fintype.ofFinite I
  rw [prob_pi (fun i j => a i → b j), pop_eq, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases h : a i <;> simp [h, prob_univ]

open Real

lemma mask_enumerate [Fintype I] (x : ℝ) :
    ∑ p : I → Prop, x ^ pop p = (1 + x) ^ Nat.card I := by
  simp only [pop_eq, ← Finset.prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun (_ : I) (b : Prop) => x ^ if b then 1 else 0)]
  have h : (Finset.univ : Finset Prop) = {False, True} := by ext; simp; tauto
  simp [h, Nat.card_eq_fintype_card]

/-- Support count bound, at a small size. -/
lemma card_masks [Finite I] (s : (I → Prop) → Prop) (k : ℕ)
    (hs : ∀ p, s p → pop p ≤ k) (hk : 0 < k) (le : k ≤ Nat.card I) :
    (Nat.card (Subtype s) : ℝ) ≤ (4 * (Nat.card I : ℝ) / k) ^ k := by
  let := Fintype.ofFinite I
  let x : ℝ := k / (Nat.card I : ℝ)
  have hx : 0 < x := by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := Money.Translate.n_lt _ _ _ _ Money.Translate.nzero (Money.NormLemma.rr (Nat.cast k))
                         let q3 : ℝ := Nat.cast (Nat.card I)
                         have q4 := Money.Translate.n_le _ _ _ _ (Money.NormLemma.rr (Nat.cast k)) (Money.NormLemma.rr q3)
                         have q5 := Money.stepTL _ _ _ (Money.Translate.yes _ _ q2 hk) (Money.Translate.yes _ _ q4 le)
                         let q7 := q3⁻¹
                         have q11 := fun (q6 : q7 ≤ 0) => have q10 := (fun (q8 : 0 < q3) => Money.absurdLt _ _ (Money.DB.Same.pos (Money.DB.invSame q3) q8) q6 :); (Money.refuteLt _ _ q10 :)
                         have q17 := fun (q12 : q7 * Nat.cast k ≤ 0) (q13 : @LT.lt ℝ _ 0 (Nat.cast k)) => have q16 := (fun (q14 : 0 < q7) => Money.absurdLt _ _ (Money.DB.mulPP _ _ q14 q13) q12 :); (Money.refuteLt _ _ q16 :)
                         have q18 := Money.NormLemma.tr _ _ _ (Money.Translate.rdiv (Nat.cast k) q3) (Money.NormLemma.ticomm (Nat.cast k) q7)
                         have q19 := Money.Translate.r_lt _ _ _ _ (Money.NormLemma.rr 0) q18
                         have q23 := fun (q1 : ¬0 < x) => have q20 := (Money.refuteLt _ _ (Money.Translate.no _ _ q19 q1) :); have q21 := (Money.protectCut _ q17 q20 (Money.Translate.yes _ _ q2 hk) :);
                           (Money.badPair _ _ q5 (Money.protectCut _ q11 q21) :)
                         exact Classical.byContradiction q23)
  have h1 : x ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                         let q2 : ℝ := Nat.cast (Nat.card I)
                         let q3 := log q2⁻¹
                         have q4 := Money.payLeft _ _ _ (Money.scale 1 (log (q2⁻¹ * Nat.cast k)) + Money.scale 1 (log (Nat.cast k))) _ (Money.payLeaf 0 1 (log q2))
                         have q5 := Money.payRight _ _ _ (Money.scale 1 (log 1) + Money.scale 0 q3) _ q4
                         have q6 := Money.payLe _ _ _ _ _ _ (@Money.payLeft 1 _ _ _ _ (@Money.payRight 1 _ _ _ _ (@Money.payLeaf 0 1 _))) (Money.payNeg _ _ _ _ q5) (Money.weakenEq _ _ (log_inv q2))
                         have q7 := Money.payZero 1 (Money.scale 1 (log 1) + Money.scale 0 q3 + (Money.scale 0 (log q2) + (Money.scale 1 (log (q2⁻¹ * Nat.cast k)) + Money.scale 1 (log (Nat.cast k)))))
                         have q8 := Money.payLeft _ _ _ (Money.scale 0 q3) _ (Money.payLeaf 1 1 (log 1))
                         have q9 := Money.payLeft _ _ _ (Money.scale 0 (log q2) + (Money.scale 1 (log (q2⁻¹ * Nat.cast k)) + Money.scale 1 (log (Nat.cast k)))) _ q8
                         have q10 := Money.payLe _ _ _ _ _ _ q7 q9 (Money.flipEq _ _ log_one)
                         have q11 := Money.payLeft _ _ _ (Money.scale 1 (log (Nat.cast k))) _ (Money.payLeaf 0 1 (log (q2⁻¹ * Nat.cast k)))
                         have q12 := Money.payRight _ _ _ (Money.scale 0 (log q2)) _ q11
                         have q13 := Money.payRight _ _ _ (Money.scale 2 (log 1) + Money.scale 0 q3) _ q12
                         have q14 := Money.payRight _ _ _ (Money.scale 0 (log (q2⁻¹ * Nat.cast k))) _ (Money.payLeaf 1 1 (log (Nat.cast k)))
                         have q15 := Money.payRight _ _ _ (Money.scale 0 (log q2)) _ q14
                         have q16 := Money.payRight _ _ _ (Money.scale 2 (log 1) + Money.scale 1 q3) _ q15
                         have q17 := Money.payPlus _ _ _ _ _ _ (@Money.payLeft 1 _ _ _ q3 (@Money.payRight 1 _ _ _ q3 (@Money.payLeaf 0 1 q3))) q16
                         have q18 := Money.NormLemma.tr _ _ _ (Money.Translate.rdiv (Nat.cast k) q2) (Money.NormLemma.ticomm (Nat.cast k) (q2⁻¹))
                         have q19 := Money.Translate.r_lt _ _ _ _ (Money.NormLemma.rr 0) q18
                         have q20 := Money.DB.mulLogP _ _ (Money.Translate.yes _ _ q19 hx)
                         have q21 := Money.payLe _ _ _ _ _ _ q13 q17 (Money.weakenEq _ _ q20)
                         have q23 := Money.payLeft _ _ _ (Money.scale 1 q3) _ (Money.payLeaf 1 1 (log 1))
                         have q24 := Money.payLeft _ _ _ (Money.scale 0 (log q2) + (Money.scale 0 (log (q2⁻¹ * Nat.cast k)) + Money.scale 2 (log (Nat.cast k)))) _ q23
                         let q25 := Money.scale 1 (log 1) + Money.scale 1 q3
                         have q26 := Money.payLeft _ _ _ (Money.scale 2 (log (Nat.cast k))) _ (Money.payLeaf 0 1 (log (q2⁻¹ * Nat.cast k)))
                         have q27 := Money.payRight _ _ _ (Money.scale 0 (log q2)) _ q26
                         have q29 := Money.Translate.n_lt _ _ _ _ Money.Translate.nzero (Money.NormLemma.rr (Nat.cast k))
                         have q30 := Money.Translate.n_le _ _ _ _ (Money.NormLemma.rr (Nat.cast k)) (Money.NormLemma.rr q2)
                         have q31 := Money.DB.logPosLe _ _ (Money.Translate.yes _ _ q29 hk) (Money.Translate.yes _ _ q30 le)
                         have q32 := Money.payLe _ _ _ _ _ _ (@Money.payRight 1 _ _ q25 _ (@Money.payRight 1 _ _ _ _ (@Money.payRight 1 _ _ _ _ (Money.payLeaf 1 1 (log (Nat.cast k)))))) (@Money.payRight 1 _ _ q25 _ q4) q31
                         have q35 := fun (q1 : ¬x ≤ 1) => have q22 := (Money.refuteLe _ _ (@Money.Translate.no _ _ (@Money.Translate.r_le _ _ _ _ q18 (@Money.NormLemma.rr _)) q1) :); have q28 := (Money.payLt _ _ _ _ _ _ q24
                           (Money.payRight _ _ _ q25 _ q27) (Money.DB.logPosLt _ _ Money.DB.onePos q22) :); have q33 := (Money.stepLT _ _ _ q21 (Money.stepTL _ _ _ q28 q32) :); have q34 := (Money.stepLT _ _ _
                           (Money.stepLL _ _ _ q6 q10) q33 :); (Money.crash _ q34 :)
                         exact Classical.byContradiction q35)
  apply le_of_mul_le_mul_right _ (pow_pos hx k)
  calc
    _ = ∑ p, if s p then x ^ k else 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter]
      simp
    _ ≤ ∑ p : I → Prop, x ^ pop p := by
      refine Finset.sum_le_sum fun p _ => ?_
      split
      · exact pow_le_pow_of_le_one hx.le h1 (hs _ ‹_›)
      · positivity
    _ = (1 + x) ^ Nat.card I := mask_enumerate x
    _ ≤ exp x ^ Nat.card I := by
      gcongr; linarith [add_one_le_exp x]
    _ ≤ _ := by
      rw [← exp_nat_mul, ← mul_pow]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 : ℝ := Nat.cast (Nat.card I)
       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
       let q4 := q2⁻¹
       let q5 := log q4
       let q6 := log q2
       let q7 := Money.scale 1 q6
       let q8 := log (Nat.cast k)
       let q9 := Money.scale 1 (log 1) + Money.scale 1 q8
       have q10 := Money.payRight _ _ _ q9 _ (Money.payLeft _ _ _ q7 _ (Money.payLeaf 0 1 q5))
       let q11 := log (Nat.cast k * q2)
       let q12 := q4 * (Nat.cast k * q2)
       let q13 := log q12
       let q14 := Money.scale 1 q13
       let q15 := Money.scale 1 q11 + q14
       let q16 := (Nat.cast k)⁻¹ * q12
       let q17 := Money.NormLemma.qp 3 0 * q16
       let q18 := log q17
       let q19 := log q18
       let q20 := q18 * Nat.cast k
       let q21 := log q20
       let q22 := Money.scale 1 q21
       let q23 := Money.scale 1 q19 + q22
       let q24 := q15 + q23
       let q25 := Money.scale 0 q5
       have q26 := Money.payRight _ _ _ q25 _ (Money.payLeaf 0 1 q6)
       have q27 := Money.payLeft _ _ _ q24 _ (Money.payRight _ _ _ q9 _ q26)
       have q28 := Money.payLe _ _ _ _ _ _ (Money.payLeft _ _ _ q24 _ q10) (Money.payNeg _ _ _ _ q27) (Money.weakenEq _ _ (log_inv q2))
       have q29 := Money.payLeft _ _ _ (Money.scale 1 q8) _ (Money.payLeaf 1 1 (log 1))
       let q30 := q25 + Money.scale 0 q6
       have q31 := Money.payLeft _ _ _ q24 _ (Money.payLeft _ _ _ q30 _ q29)
       have q32 := Money.payLe _ _ _ _ _ _ (@Money.payZero 1 _) q31 (Money.flipEq _ _ log_one)
       let q33 := Money.scale 2 (log 1) + Money.scale 1 q8
       have q34 := Money.payRight _ _ _ (q33 + q30) _ (@Money.payLeft 1 _ q15 q23 q11 (@Money.payLeft 1 _ _ q14 q11 (@Money.payLeaf 0 1 q11)))
       have q35 := Money.payRight _ _ _ (Money.scale 2 (log 1)) _ (Money.payLeaf 1 1 q8)
       let q36 := Money.scale 0 q11 + q14 + q23
       have q37 := Money.payLeft _ _ _ q36 _ (Money.payLeft _ _ _ q30 _ q35)
       have q38 := Money.payPlus _ _ _ _ _ _ q37 (@Money.payLeft 1 _ _ q36 q6 (@Money.payRight 1 q30 _ _ q6 q26))
       have q39 := Money.Translate.n_lt _ _ _ _ Money.Translate.nzero (Money.NormLemma.rr (Nat.cast k))
       have q40 := Money.Translate.n_le _ _ _ _ (Money.NormLemma.rr (Nat.cast k)) (Money.NormLemma.rr q2)
       have q41 := Money.stepTL _ _ _ (Money.Translate.yes _ _ q39 hk) (Money.Translate.yes _ _ q40 le)
       have q42 := Money.DB.mulPP _ _ (Money.Translate.yes _ _ q39 hk) q41
       have q43 := Money.payLe _ _ _ _ _ _ q34 q38 (Money.weakenEq _ _ (Money.DB.mulLogP _ _ q42))
       have q44 := Money.stepLL _ _ _ q28 (Money.stepLL _ _ _ q32 q43)
       have q45 := Money.payRight _ _ _ (Money.scale 0 q11) _ (Money.payLeaf 0 1 q13)
       let q46 := Money.scale 2 (log 1) + Money.scale 2 q8
       have q47 := Money.payRight _ _ _ (q46 + (q25 + q7)) _ (Money.payLeft _ _ _ q23 _ q45)
       let q48 := Money.scale 0 q13
       have q49 := Money.payLeft _ _ _ q48 _ (Money.payLeaf 0 1 q11)
       let q50 := Money.scale 1 q5 + q7
       have q51 := Money.payRight _ _ _ (q46 + q50) _ (Money.payLeft _ _ _ q23 _ q49)
       have q52 := Money.payPlus _ _ _ _ _ _ (@Money.payLeft 1 _ _ _ q5 (@Money.payRight 1 _ _ q46 q5 (Money.payLeft _ _ _ q7 _ (Money.payLeaf 0 1 q5)))) q51
       let q54 := q4 * Nat.cast k
       have q59 := fun (q53 : 0 < q54) (q55 : @LE.le ℝ _ 0 (Nat.cast k)) => have q58 := (fun (q56 : q4 ≤ 0) => Money.absurdLe _ _ (Money.DB.mulBN _ _ q56 q55) q53 :); (Money.refuteLe _ _ q58 :)
       have q60 := Money.NormLemma.tr _ _ _ (Money.Translate.rdiv (Nat.cast k) q2) (Money.NormLemma.ticomm (Nat.cast k) q4)
       have q61 := Money.Translate.r_lt _ _ _ _ (Money.NormLemma.rr 0) q60
       have q62 := Money.Translate.nn _ _ (Money.NormLemma.rr (Nat.cast k))
       have q63 := Money.protectCut _ q59 (Money.Translate.yes _ _ q61 hx) q62
       have q64 := Money.DB.mulLogP _ _ (Money.DB.mulPP _ _ q63 q42)
       have q65 := Money.payLe _ _ _ _ _ _ q47 q52 (Money.weakenEq _ _ q64)
       let q66 := Money.scale 1 q11 + q48
       have q67 := Money.payRight _ _ _ q66 _ (@Money.payLeft 1 _ _ q22 q19 (@Money.payLeaf 0 1 q19))
       let q68 := q33 + q50
       have q69 := Money.payPlus _ _ _ _ _ _ (Money.payRight _ _ _ q68 _ q67) (@Money.payLeft 1 q68 _ _ q8 (@Money.payLeft 1 q33 q46 q50 q8 q35))
       have q70 := Money.payRight 1 q22 (Money.scale 2 q21) (Money.scale 0 q19) q21 (Money.payLeaf 1 1 q21)
       have q71 := Money.payRight _ _ _ q68 _ (Money.payRight _ _ _ q66 _ q70)
       let q73 := log (Nat.cast k)⁻¹
       let q79 := q5 + q11
       let q81 := log q16
       let q82 := q73 + q13
       let q84 := log (Money.NormLemma.qp 3 0) + q81
       have q88 := Money.payRight _ _ _ (Money.scale 5000 q73) _ (Money.payLeaf 5000 5000 q8)
       have q89 := Money.payRight _ _ _ (Money.scale 5000 (log 1)) _ q88
       let q90 := Money.scale 5000 q18
       let q91 := Money.scale 48045692 1 + (q90 + Money.scale 69320000 (log (Money.NormLemma.qp 1 0)))
       let q92 := Money.scale 5000 q11
       let q93 := Money.scale 5000 q6 + q92
       let q94 := Money.scale 5000 q5 + q93
       let q95 := Money.scale 5000 q13
       let q96 := Money.scale 5000 q81
       let q97 := q95 + (q96 + Money.scale 5000 (log (Money.NormLemma.qp 3 0)))
       let q98 := q94 + q97
       have q99 := Money.payLeft _ _ _ q98 _ (Money.payRight _ _ _ q91 _ q89)
       have q100 := Money.payLeft _ _ _ (Money.scale 10000 q8) _ (Money.payLeaf 5000 5000 q73)
       have q101 := Money.payRight _ _ _ (Money.scale 5000 (log 1)) _ q100
       have q102 := Money.payLeft _ _ _ q98 _ (Money.payRight _ _ _ q91 _ q101)
       have q104 := Money.payLeft _ _ _ q92 _ (Money.payLeaf 5000 5000 q6)
       have q105 := Money.payRight _ _ _ (Money.scale 5000 q5) _ q104
       let q106 := Money.scale 10000 q73
       let q107 := Money.scale 5000 (log 1) + (q106 + Money.scale 10000 q8)
       let q108 := q91 + q107
       have q109 := Money.payRight _ _ _ q108 _ (Money.payLeft _ _ _ q97 _ q105)
       let q110 := Money.scale 10000 q6 + q92
       have q111 := Money.payLeft _ _ _ q110 _ (Money.payLeaf 5000 5000 q5)
       have q112 := Money.payRight _ _ _ q108 _ (Money.payLeft _ _ _ q97 _ q111)
       let q114 := Money.scale 10000 q5
       let q115 := q114 + q110
       let q116 := q115 + q97
       have q117 := Money.payLeft _ _ _ q116 _ (@Money.payRight 5000 q107 _ q91 _ (@Money.payLeft 5000 _ _ _ _ (@Money.payLeaf 5000 5000 _)))
       have q119 := Money.payLeaf 69310000 10000 (log (Money.NormLemma.qp 1 0))
       have q120 := Money.payRight _ _ _ (Money.scale 48045692 1) _ (Money.payRight _ _ _ q90 _ q119)
       have q121 := Money.payLeft _ _ _ q116 _ (Money.payLeft _ _ _ q107 _ q120)
       let q122 := Money.scale 48045692 1 + (q90 + Money.scale 69310000 (log (Money.NormLemma.qp 1 0)))
       let q123 := q122 + q107
       have q124 := Money.payScale 5000 2 (q123 + q116) (q108 + q116) (log (Money.NormLemma.qp 1 0)) q121
       have q125 := Money.payLeaf 5000 5000 (log (Money.NormLemma.qp 3 0))
       have q126 := Money.payRight _ _ _ q95 _ (Money.payRight _ _ _ q96 _ q125)
       have q127 := Money.payRight _ _ _ q123 _ (Money.payRight _ _ _ q115 _ q126)
       let q129 := q95 + (q96 + Money.scale 10000 (log (Money.NormLemma.qp 3 0)))
       let q130 := q114 + q93 + q129
       have q131 := Money.payLeft _ _ _ q130 _ (@Money.payRight 5000 _ q107 q122 q8 (@Money.payRight 5000 _ _ _ q8 (@Money.payRight 5000 _ _ q106 q8 (Money.payLeaf 5000 5000 q8))))
       have q132 := Money.payPlus _ _ _ _ _ _ q131 (@Money.payRight 5000 q130 _ q123 q6 (@Money.payLeft 5000 _ q115 q129 q6 (@Money.payRight 5000 q93 q110 q114 q6 q104)))
       have q133 := Money.payRight _ _ _ (Money.scale 5000 q6) _ (Money.payLeaf 5000 5000 q11)
       have q134 := Money.payLeft _ _ _ q129 _ (Money.payRight _ _ _ q114 _ q133)
       let q135 := Money.scale 5000 q8
       let q136 := Money.scale 5000 (log 1) + (q106 + q135)
       let q137 := q122 + q136
       have q141 := Money.payPlus _ _ _ _ _ _ (@Money.payRight 5000 _ q130 q137 q5 (@Money.payLeft 5000 q94 _ q129 q5 (@Money.payLeft 5000 _ q114 q93 q5 (Money.payLeaf 5000 5000 q5)))) (Money.payRight _ _ _ q137 _ q134)
       have q142 := Money.payRight _ _ _ q137 _ (@Money.payRight 5000 q129 _ q94 q13 (@Money.payLeft 5000 q95 _ _ q13 (@Money.payLeaf 5000 5000 q13)))
       let q144 := q94 + q129
       have q145 := Money.payLeft _ _ _ q144 _ (@Money.payRight 5000 _ q136 q122 q73 (@Money.payRight 5000 _ _ _ q73 (@Money.payLeft 5000 _ q106 q135 q73 (Money.payLeaf 5000 5000 q73))))
       have q146 := Money.payLeft _ _ _ (Money.scale 10000 (log (Money.NormLemma.qp 3 0))) _ (Money.payLeaf 5000 5000 q81)
       have q147 := Money.payRight _ _ _ q94 _ (Money.payRight _ _ _ q95 _ q146)
       let q148 := Money.scale 5000 (log 1) + (Money.scale 5000 q73 + q135)
       let q149 := q122 + q148
       have q151 := Money.payLeft _ _ _ (Money.scale 69310000 (log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 5000 5000 q18)
       have q152 := Money.payRight _ _ _ (Money.scale 48045692 1) _ q151
       have q153 := Money.payLeft _ _ _ q98 _ (Money.payLeft _ _ _ q148 _ q152)
       let q156 := Money.scale 10000 q18
       let q157 := q156 + Money.scale 69310000 (log (Money.NormLemma.qp 1 0))
       have q158 := Money.payLeft _ _ _ q157 _ (Money.payLeaf 0 48045692 1)
       have q159 := Money.payLeft _ _ _ q98 _ (Money.payLeft _ _ _ q148 _ q158)
       let q160 := Money.scale 0 1 + q157 + q148 + q98
       have q161 := Money.payScale 6932 6931 q160 (Money.scale 48045692 1 + q157 + q148 + q98) 1 q159
       have q162 := Money.payLeaf 69310000 69320000 (log (Money.NormLemma.qp 1 0))
       have q163 := Money.payRight _ _ _ (Money.scale 0 1) _ (Money.payRight _ _ _ q156 _ q162)
       have q164 := Money.payLeft _ _ _ q98 _ (Money.payLeft _ _ _ q148 _ q163)
       let q165 := Money.scale 0 1 + (q156 + Money.scale 138630000 (log (Money.NormLemma.qp 1 0))) + q148 + q98
       have q166 := Money.payScale 6932 10000 q160 q165 (log (Money.NormLemma.qp 1 0)) q164
       have q167 := Money.payLeaf 69320000 69310000 (log (Money.NormLemma.qp 1 0))
       have q168 := Money.payRight _ _ _ (Money.scale 0 1) _ (Money.payRight _ _ _ q156 _ q167)
       have q169 := Money.payLeft _ _ _ q98 _ (Money.payLeft _ _ _ q148 _ q168)
       let q170 := q156 + Money.scale 69320000 (log (Money.NormLemma.qp 1 0))
       let q171 := Money.scale 0 1 + q170 + q148 + q98
       have q172 := Money.payScale 6931 10000 q171 q165 (log (Money.NormLemma.qp 1 0)) q169
       have q173 := Money.payScale 6931 6932 q171 (Money.scale 48045692 1 + q170 + q148 + q98) 1 (@Money.payLeft 48045692 _ _ q98 _ (@Money.payLeft 48045692 _ _ q148 _ (@Money.payLeft 48045692 _ _ q170 _ (Money.payLeaf 0 48045692 1))))
       have q174 := Money.payLeft _ _ _ q98 _ (@Money.payLeft 5000 q91 _ q148 q18 (@Money.payRight 5000 _ q170 _ q18 (@Money.payLeft 5000 q90 q156 _ q18 (Money.payLeaf 5000 5000 q18))))
       have q180 := fun (q72 : q73 = -q8) (q74 : q5 = -q6) (q75 : log 1 = 0) (q76 : log (Money.NormLemma.qp 3 0) = Money.scale 2 (log (Money.NormLemma.qp 1 0)) + log 1) (q77 : q11 = q8 + q6) (q78 : q13 = q79) (q80 : q81 = q82)
         (q83 : q18 = q84) (q85 : Money.scale 6931 1 < Money.scale 10000 (log (Money.NormLemma.qp 1 0))) (q86 : Money.scale 10000 (log (Money.NormLemma.qp 1 0)) < Money.scale 6932 1) => have q103 := (Money.payLe _ _ _ _ _ _
         (Money.payNeg _ _ _ _ q99) q102 (Money.flipEq _ _ q72) :); have q113 := (Money.payLe _ _ _ _ _ _ (Money.payNeg _ _ _ _ q109) q112 (Money.flipEq _ _ q74) :); have q118 := (Money.payLe _ _ _ _ _ _ (@Money.payZero 5000 _) q117
         (Money.flipEq _ _ q75) :); have q128 := (Money.payLe _ _ _ _ _ _ (Money.payPlus _ _ _ _ _ _ q124 q117) q127 (@Money.flipEq _ _ q76) :); have q138 := (Money.payLe _ _ _ _ _ _ q132 (Money.payRight _ _ _ q137 _ q134)
         (@Money.flipEq q11 _ q77) :); have q139 := (Money.stepLL _ _ _ q118 (Money.stepLL _ _ _ q128 q138) :); have q140 := (Money.stepLL _ _ _ (Money.stepLL _ _ _ q103 q113) q139 :); have q143 := (Money.payLe _ _ _ _ _ _ q141 q142
         (Money.flipEq _ _ q78) :); have q150 := (Money.payLe _ _ _ _ _ _ (Money.payPlus _ _ _ _ _ _ q145 q142) (Money.payRight _ _ _ q149 _ q147) (Money.flipEq _ _ q80) :); have q154 := (Money.payLe _ _ _ _ _ _
         (@Money.payPlus 5000 _ _ _ _ q81 (@Money.payRight 5000 q98 q144 q149 _ (@Money.payRight 5000 q97 q129 q94 _ q126)) (Money.payRight _ _ _ q149 _ q147)) q153 (Money.flipEq _ _ q83) :); have q155 := (Money.stepLL _ _ _ q143
         (Money.stepLL _ _ _ q150 q154) :); have q179 := (fun (q87 : q18 ≤ 0) => have q175 := (Money.payLe _ _ _ _ _ _ q174 (@Money.payZero 5000 _) q87 :); have q176 := (Money.stepTL _ _ _ (Money.payLt _ _ _ _ _ _ q172 q173 q86) q175 :);
         have q177 := (Money.stepTT _ _ _ (Money.payLt _ _ _ _ _ _ q161 q166 q85) q176 :); have q178 := (Money.stepLT _ _ _ q140 (Money.stepLT _ _ _ q155 q177) :); (Money.crash _ q178 :) :); (Money.refuteLe _ _ q179 :)
       have q181 := Money.DB.Same.pos (Money.DB.invSame (Nat.cast k)) (Money.Translate.yes _ _ q39 hk)
       have q182 := Money.DB.mulPP _ _ q181 (Money.DB.mulPP _ _ q63 q42)
       have q183 := Money.DB.Same.pos (Money.DB.scaleSame 3 0 q16) q182
       have q184 := Money.protectCut _ q180 (log_inv (Nat.cast k)) (log_inv q2) log_one (Money.LogConst.splitLog 3 1 2 0 rfl) (Money.DB.mulLogP _ _ q42) q64 (Money.DB.mulLogP _ _ q182)
         (Money.DB.mulLogP _ _ q183) Money.LogConst.lower Money.LogConst.upper
       have q185 := Money.DB.mulPP _ _ q184 (Money.Translate.yes _ _ q39 hk)
       have q186 := Money.payLe _ _ _ _ _ _ q69 q71 (Money.flipEq _ _ (Money.DB.mulLogP _ _ q185))
       let q188 := log (rexp q12)
       let q190 := log (HPow.hPow (β := ℝ) q17 (Nat.cast k))
       let q193 := Money.scale 1 q190
       have q194 := Money.payRight _ _ _ q193 _ (Money.payLeaf 0 1 q188)
       let q195 := Money.scale 1 q20
       have q196 := Money.payRight _ _ _ (Money.scale 1 q12 + q195) _ q194
       have q197 := Money.payLeft _ _ _ q195 _ (Money.payLeaf 1 1 q12)
       let q198 := Money.scale 0 q188
       let q199 := q193 + q198
       let q201 := Money.scale 2 q12
       have q202 := Money.payRight _ _ _ q201 _ (Money.payLeaf 0 1 q20)
       have q203 := Money.payLeft _ _ _ q198 _ (Money.payLeaf 1 1 q190)
       have q204 := Money.payRight _ _ _ (q201 + Money.scale 0 q20) _ q203
       have q209 := fun (q187 : q188 = q12) (q189 : q190 = q20) (q191 : q190 < q188) => have q200 := (Money.payLe _ _ _ _ _ _ q196 (Money.payLeft _ _ _ q199 _ q197) (Money.weakenEq _ _ q187) :); have q205 := (Money.payLe _ _ _ _ _ _
         (Money.payLeft _ _ _ q199 _ q202) q204 (Money.flipEq _ _ q189) :); have q208 := (fun (q192 : q12 ≤ q20) => have q206 := (Money.stepTL _ _ _ (@Money.payLt 0 _ _ _ q190 q188 q204 (@Money.payRight 1 q199 _ _ q188 q194) q191)
         (@Money.payLe 1 _ _ _ q12 q20 (@Money.payLeft 1 _ _ _ q12 (@Money.payLeft 1 _ q201 _ q12 (Money.payLeaf 1 1 q12))) (@Money.payLeft 1 _ _ _ q20 (@Money.payRight 1 _ q195 _ q20 (Money.payLeaf 0 1 q20))) q192) :);
         have q207 := (Money.stepLT _ _ _ (Money.stepLL _ _ _ q200 q205) q206 :); (Money.crash _ q207 :) :); (Money.refuteLe _ _ q208 :)
       have q210 := Money.DB.Same.nn (Money.DB.invSame (Nat.cast k)) q62
       have q211 := Money.DB.Same.nn (Money.DB.invSame q2) (Money.Translate.nn _ _ (Money.NormLemma.rr q2))
       have q212 := Money.DB.mulNN _ _ q62 (Money.Translate.nn _ _ (Money.NormLemma.rr q2))
       have q213 := Money.DB.mulNN _ _ q210 (Money.DB.mulNN _ _ q211 q212)
       have q214 := Money.DB.Same.nn (Money.DB.scaleSame 3 0 q16) q213
       have q215 := Money.DB.rpLog _ _ _ (Money.NormLemma.ticomm (Nat.cast k) q18) q214
       have q216 := Money.NormLemma.co rexp _ _ (@Money.NormLemma.tr _ _ q12 (@Money.NormLemma.co₂ _ q2 q2 _ q54 (Money.NormLemma.rr q2) q60) (@Money.NormLemma.tr _ _ q12 (@Money.NormLemma.ticomm q2 q54) (@Money.NormLemma.tiass q4 _ q2)))
       have q217 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ (Money.NormLemma.qp_nat 3) (Money.NormLemma.rr q2)
       have q218 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ q217 (Money.NormLemma.rr ((Nat.cast k)⁻¹))
       have q219 := Money.NormLemma.tr _ _ _ q218 (@Money.NormLemma.tr _ _ _ (@Money.NormLemma.tiass _ q2 _) (@Money.NormLemma.co₂ _ _ _ _ _ (@Money.NormLemma.rr _) (@Money.NormLemma.ticomm q2 _)))
       have q220 := Money.NormLemma.tr _ _ _ (Money.Translate.rdiv (4 * q2) (Nat.cast k)) q219
       have q221 := Money.NormLemma.tiass (Money.NormLemma.qp 3 0) ((Nat.cast k)⁻¹ * q2) q54
       have q222 := Money.NormLemma.tr _ _ _ (Money.NormLemma.tiass ((Nat.cast k)⁻¹) q2 q54) (@Money.NormLemma.co₂ _ _ _ _ q12 (Money.NormLemma.rr ((Nat.cast k)⁻¹)) (@Money.NormLemma.tr _ _ q12 (@Money.NormLemma.ticomm q2 q54)
         (@Money.NormLemma.tiass q4 _ q2)))
       have q223 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ (Money.NormLemma.rr (Money.NormLemma.qp 3 0)) q222
       have q224 := Money.NormLemma.tr _ _ _ (Money.NormLemma.co₂ HMul.hMul _ _ _ _ q220 q60) (Money.NormLemma.tr _ _ _ q221 q223)
       have q225 := Money.NormLemma.co₂ HPow.hPow _ _ _ _ q224 (Money.NormLemma.rr (Nat.cast k))
       have q226 := Money.NormLemma.tr _ _ _ (@Money.Translate.rpowN _ k) q225
       have q231 := Money.payRight _ _ _ (q9 + q50) _ (@Money.payRight 1 _ q23 q15 q19 (@Money.payLeft 1 _ _ q22 q19 (@Money.payLeaf 0 1 q19)))
       let q243 := Money.scale 13390692 1 + (q90 + Money.scale 19320000 (log (Money.NormLemma.qp 1 0)))
       have q244 := Money.payLeft _ _ _ q98 _ (Money.payRight _ _ _ q243 _ q89)
       have q245 := Money.payLeft _ _ _ q98 _ (@Money.payRight 5000 _ q107 q243 q73 q101)
       have q248 := Money.payLeft _ _ _ q116 _ (@Money.payRight 5000 q107 _ q243 _ (@Money.payLeft 5000 _ _ _ _ (@Money.payLeaf 5000 5000 _)))
       have q250 := Money.payLeaf 19310000 10000 (log (Money.NormLemma.qp 1 0))
       have q251 := Money.payRight _ _ _ (Money.scale 13390692 1) _ (Money.payRight _ _ _ q90 _ q250)
       have q252 := Money.payLeft _ _ _ q116 _ (Money.payLeft _ _ _ q107 _ q251)
       let q253 := Money.scale 13390692 1 + (q90 + Money.scale 19310000 (log (Money.NormLemma.qp 1 0)))
       let q254 := q243 + q107
       have q255 := Money.payScale 5000 2 (q253 + q107 + q116) (q254 + q116) (log (Money.NormLemma.qp 1 0)) q252
       have q257 := Money.payRight _ _ _ q106 _ (Money.payLeaf 5000 5000 q8)
       have q258 := Money.payRight _ _ _ (Money.scale 5000 (log 1)) _ q257
       have q259 := Money.payLeft _ _ _ q130 _ (Money.payRight _ _ _ q253 _ q258)
       have q260 := Money.payPlus _ _ _ _ _ _ q259 (@Money.payRight 5000 q130 _ _ q6 (@Money.payLeft 5000 _ q115 q129 q6 (@Money.payRight 5000 q93 q110 q114 q6 q104)))
       let q263 := q253 + q136
       have q264 := Money.payRight _ _ _ q263 _ (@Money.payLeft 5000 q94 _ q129 q5 (@Money.payLeft 5000 _ q114 q93 q5 (Money.payLeaf 5000 5000 q5)))
       have q265 := Money.payPlus _ _ _ _ _ _ q264 (Money.payRight _ _ _ q263 _ q134)
       have q266 := Money.payRight _ _ _ q263 _ (@Money.payRight 5000 q129 _ q94 q13 (@Money.payLeft 5000 q95 _ _ q13 (@Money.payLeaf 5000 5000 q13)))
       have q268 := Money.payLeft _ _ _ q135 _ (Money.payLeaf 5000 5000 q73)
       have q269 := Money.payRight _ _ _ (Money.scale 5000 (log 1)) _ q268
       have q270 := Money.payLeft _ _ _ q144 _ (Money.payRight _ _ _ q253 _ q269)
       have q272 := Money.payLeft _ _ _ q98 _ (@Money.payLeft 5000 q253 _ q148 q18 (@Money.payRight 5000 _ _ _ q18 (@Money.payLeft 5000 q90 q156 _ q18 (Money.payLeaf 5000 5000 q18))))
       let q275 := q156 + Money.scale 19310000 (log (Money.NormLemma.qp 1 0))
       have q276 := Money.payLeft _ _ _ q275 _ (Money.payLeaf 0 13390692 1)
       have q277 := Money.payLeft _ _ _ q98 _ (Money.payLeft _ _ _ q148 _ q276)
       let q278 := Money.scale 0 1 + q275 + q148 + q98
       have q279 := Money.payScale 1932 6931 q278 (Money.scale 13390692 1 + q275 + q148 + q98) 1 q277
       have q280 := Money.payLeaf 19310000 19320000 (log (Money.NormLemma.qp 1 0))
       have q281 := Money.payRight _ _ _ (Money.scale 0 1) _ (Money.payRight _ _ _ q156 _ q280)
       have q282 := Money.payLeft _ _ _ q98 _ (Money.payLeft _ _ _ q148 _ q281)
       let q283 := Money.scale 0 1 + (q156 + Money.scale 38630000 (log (Money.NormLemma.qp 1 0))) + q148 + q98
       have q284 := Money.payScale 1932 10000 q278 q283 (log (Money.NormLemma.qp 1 0)) q282
       have q285 := Money.payLeaf 19320000 19310000 (log (Money.NormLemma.qp 1 0))
       have q286 := Money.payRight _ _ _ (Money.scale 0 1) _ (Money.payRight _ _ _ q156 _ q285)
       have q287 := Money.payLeft _ _ _ q98 _ (Money.payLeft _ _ _ q148 _ q286)
       let q288 := q156 + Money.scale 19320000 (log (Money.NormLemma.qp 1 0))
       let q289 := Money.scale 0 1 + q288 + q148 + q98
       have q290 := Money.payScale 1931 10000 q289 q283 (log (Money.NormLemma.qp 1 0)) q287
       have q291 := Money.payLeft _ _ _ q288 _ (Money.payLeaf 0 13385692 1)
       have q292 := Money.payLeft _ _ _ q98 _ (Money.payLeft _ _ _ q148 _ q291)
       have q293 := Money.payScale 1931 6932 q289 (Money.scale 13385692 1 + q288 + q148 + q98) 1 q292
       have q294 := Money.payLeft _ _ _ (Money.scale 19320000 (log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 5000 5000 q18)
       have q295 := Money.payRight _ _ _ (Money.scale 13385692 1) _ q294
       have q296 := Money.payLeft _ _ _ q98 _ (Money.payLeft _ _ _ q148 _ q295)
       have q297 := Money.payLeft _ _ _ q98 _ (@Money.payLeft 5000 _ q243 q148 _ (@Money.payLeft 5000 _ _ _ _ (@Money.payLeaf 13385692 5000 _)))
       have q302 := fun (q232 : q73 = -q8) (q233 : q5 = -q6) (q234 : log 1 = 0) (q235 : log (Money.NormLemma.qp 3 0) = Money.scale 2 (log (Money.NormLemma.qp 1 0)) + log 1) (q236 : q11 = q8 + q6) (q237 : q13 = q79) (q238 : q81 = q82)
         (q239 : q18 = q84) (q240 : Money.scale 6931 1 < Money.scale 10000 (log (Money.NormLemma.qp 1 0))) (q241 : Money.scale 10000 (log (Money.NormLemma.qp 1 0)) < Money.scale 6932 1) => have q246 := (Money.payLe _ _ _ _ _ _
         (Money.payNeg _ _ _ _ q244) q245 (Money.flipEq _ _ q232) :); have q247 := (Money.stepLL _ _ _ q246 (@Money.payLe 5000 _ _ _ _ q5 (@Money.payNeg 5000 _ _ q6 (@Money.payRight 5000 q98 _ _ q6 (Money.payLeft _ _ _ q97 _ q105)))
         (@Money.payRight 5000 _ q116 _ q5 (Money.payLeft _ _ _ q97 _ q111)) (@Money.flipEq q5 _ q233)) :); have q249 := (Money.payLe _ _ _ _ _ _ (@Money.payZero 5000 _) q248 (Money.flipEq _ _ q234) :); have q256 := (Money.payLe _ _ _ _ _ _
         (Money.payPlus _ _ _ _ _ _ q255 q248) (@Money.payRight 5000 q116 _ _ _ (Money.payRight _ _ _ q115 _ q126)) (@Money.flipEq _ _ q235) :); have q261 := (Money.payLe _ _ _ _ _ _ q260 (@Money.payRight 5000 q130 _ _ q11 q134)
         (@Money.flipEq q11 _ q236) :); have q262 := (Money.stepLL _ _ _ q249 (Money.stepLL _ _ _ q256 q261) :); have q267 := (Money.payLe _ _ _ _ _ _ q265 q266 (Money.flipEq _ _ q237) :); have q271 := (Money.payLe _ _ _ _ _ _
         (Money.payPlus _ _ _ _ _ _ q270 q266) (@Money.payRight 5000 q144 _ _ q81 q147) (Money.flipEq _ _ q238) :); have q273 := (Money.payLe _ _ _ _ _ _ (@Money.payPlus 5000 _ _ _ _ q81 (@Money.payRight 5000 q98 q144 _ _
         (@Money.payRight 5000 q97 q129 q94 _ q126)) (@Money.payRight 5000 q144 _ _ q81 q147)) q272 (Money.flipEq _ _ q239) :); have q274 := (Money.stepLL _ _ _ q267 (Money.stepLL _ _ _ q271 q273) :); have q301 := (fun (q242 : q18 < 1) =>
         have q298 := (Money.stepTT _ _ _ (Money.payLt _ _ _ _ _ _ q290 q293 q241) (Money.payLt _ _ _ _ _ _ q296 q297 q242) :); have q299 := (Money.stepTT _ _ _ (Money.payLt _ _ _ _ _ _ q279 q284 q240) q298 :);
         have q300 := (Money.stepLT _ _ _ (Money.stepLL _ _ _ q247 q262) (Money.stepLT _ _ _ q274 q299) :); (Money.crash _ q300 :) :); (Money.refuteLt _ _ q301 :)
       have q303 := Money.protectCut _ q302 (log_inv (Nat.cast k)) (log_inv q2) log_one (Money.LogConst.splitLog 3 1 2 0 rfl) (Money.DB.mulLogP _ _ q42) q64 (Money.DB.mulLogP _ _ q182)
         (Money.DB.mulLogP _ _ q183) Money.LogConst.lower Money.LogConst.upper
       have q304 := Money.Bridge.cmpLe _ _ _ (Money.Bridge.right 1) _ _ _ (Money.Bridge.right q18) Money.DB.onePos q303
       have q305 := Money.payLe _ _ _ _ _ _ (@Money.payLeft 1 _ q68 _ _ (@Money.payLeft 1 q9 q33 q50 _ q29)) q231 q304
       have q307 := fun (q1 : ¬rexp (q2 * x) ≤ (4 * q2 / Nat.cast k * x) ^ k) => have q227 := (Money.Translate.no _ _ (Money.Translate.r_le _ _ _ _ q216 q226) q1 :); have q228 := (Money.DB.logPosLt _ _ (Money.DB.rpPos _ (Nat.cast k) q183)
         (Money.refuteLe _ _ q227) :); have q229 := (Money.Bridge.cmpLt _ _ _ (Money.Bridge.right q20) _ _ _ (Money.Bridge.right q12) q185 (Money.protectCut _ q209 (log_exp q12) q215 q228) :); have q230 := (Money.payLt _ _ _ _ _ _ q71
         (@Money.payRight 1 _ _ q68 q13 (@Money.payLeft 1 q66 q15 _ q13 (@Money.payRight 1 q48 q14 _ q13 (Money.payLeaf 0 1 q13)))) q229 :); have q306 := (Money.stepLT _ _ _ (Money.stepLL _ _ _ q65 q186) (Money.stepTL _ _ _ q230 q305) :);
         (Money.crash _ (Money.stepLT _ _ _ q44 q306) :)
       exact Classical.byContradiction q307)

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
