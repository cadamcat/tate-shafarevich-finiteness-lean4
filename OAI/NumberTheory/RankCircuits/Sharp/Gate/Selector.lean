-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Width
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.SmallSelector

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Encoder Real NumberField

variable {K : Type} [Field K]

/-- Constant for selectors and cuts. -/
structure Fuel (z : Zoom K) (C : ℝ) : Prop where
  big : 1 ≤ C
  digits : ∃ D : ℝ, 1 ≤ D ∧ 1000000 + D ≤ C ∧ Digitizes z 1000000 D

lemma fuel_supply (h : DigitSupply) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K],
      (∀ σ : Arch K, Fuel (.focus σ) C) ∧
      (∃ D, Fuel (.wide (K := K)) D) := by
  obtain ⟨C,hC,h⟩ := h 1000000 (by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                    have q5 := fun (q1 : @Not (@LE.le ℝ _ 1 1000000)) => have q3 : (1000000 : ℝ) < 1 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 : (0 : ℝ) < 0) :)
                                    exact Classical.byContradiction q5))
  refine ⟨1000000+C, by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                         have q5 := fun (q1 : ¬1 ≤ 1000000 + C) => have q3 : ((1000000 + C) : ℝ) < 1 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination hC + q3 : (0 : ℝ) < 0) :)
                         exact Classical.byContradiction q5), ?_⟩
  intro K _ _ _ _
  obtain ⟨hf,D,hD,hw⟩ := h K
  exact ⟨fun σ => ⟨by (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                       have q5 := fun (q1 : ¬1 ≤ 1000000 + C) => have q3 : ((1000000 + C) : ℝ) < 1 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination hC + q3 : (0 : ℝ) < 0) :)
                       exact Classical.byContradiction q5),C,hC,le_rfl,hf σ⟩,1000000+D,by (set_option backward.isDefEq.respectTransparency false in
                                                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                                                                           have q5 := fun (q1 : ¬1 ≤ 1000000 + D) => have q3 : ((1000000 + D) : ℝ) < 1 := ((not_le.mp q1) :);
                                                                                             (lt_irrefl _ (by linear_combination hD + q3 : (0 : ℝ) < 0) :)
                                                                                           exact Classical.byContradiction q5),D,hD,le_rfl,hw⟩

namespace Game

variable (G : Game K) [G.Live] {z : Zoom K} {C g a b : ℝ} {x y : G.Signal}

/-- One cut. -/
theorem take (hf : Fuel z C) (hg : 32 ≤ g)
    (hx : Width z a x) (l : Line) (t : ℝ) :
    G.Get g (fun U =>
      ∃ v : G.Signal, Width z (a+C*g) v ∧
        ∀ w ∈ U, w.Take l t x v) := by
  obtain ⟨D,hD,hC,dig⟩ := hf.digits
  obtain ⟨_,d,dx⟩ := hx.digits dig
  have hi i : 1 ≤ g + d.cost i := by (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1 _ qi2
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                      have q6 := fun (q1 : ¬1 ≤ g + d.cost i) => have q3 : (0 : ℝ) ≤ (d.cost i) := ((@Digits.nonneg K qi1 z 1000000 D a qi2 d i) :); have q4 : ((g + d.cost i) : ℝ) < 1 := ((not_le.mp q1) :);
                                        (lt_irrefl _ (by linear_combination q3 + q4 + hg : (0 : ℝ) < 0) :)
                                      exact Classical.byContradiction q6)
  refine (Get.fraction d.total (fun i =>
    G.take_int (hi i) ((d.small x i).mono (by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1 _ qi2
                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                               have q6 := fun (q1 : ¬0 ≤ g + d.cost i) => have q3 : (1 : ℝ) ≤ (g + d.cost i) := ((hi i) :); have q4 : ((g + d.cost i) : ℝ) < 0 := ((not_le.mp q1) :);
                                                 (lt_irrefl _ (by linear_combination q3 + q4 : (0 : ℝ) < 0) :)
                                               exact Classical.byContradiction q6))) l t)).map ?_
  intro U h
  choose v hv hc using h
  refine ⟨∑ i, d.coeff i • v i,
    (d.combine (32*g) (fun i => ((hv i).width z).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1 _ qi2
                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                                           have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                                           have q7 := fun (q1 : ¬32 * (g + d.cost i) ≤ 32 * g + 1000000 * d.cost i) => have q4 : (0 : ℝ) ≤ (d.cost i) := ((@Digits.nonneg K qi1 z 1000000 D a qi2 d i) :);
                                                             have q5 : ((32 * g + 1000000 * d.cost i) : ℝ) < (32 * (g + d.cost i)) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q4 + (1 / 999968) * q5 : (0 : ℝ) < 0) :)
                                                           exact Classical.byContradiction q7)))).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                                                                                            have q5 := fun (q1 : ¬D + a + 32 * g ≤ a + C * g) => have q3 : ((a + C * g) : ℝ) < (D + a + 32 * g) := ((not_le.mp q1) :);
                                                                                                              (lt_irrefl _ (by linear_combination (1 / 999968) * (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
                                                                                                                                 (mul_pos (by norm_num : (0 : ℝ) < (999969 / 32)) (by norm_num : (0 : ℝ) < 1)) (mul_nonneg
                                                                                                                                 (by norm_num : (0 : ℝ) ≤ (1 / 32)) (sub_nonneg.mpr hC))) (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 32))
                                                                                                                                 (sub_nonneg.mpr hD)))) (sub_nonneg.mpr hg)) + (1 / 999968) * q3 + (1 / 999968) * hC + (31 / 999968) * (mul_pos
                                                                                                                                 (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < (999969 / 32))
                                                                                                                                 (by norm_num : (0 : ℝ) < 1)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 32)) (sub_nonneg.mpr hC))) (mul_nonneg
                                                                                                                                 (by norm_num : (0 : ℝ) ≤ (1 / 32)) (sub_nonneg.mpr hD))) (add_pos_of_pos_of_nonneg (mul_pos
                                                                                                                                 (by norm_num : (0 : ℝ) < 32) (by norm_num : (0 : ℝ) < 1)) (sub_nonneg.mpr hg))) : (0 : ℝ) < 0) :)
                                                                                                            exact Classical.byContradiction q5)),
    ?_⟩
  intro w hw p
  conv_rhs => rw [←dx]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [hc i w hw p]

/-- Binary selector. -/
theorem selector (hf : Fuel z C) {d : Knife} (hg : 32 ≤ g)
    (hd : exp (-g) ≤ d.eta) (hx : Width z a x) (hy : Width z b y) :
    G.Get g (fun U =>
      ∃ v : G.Signal, Width z (a+b+C*g) v ∧
        ∀ w ∈ U, d.Cuts (w.e x) (w.e y) (w.e v)) := by
  obtain ⟨D,hD,hC,dig⟩ := hf.digits
  obtain ⟨_,e,ex⟩ := hx.digits dig
  obtain ⟨_,f,fy⟩ := hy.digits dig
  have sm i j : g ≤ g + e.cost i + f.cost j := by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 _ qi2 qi3
                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                                   have q7 := fun (q1 : ¬g ≤ g + e.cost i + f.cost j) => have q3 : (0 : ℝ) ≤ (f.cost j) := ((@Digits.nonneg K qi1 z 1000000 D b qi3 f j) :);
                                                     have q4 : (0 : ℝ) ≤ (e.cost i) := ((@Digits.nonneg K qi1 z 1000000 D a qi2 e i) :); have q5 : ((g + e.cost i + f.cost j) : ℝ) < g := ((not_le.mp q1) :);
                                                     (lt_irrefl _ (by linear_combination q3 + q4 + q5 : (0 : ℝ) < 0) :)
                                                   exact Classical.byContradiction q7)
  refine (Get.fraction e.total (fun i =>
    Get.fraction f.total (fun j =>
      Knife.small (G := G) (hg.trans (sm i j))
        ((exp_le_exp.mpr (neg_le_neg (sm i j))).trans hd)
        ((e.small x i).mono (by (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 _ qi2 qi3
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                 have q6 := fun (q1 : ¬0 ≤ g + e.cost i + f.cost j) => have q3 : ((g + e.cost i + f.cost j) : ℝ) < 0 := ((not_le.mp q1) :); have q4 : (g : ℝ) ≤ (g + e.cost i + f.cost j) := ((sm i j) :);
                                   (lt_irrefl _ (by linear_combination hg + q3 + q4 : (0 : ℝ) < 0) :)
                                 exact Classical.byContradiction q6)))
        ((f.small y j).mono (by (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 _ qi2 qi3
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                 have q6 := fun (q1 : ¬0 ≤ g + e.cost i + f.cost j) => have q3 : ((g + e.cost i + f.cost j) : ℝ) < 0 := ((not_le.mp q1) :); have q4 : (g : ℝ) ≤ (g + e.cost i + f.cost j) := ((sm i j) :);
                                   (lt_irrefl _ (by linear_combination hg + q3 + q4 : (0 : ℝ) < 0) :)
                                 exact Classical.byContradiction q6)))))).map ?_
  intro U h
  choose v hv hc using h
  refine ⟨∑ i, e.coeff i • ∑ j, f.coeff j • v i j, ?_, ?_⟩
  · exact (e.combine (D+b+1000000*g) (fun i =>
      (f.combine (1000000*(g+e.cost i))
        (fun j => ((hv i j).width z).mono (by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1 _ qi2 qi3
                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                               have q5 := fun (q1 : ¬1000000 * (g + e.cost i + f.cost j) ≤ 1000000 * (g + e.cost i) + 1000000 * f.cost j) =>
                                                 have q3 : ((1000000 * (g + e.cost i) + 1000000 * f.cost j) : ℝ) < (1000000 * (g + e.cost i + f.cost j)) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 : (0 : ℝ) < 0) :)
                                               exact Classical.byContradiction q5)))).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                rename_i qi1 _ qi2 _
                                                                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                                                                                have q5 := fun (q1 : ¬D + b + 1000000 * (g + e.cost i) ≤ D + b + 1000000 * g + 1000000 * e.cost i) =>
                                                                                                  have q3 : ((D + b + 1000000 * g + 1000000 * e.cost i) : ℝ) < (D + b + 1000000 * (g + e.cost i)) := ((not_le.mp q1) :);
                                                                                                  (lt_irrefl _ (by linear_combination q3 : (0 : ℝ) < 0) :)
                                                                                                exact Classical.byContradiction q5)))).mono (by 
                                                                                (set_option backward.isDefEq.respectTransparency false in
                                                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                                                                 have q7 := fun (q1 : ¬D + a + (D + b + 1000000 * g) ≤ a + b + C * g) =>
                                                                                   have q3 : ((a + b + C * g) : ℝ) < (D + a + (D + b + 1000000 * g)) := ((not_le.mp q1) :);
                                                                                   have q4 : ((a + b + C * g) : ℝ) < (D + a + (D + b + 1000000 * g)) := ((not_le.mp q1) :);
                                                                                   have q5 : ((a + b + C * g) : ℝ) < (D + a + (D + b + 1000000 * g)) := ((not_le.mp q1) :);
                                                                                   (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (add_pos (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < (3 / 3200000))
                                                                                                      (by norm_num : (0 : ℝ) < 1)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 1000000)) (sub_nonneg.mpr hC))) (add_pos_of_pos_of_nonneg (mul_pos
                                                                                                      (by norm_num : (0 : ℝ) < (1 / 32000000)) (sub_pos.mpr q3)) (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 32000000)) (mul_nonneg
                                                                                                      (le_of_lt (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < 1000001) (by norm_num : (0 : ℝ) < 1))
                                                                                                      (sub_nonneg.mpr hC)) (sub_nonneg.mpr hD))) (sub_nonneg.mpr hg))) (mul_nonneg (by norm_num : (0 : ℝ) ≤ (3 / 3200000))
                                                                                                      (sub_nonneg.mpr hD)))))) (sub_nonneg.mpr hD)) + (1 / 32) * (mul_nonneg (sub_nonneg.mpr hC)
                                                                                                      (sub_nonneg.mpr hg)) + (1000001 / 1000000) * hC + (1000001 / 32000000) * q4 + (1 / 1000000) * (mul_pos (add_pos_of_pos_of_nonneg
                                                                                                      (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < 1000001) (by norm_num : (0 : ℝ) < 1)) (sub_nonneg.mpr hC))
                                                                                                      (sub_nonneg.mpr hD)) (add_pos (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < (3 / 3200000)) (by norm_num : (0 : ℝ) < 1))
                                                                                                      (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 1000000)) (sub_nonneg.mpr hC))) (add_pos_of_pos_of_nonneg (mul_pos
                                                                                                      (by norm_num : (0 : ℝ) < (1 / 32000000)) (sub_pos.mpr q5)) (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 32000000)) (mul_nonneg
                                                                                                      (le_of_lt (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < 1000001) (by norm_num : (0 : ℝ) < 1))
                                                                                                      (sub_nonneg.mpr hC)) (sub_nonneg.mpr hD))) (sub_nonneg.mpr hg))) (mul_nonneg (by norm_num : (0 : ℝ) ≤ (3 / 3200000))
                                                                                                      (sub_nonneg.mpr hD)))))) + (3000003 / 3200000) * hD : (0 : ℝ) < 0) :)
                                                                                 exact Classical.byContradiction q7))
  · intro w hw
    rw [← ex, ← fy]
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
    exact Knife.Cuts.sum (fun i j => hc i j w hw) _ _

end Game

end OAI.NumberTheory.RankCircuits.Sharp
