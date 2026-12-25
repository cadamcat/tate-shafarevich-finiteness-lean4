-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.ShaAV.Seed.Inner.Majority
public import OAI.NumberTheory.ShaAV.Seed.Inner.Patch
public import OAI.NumberTheory.ShaAV.Mark.API
public import OAI.NumberTheory.ShaAV.NN.Theory
import OAI.NumberTheory.ShaAV.Seed.Inner.Arithmetic

/-!
# Forcing a majority orbit

We apply the stable patch construction at the identity with near-maximal
exponents in every variable. The exponents are adjusted by bounded amounts
to secure coprimality conditions, and the constant term is chosen to have
absolute value that of a uniformizer. Thus the roots have coordinate
valuations with pairwise coprime denominators (the exponents), forcing
point fields to have degree at least the product.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter Module
namespace SAV.Inner

variable [NNData] {X : AV}

private theorem choose_near_maximal (hg : 0 < X.g) (B : ℕ) (q : Nat.Primes) :
    ∃ C : ℕ, 0 < C ∧ ∀ L : ℕ, C ≤ L →
      ∃ m : ℕ, 0 < m ∧ m + B ≤ L ∧ ∃ n : Fin X.g → ℕ,
        (∀ i, 0 < n i) ∧ (∀ i, ¬ q.val ∣ n i) ∧
        Pairwise (fun i j => (n i).Coprime (n j)) ∧
        (∀ i, n i * X.wt i ≤ m * X.e) ∧ X.e * (L-C)^X.g ≤ ∏ i, n i := by
  obtain ⟨D, hD⟩ := exponents X.factor X.factor_pos q.val q.prop
  refine ⟨B + D + 1, by omega, fun L hL => ⟨L-B, by omega, by omega, ?_⟩⟩
  obtain ⟨n, hp, hu, hc, upper, lower⟩ := hD (L-B) (by omega)
  refine ⟨n, hp, hu, hc, fun i => ?_, ?_⟩
  · rw [← X.factor_mul_wt i, ← mul_assoc, mul_comm (L-B)]
    exact Nat.mul_le_mul_right _ (upper i)
  · calc
      _ = ∏ i, X.factor i * (L - (B+D+1)) := by
        rw [Finset.prod_mul_distrib, X.factor_prod hg, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod' fun i _ =>
        le_trans (Nat.mul_le_mul_left _ (by omega)) (lower i)

private theorem high_degree {K H : Amb} [NumberField H]
    (hdef : X.param.Defined K) (hle : K ≤ H) {x : X} (hx : X.Rat H x)
    {n : Fin X.g → ℕ} (cop : Pairwise fun i j => (n i).Coprime (n j))
    (w : World) [Mist.Ultra w.v]
    (c : K) (hc : 0 < w.v c) (hc' : w.v c < 1)
    (gap : ∀ a : K, w.v a < 1 → w.v a ≤ w.v c)
    (root : ∀ i, w.v (X.param.eval x i) ^ n i = w.v c) :
    (∏ i, n i) * finrank ℚ K ≤ finrank ℚ H := by
  letI := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI := FiniteDimensional.right ℚ K H
  rw [← finrank_mul_finrank ℚ K H, mul_comm]
  refine Nat.mul_le_mul_left _ (degree_bound (w.v.comp H.val.toRingHom.injective)
    (fun a b => Mist.Ultra.na (v := w.v) (a : ℂ) (b : ℂ))
    (algebraMap K H c) hc hc' gap n cop (fun i => ?_))
  exact ⟨⟨X.param.eval x i, sum_mem fun j _ =>
    H.mul_mem (hle (hdef i j)) (H.div_mem (hx _) (hx _))⟩, root i⟩

/-- Majority orbit forcing. -/
theorem majorityKit [MetricKit] [DiscKit] [NNTheory] [PatchKit] [Mark.Lifting] [Pads] :
    MajorityKit where
  often X _ _ hg := by
    obtain ⟨B, lift⟩ := Mark.Lifting.solveMarks X hg
    filter_upwards [lift, X.slack.cofinite, X.param.discSlack.cofinite] with q lift hs hd
    obtain ⟨C, hC, hex⟩ := choose_near_maximal hg B q
    refine ⟨C, hC, ?_⟩
    intro K _ hdef e L hL
    let w := World.fin e
    obtain ⟨m, hm, hmL, n, hn, hu, cop, hw, lower⟩ := hex L hL
    have hp := X.param_defined hdef
    have disc : X.param.Disc w 1 := by
      simpa only [w, hd, inv_one] using DiscKit.global_disc (hp.mono (le_alg K)) w
    obtain ⟨j, hj⟩ := X.exists_peak w 0
    obtain ⟨c, hc, hc', gap⟩ := Pads.uniformizer K e
    -- Choose target sections using the prescribed binomial packets.
    choose t ht cov fee jets using fun i : Fin X.g =>
      lift e K hdef m L hm hmL 0 hdef.rat_zero j hj (binomial i (n i) c)
        (coeff_binomial_mem c.property i _) (coeff_binomial_int w hc'.le i _)
    simp only [X.sec_one]
    refine ⟨t, ht, cov, fee, ?_⟩
    intro f hf approx
    -- Uniformizer size guarantees the accuracy needed in the patch lemma.
    have hq : 1 < (q.val : ℝ) := by exact_mod_cast q.prop.one_lt
    have prec : (q.val : ℝ)⁻¹ ^ 2 < w.v c := by
      have hqv : ‖e ((q.val : K) : ℂ)‖ = (q.val : ℝ)⁻¹ := by
        exact_mod_cast World.v_p e
      have := gap q.val (by rw [hqv]; (set_option backward.isDefEq.respectTransparency false in
                                       let qq2 : ℝ := Nat.cast q.val
                                       let qq3 := Tropic.Step.one Mist.kit
                                       let qq4 := Tropic.Op.inv Mist.kit qq2
                                       let qq5 := Real.log qq4
                                       let qq6 := Tropic.Op.sub Mist.kit (Real.log qq2) (Real.log qq3)
                                       let qq7 : (Tropic.Basis Mist.kit) := { base := 15, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => qq5) (Tropic.fork Mist.kit 1 (fun h => Real.log qq2) fun h =>
                                                                                Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log qq3) qq5) (Tropic.fork Mist.kit 4 (fun h => Real.log qq3)
                                         fun h => qq6)) }
                                       have qq8 := Tropic.spot_intro Mist.kit qq7 3 (Tropic.Op.sub Mist.kit (Real.log qq3) qq5) 15 rfl rfl
                                       have qq9 := Tropic.spot_intro Mist.kit qq7 4 (Real.log qq3) 15 rfl rfl
                                       have qq10 := Tropic.Lin.radd _ _ _ _ qq8 _ _ (Tropic.spot_intro Mist.kit qq7 0 qq5 15 rfl rfl) _ _ qq9 (Tropic.Op.subRow Mist.kit (Real.log qq3) qq5)
                                       have qq11 := Tropic.spot_intro Mist.kit qq7 1 (Real.log qq2) 15 rfl rfl
                                       have qq12 := Tropic.Op.subRow Mist.kit (Real.log qq2) (Real.log qq3)
                                       have qq13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit qq7 5 qq6 15 rfl rfl) _ _ qq9 _ _ qq11 qq12
                                       have qq14 := Tropic.Lin.rzNeg Mist.kit qq7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 15 1)))) qq13
                                       have qq15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) _ _
                                         (@Tropic.spot_intro _ _ 2 _ 15 rfl rfl) (@Mist.Rule.log_inv qq2))) _ (Tropic.Lin.rzPlus _ _ _ qq10 _ qq14)
                                       have qq16 := Tropic.spot_intro Mist.kit qq7 2 (Tropic.Step.zero Mist.kit) 15 rfl rfl
                                       have qq17 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                       have qq18 := Tropic.Lin.ofGood Mist.kit qq7 true qq6 true (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 15 2)) qq16 qq17
                                       have qq19 := Tropic.Lin.plus Mist.kit qq7 true qq6 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 15 1))))))) (Tropic.Lin.ofZero _ _ true qq6 _ qq15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) qq18
                                       have qq20 := Tropic.Step.of_zero Mist.kit (Real.log qq3) false Real.log_one
                                       have qq21 := Tropic.Lin.times Mist.kit qq7 true qq6 (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Lin.ofGood _ _ _ qq6 _ _ _ qq9 qq20) 2
                                       have qq30 := fun (qq28 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq2 qq3)) => @Iff.mp (1 < qq2) _ (Tropic.Op.ltNot Mist.kit qq3 qq2) hq (@Iff.mpr _ _ (@Tropic.Op.leSub _ qq2 qq3) qq28)
                                       have qq31 := Mist.Rule.bridge_s qq2 qq3 false qq30 (Tropic.Step.pos_one Mist.kit)
                                       have qq33 := fun (qq1 : ¬qq2⁻¹ < 1) => have qq24 := (fun (qq22 : ¬Tropic.Op.le Mist.kit qq3 qq4) => qq1 (@Iff.mpr _ _ (@Tropic.Op.ltNot _ qq4 qq3) qq22) :); have qq25 := (@Iff.mp _
                                         (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq3 qq4)) (Tropic.Op.leSub Mist.kit qq3 qq4) (Classical.byContradiction qq24) :); have qq26 := (Mist.Rule.bridge_lr qq3 qq4 false qq25
                                         (Tropic.Step.pos_one Mist.kit) :); have qq27 := (Tropic.Lin.plus Mist.kit qq7 true qq6 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 4)) 2) qq21 (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 15 3))) (Tropic.Lin.ofGood _ _ true qq6 true _ _ qq8 qq26) :); (Tropic.Lin.finish Mist.kit qq7 true qq6 true (Tropic.Pack.spot (Nat.pow 15 5)) (@Tropic.spot_intro _ _ 5 _ 15 rfl rfl)
                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                    (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))
                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 0)))
                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                    (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                    (Nat.pow 15 1))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                                    (Tropic.Pack.spot (Nat.pow 15 4)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))
                                                                                                                    (Tropic.Lin.plus _ _ _ _ _ qq19 _ qq27) 0 (@Tropic.checked _ qq7 _ 15 rfl rfl) qq31 :)
                                       exact Classical.byContradiction qq33))
      rw [hqv] at this
      exact lt_of_lt_of_le (by (set_option backward.isDefEq.respectTransparency false in
                                let qq2 : ℝ := Nat.cast q.val
                                let qq3 : ℝ := Tropic.Op.inv Mist.kit qq2
                                let qq4 := Real.log qq3
                                let qq5 : ℝ := Tropic.Op.pow Mist.kit qq3 2
                                let qq6 := Real.log qq5
                                let qq7 : ℝ := Tropic.Step.one Mist.kit
                                let qq8 : ℝ := Tropic.Op.sub Mist.kit (Real.log qq2) (Real.log qq7)
                                let qq9 : (Tropic.Basis Mist.kit) := { base := 17, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => qq4) (Tropic.fork Mist.kit 1 (fun h => Real.log qq2) fun h => Tropic.Step.zero Mist.kit))
                                                                         (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => qq6) fun h => Tropic.Op.sub Mist.kit qq4 qq6) (Tropic.fork Mist.kit 5 (fun h => qq8) fun h =>
                                  Real.log qq7)) }
                                have qq10 := Tropic.spot_intro Mist.kit qq9 1 (Real.log qq2) 17 rfl rfl
                                have qq11 := Tropic.spot_intro Mist.kit qq9 2 (Tropic.Step.zero Mist.kit) 17 rfl rfl
                                have qq12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit qq9 0 qq4 17 rfl rfl) _ _ qq10 _ _ qq11 (Mist.Rule.log_inv qq2)
                                have qq13 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro Mist.kit qq9 3 qq6 17 rfl rfl) _ _ (Tropic.spot_intro Mist.kit qq9 0 qq4 17 rfl rfl) _ _ (Mist.Rule.log_pow qq3 2)
                                have qq14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq12) _ (Tropic.Lin.rzNeg _ _ _ qq13)
                                have qq15 := Tropic.spot_intro Mist.kit qq9 4 (Tropic.Op.sub Mist.kit qq4 qq6) 17 rfl rfl
                                have qq16 := Tropic.Lin.radd _ _ _ _ qq15 _ _ (Tropic.spot_intro Mist.kit qq9 3 qq6 17 rfl rfl) _ _ (Tropic.spot_intro Mist.kit qq9 0 qq4 17 rfl rfl) (Tropic.Op.subRow Mist.kit qq4 qq6)
                                have qq17 := Tropic.spot_intro Mist.kit qq9 6 (Real.log qq7) 17 rfl rfl
                                have qq18 := Tropic.Op.subRow Mist.kit (Real.log qq2) (Real.log qq7)
                                have qq19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit qq9 5 qq8 17 rfl rfl) _ _ qq17 _ _ qq10 qq18
                                have qq20 := Tropic.Lin.rzNeg Mist.kit qq9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) qq19
                                have qq21 := Tropic.Lin.rzPlus _ _ _ qq14 _ (Tropic.Lin.rzPlus _ _ _ qq16 _ qq20)
                                have qq22 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                have qq23 := Tropic.Lin.plus Mist.kit qq9 true qq8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
                                  (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                  (Tropic.Pack.spot (Nat.pow 17 0)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 17 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))))
                                  (Tropic.Lin.ofZero _ _ true qq8 _ qq21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Lin.ofGood _ _ _ qq8 _ _ _ qq11 qq22)
                                let qq30 : ℝ := Tropic.Op.sub Mist.kit qq2 qq7
                                have qq33 := fun (qq29 : ¬Tropic.Good Mist.kit true false qq30) => have qq31 := (@Iff.mpr _ (Tropic.Good Mist.kit true true qq30) (Tropic.Op.leSub Mist.kit qq2 qq7) (Tropic.Step.sign_cover _ _ qq29) :);
                                  (@Iff.mp (1 < qq2) _ (Tropic.Op.ltNot Mist.kit qq7 qq2) hq qq31 :)
                                have qq34 := Tropic.Step.inv_good Mist.kit qq2 qq3 rfl true true
                                have qq36 := fun (qq28 : Tropic.Good Mist.kit true true qq3) => Mist.Rule.bridge_np qq2 qq7 false (Classical.byContradiction qq33) (Tropic.Step.pos_one Mist.kit) (Iff.mp qq34 qq28)
                                have qq38 := Tropic.Step.of_zero Mist.kit (Real.log qq7) false Real.log_one
                                have qq39 := Tropic.Lin.ofGood Mist.kit qq9 true qq8 false (Real.log qq7) (Tropic.Pack.spot (Nat.pow 17 6)) qq17 qq38
                                have qq43 := fun (qq41 : Tropic.Good Mist.kit true true qq30) => @Iff.mp (1 < qq2) _ (Tropic.Op.ltNot Mist.kit qq7 qq2) hq (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit qq2 qq7) qq41)
                                have qq44 := Mist.Rule.bridge_s qq2 qq7 false qq43 (Tropic.Step.pos_one Mist.kit)
                                have qq46 := fun (qq1 : (¬qq2⁻¹ ^ 2 < qq2⁻¹ :)) => have qq26 := (fun (qq24 : ¬Tropic.Op.le Mist.kit qq3 qq5) => qq1 (Iff.mpr (Tropic.Op.ltNot Mist.kit qq5 qq3) qq24) :); have qq27 := (@Iff.mp _
                                  (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq3 qq5)) (Tropic.Op.leSub Mist.kit qq3 qq5) (Classical.byContradiction qq26) :); have qq37 := (Tropic.Lin.ofGood _ _ true qq8 true _ _ qq15
                                  (Mist.Rule.bridge_lr qq3 qq5 false qq27 qq36) :); have qq40 := (Tropic.Lin.plus Mist.kit qq9 true qq8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) qq37 (Tropic.Pack.spot (Nat.pow 17 6)) qq39 :);
                                  (Tropic.Lin.finish Mist.kit qq9 true qq8 true (Tropic.Pack.spot (Nat.pow 17 5)) (@Tropic.spot_intro _ _ 5 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap
                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 0)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Lin.plus _ _ _ _ _ qq23 _ qq40) 0 (@Tropic.checked _ qq9 _ 17 rfl rfl) qq44 :)
                                exact Classical.byContradiction qq46)) this
    have bound i x : X.fee 1 L w (f i) x ≤ 1 := by
      have h : X.fee 1 L w (f i - t i) x ≤ 1 := (approx i x).trans (prec.trans hc').le
      have h' : X.fee 1 L w (t i) x ≤ 1 := fee i x
      rw [AV.fee, Pi.sub_apply] at h
      rw [AV.fee] at h' ⊢
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qqi1 _ _ _ _ _ qqi2 qqi3 _ _
       let qq2 := DFunLike.coe (World.v w) (f i x)
       let qq3 := AV.meter X 1 L w x
       let qq4 := Real.log qq2
       let qq5 := Real.log qq3
       let qq6 := Tropic.Op.add Mist.kit qq4 qq5
       let qq7 := Tropic.Op.mul Mist.kit qq2 qq3
       let qq8 := Real.log qq7
       let qq9 := Tropic.Op.sub Mist.kit qq6 qq8
       let qq10 := Tropic.Step.one Mist.kit
       let qq11 := Tropic.Op.sub Mist.kit qq8 (Real.log qq10)
       let qq12 := DFunLike.coe (World.v w) (t i x)
       let qq13 := Real.log qq12
       let qq14 := Tropic.Op.add Mist.kit qq13 qq5
       let qq15 := Tropic.Op.mul Mist.kit qq12 qq3
       let qq16 := Real.log qq15
       let qq17 := Tropic.Op.sub Mist.kit qq14 qq16
       let qq18 := DFunLike.coe (World.v w) (f i x - t i x)
       let qq19 := Real.log qq18
       let qq20 := Tropic.Op.add Mist.kit qq19 qq5
       let qq21 := Tropic.Op.mul Mist.kit qq18 qq3
       let qq22 := Real.log qq21
       let qq23 := Tropic.Op.sub Mist.kit qq20 qq22
       let qq24 := Tropic.Op.sub Mist.kit qq19 qq4
       let qq25 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => qq4) fun h => qq5) (Tropic.fork Mist.kit 2 (fun h => qq6) fun h =>
                                                 qq9)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => qq8) fun h => qq11) (Tropic.fork Mist.kit 6 (fun h => Real.log qq10) (Tropic.fork Mist.kit 7 (fun h => qq13) fun h => qq14))))
                                                 (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => qq17) fun h => qq16) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit qq16 (Real.log qq10))
         (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit qq4 qq13) fun h => qq19))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => qq20) fun h => qq23) (Tropic.fork Mist.kit 16 (fun h => qq22) (Tropic.fork Mist.kit 17
         (fun h => Tropic.Op.sub Mist.kit qq22 (Real.log qq10)) fun h => qq24)))) }
       have qq26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit qq25 3 qq9 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit qq25 4 qq8 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit qq25 2 qq6 27 rfl rfl) (Tropic.Op.subRow Mist.kit qq6 qq8)
       have qq27 := Tropic.spot_intro Mist.kit qq25 5 qq11 27 rfl rfl
       have qq28 := Tropic.spot_intro Mist.kit qq25 6 (Real.log qq10) 27 rfl rfl
       have qq29 := Tropic.Lin.radd _ _ _ _ qq27 _ _ qq28 _ _ (Tropic.spot_intro Mist.kit qq25 4 qq8 27 rfl rfl) (Tropic.Op.subRow Mist.kit qq8 (Real.log qq10))
       have qq30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq26) _ (Tropic.Lin.rzNeg _ _ _ qq29)
       have qq31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 27 rfl rfl) rfl) _ qq30
       have qq32 := Tropic.spot_intro Mist.kit qq25 9 qq17 27 rfl rfl
       have qq33 := Tropic.spot_intro Mist.kit qq25 10 qq16 27 rfl rfl
       have qq34 := Tropic.spot_intro Mist.kit qq25 8 qq14 27 rfl rfl
       have qq35 := Tropic.Lin.radd _ _ _ _ qq32 _ _ qq33 _ _ qq34 (Tropic.Op.subRow Mist.kit qq14 qq16)
       have qq36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq25 _ (@Tropic.Lin.radd _ qq25 qq13 _ (@Tropic.spot_intro _ qq25 7 qq13 27 rfl rfl) qq5 _ (@Tropic.spot_intro _ qq25 1 qq5 27 rfl rfl) qq14 _
         (@Tropic.spot_intro _ qq25 8 qq14 27 rfl rfl) rfl)) _ qq35
       have qq37 := Tropic.spot_intro Mist.kit qq25 11 (Tropic.Op.sub Mist.kit qq16 (Real.log qq10)) 27 rfl rfl
       have qq38 := Tropic.Lin.radd _ _ _ _ qq37 _ _ qq28 _ _ qq33 (Tropic.Op.subRow Mist.kit qq16 (Real.log qq10))
       have qq39 := Tropic.spot_intro Mist.kit qq25 7 qq13 27 rfl rfl
       have qq40 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ qq25 12 _ 27 rfl rfl) _ _ qq39 _ _ (Tropic.spot_intro Mist.kit qq25 0 qq4 27 rfl rfl) (Tropic.Op.subRow Mist.kit qq4 qq13)
       have qq41 := Tropic.Lin.rzPlus _ _ _ qq36 _ (Tropic.Lin.rzPlus _ _ _ qq38 _ qq40)
       have qq42 := Tropic.Lin.ofZero _ _ true qq11 _ (Tropic.Lin.rzPlus _ _ _ qq31 _ qq41)
       have qq49 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) qq3
       have qq51 := fun (qq48 : ¬Tropic.Good Mist.kit true false qq3) => @Iff.mp (0 < qq3) (¬Tropic.Good Mist.kit true true qq3) qq49 (@AV.meter_pos _ qqi2 qqi1 qqi3 1 L w x) (Tropic.Step.sign_cover _ _ qq48)
       have qq52 := Tropic.Step.prod_sign _ qq12 _ qq15 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction qq51)
       have qq54 := fun (qq47 : ¬Tropic.Good Mist.kit true false qq10) => Mist.Rule.bridge_np qq15 qq10 true (@Iff.mp _ _ (@Tropic.Op.leSub _ qq15 qq10) h') qq47 qq52
       have qq60 := fun (qq58 : Tropic.Good Mist.kit false false qq3) => @Iff.mp (0 < qq3) (¬Tropic.Good Mist.kit true true qq3) qq49 (@AV.meter_pos _ qqi2 qqi1 qqi3 1 L w x) (Tropic.Step.of_zero Mist.kit qq3 true qq58)
       have qq67 := Tropic.spot_intro Mist.kit qq25 15 qq23 27 rfl rfl
       have qq68 := Tropic.spot_intro Mist.kit qq25 16 qq22 27 rfl rfl
       have qq69 := Tropic.spot_intro Mist.kit qq25 14 qq20 27 rfl rfl
       have qq70 := Tropic.Lin.radd _ _ _ _ qq67 _ _ qq68 _ _ qq69 (Tropic.Op.subRow Mist.kit qq20 qq22)
       have qq71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq25 _ (@Tropic.Lin.radd _ qq25 qq19 _ (@Tropic.spot_intro _ qq25 13 qq19 27 rfl rfl) qq5 _ (@Tropic.spot_intro _ qq25 1 qq5 27 rfl rfl) qq20 _
         (@Tropic.spot_intro _ qq25 14 qq20 27 rfl rfl) rfl)) _ qq70
       have qq72 := Tropic.spot_intro Mist.kit qq25 17 (Tropic.Op.sub Mist.kit qq22 (Real.log qq10)) 27 rfl rfl
       have qq73 := Tropic.Lin.radd _ _ _ _ qq72 _ _ qq28 _ _ qq68 (Tropic.Op.subRow Mist.kit qq22 (Real.log qq10))
       have qq74 := Tropic.spot_intro Mist.kit qq25 18 qq24 27 rfl rfl
       have qq75 := Tropic.spot_intro Mist.kit qq25 13 qq19 27 rfl rfl
       have qq76 := Tropic.Lin.radd Mist.kit qq25 qq24 (Tropic.Pack.spot (Nat.pow 27 18)) qq74 qq4 (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.spot_intro Mist.kit qq25 0 qq4 27 rfl rfl) qq19 (Tropic.Pack.spot (Nat.pow 27 13)) qq75
         (Tropic.Op.subRow Mist.kit qq19 qq4)
       have qq77 := Tropic.Lin.rzNeg Mist.kit qq25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))) qq76
       have qq78 := Tropic.Lin.rzPlus _ _ _ qq71 _ (Tropic.Lin.rzPlus _ _ _ qq73 _ qq77)
       have qq79 := Tropic.Lin.ofZero _ _ true qq11 _ (Tropic.Lin.rzPlus _ _ _ qq31 _ qq78)
       have qq82 := @Mist.Ultra.sub _ _ _ (f i x) (t i x) (@World.instUltraComplexVFin q e)
       have qq94 := Tropic.Step.prod_sign _ qq18 _ qq21 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction qq51)
       have qq122 := fun (qq1 : ¬qq2 * qq3 ≤ 1) => have qq46 := (fun (qq44 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq7 qq10)) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ qq7 qq10) qq44) :); have qq57 := (fun
         (qq43 : Tropic.Good Mist.kit false false qq2) => have qq55 := (Tropic.Step.prod_sign _ _ _ qq7 rfl _ _ (Tropic.Step.of_zero Mist.kit qq2 true qq43) (Classical.byContradiction qq51) :); (Mist.Rule.bridge_pn qq7 qq10 false qq46
         (Classical.byContradiction qq54) qq55 :) :); have qq61 := (Tropic.Step.prod_nz Mist.kit qq2 qq3 qq7 rfl qq57 qq60 :); have qq62 := (Tropic.Step.of_zero Mist.kit qq9 false (Mist.Rule.log_mul _ _ _ rfl qq61) :);
         have qq63 := (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ (Tropic.spot_intro Mist.kit qq25 3 qq9 27 rfl rfl) qq62 :); have qq64 := (Tropic.Lin.plus _ _ _ _ _ qq42 (Tropic.Pack.spot (Nat.pow 27 3)) qq63 :);
         have qq80 := (Tropic.Lin.plus _ _ _ _ _ qq79 (Tropic.Pack.spot (Nat.pow 27 3)) qq63 :); have qq88 := (fun (qq85 : Tropic.Good Mist.kit true true qq2) => have qq86 := (Tropic.Step.prod_sign _ _ _ qq7 rfl _ _ qq85
         (Classical.byContradiction qq51) :); (Mist.Rule.bridge_pn qq7 qq10 false qq46 (Classical.byContradiction qq54) qq86 :) :); have qq103 := (Mist.Rule.bridge_s qq7 qq10 false qq46 (Tropic.Step.pos_one Mist.kit) :); have qq105 := (fun
         (qq66 : ¬DFunLike.coe (World.v w) (f i x) ≤ DFunLike.coe (World.v w) (t i x)) => have qq83 := (Tropic.Op.orElim _ _ (And.right (And.right qq82)) qq66 :); have qq84 := (@Iff.mp _ (Tropic.Good Mist.kit false false
         (Tropic.Op.sub Mist.kit qq18 qq2)) (Tropic.Op.eqSub Mist.kit qq18 qq2) qq83 :); have qq90 := (fun (qq81 : Tropic.Good Mist.kit false false qq18) => Mist.Rule.bridge_np qq18 qq2 false (Tropic.Step.of_zero _ _ false qq84) qq88
         (Tropic.Step.of_zero Mist.kit qq18 true qq81) :); have qq91 := (Tropic.Step.prod_nz Mist.kit qq18 qq3 qq21 rfl qq90 qq60 :); have qq92 := (Tropic.Step.of_zero Mist.kit qq23 true (Mist.Rule.log_mul _ _ _ rfl qq91) :);
         have qq96 := (fun (qq93 : Tropic.Good Mist.kit true true qq21) => Tropic.Step.prod_nz Mist.kit qq18 qq3 qq21 (@Eq.refl ℝ qq21) qq90 qq60 (Tropic.Step.sign_zero _ _ qq94 qq93) :); have qq97 := (Mist.Rule.bridge_lr qq21 qq10 false
         (@Iff.mp _ _ (@Tropic.Op.leSub _ qq21 qq10) h) qq96 :); have qq98 := (Tropic.Lin.ofGood _ _ true qq11 true _ _ qq72 qq97 :); have qq99 := (Tropic.Step.of_zero Mist.kit qq24 false (Mist.Rule.bridge_eq _ _ qq84) :);
         have qq100 := (Tropic.Lin.ofGood Mist.kit qq25 true qq11 false qq24 (Tropic.Pack.spot (Nat.pow 27 18)) qq74 qq99 :); have qq101 := (Tropic.Lin.plus Mist.kit qq25 true qq11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))) qq98
         (Tropic.Pack.spot (Nat.pow 27 18)) qq100 :); have qq102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ qq67 qq92) _ qq101 :);
         (Tropic.Lin.finish Mist.kit qq25 true qq11 true (Tropic.Pack.spot (Nat.pow 27 5)) qq27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
         (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 27 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 27 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))))) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18))
         (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))))))) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))) (Tropic.Pack.spot (Nat.pow 27 18))))) (Tropic.Lin.plus _ _ _ _ _ qq80 _ qq102) 0 (@Tropic.checked _ qq25 _ 27 rfl rfl) qq103 :) :); have qq106 := (@Iff.mp _
         (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq2 qq12)) (Tropic.Op.leSub Mist.kit qq2 qq12) (Classical.byContradiction qq105) :); have qq110 := (fun (qq65 : Tropic.Good Mist.kit false false qq12) =>
         have qq107 := (Mist.Rule.bridge_nn qq2 qq12 true qq106 (Tropic.Step.of_zero Mist.kit qq12 true qq65) :); have qq108 := (Tropic.Step.prod_sign Mist.kit qq2 qq3 qq7 (@Eq.refl ℝ qq7) true false qq107
         (Classical.byContradiction qq51) :); (Mist.Rule.bridge_pn qq7 qq10 false qq46 (Classical.byContradiction qq54) qq108 :) :); have qq111 := (Tropic.Step.prod_nz Mist.kit qq12 qq3 qq15 rfl qq110 qq60 :);
         have qq112 := (Tropic.Step.of_zero Mist.kit qq17 true (Mist.Rule.log_mul _ _ _ rfl qq111) :); have qq115 := (fun (qq113 : Tropic.Good Mist.kit true true qq15) => Tropic.Step.prod_nz Mist.kit qq12 qq3 qq15
         (@Eq.refl ℝ qq15) qq110 qq60 (Tropic.Step.sign_zero _ _ qq52 qq113) :); have qq116 := (Mist.Rule.bridge_lr qq15 qq10 false (@Iff.mp _ _ (@Tropic.Op.leSub _ qq15 qq10) h') qq115 :);
         have qq117 := (Tropic.Lin.ofGood _ _ true qq11 true _ _ qq37 qq116 :); have qq118 := (Tropic.Lin.ofGood _ _ true qq11 true _ _ (@Tropic.spot_intro _ qq25 12 _ 27 rfl rfl) (Mist.Rule.bridge_lr qq2 qq12 false qq106 qq88) :);
         have qq119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) qq117 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) qq118 :); have qq120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ qq32 qq112) _ qq119 :);
         (Tropic.Lin.finish Mist.kit qq25 true qq11 true (Tropic.Pack.spot (Nat.pow 27 5)) (@Tropic.spot_intro _ _ 5 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
            (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
            (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6)))
            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 1)))
            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))
            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
            (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))))) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 27 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))) (Tropic.Lin.plus _ _ _ _ _ qq64 _ qq120) 0
            (@Tropic.checked _ qq25 _ 27 rfl rfl) qq103 :)
       exact Classical.byContradiction qq122)
    let ρ i := w.v c ^ (n i : ℝ)⁻¹
    have scale i : ρ i ^ n i = w.v c := Real.rpow_inv_natCast_pow hc.le (hn i).ne'
    have R := PatchKit.patch disc (hs e) hj hn (fun i => (World.v_nat_unit e _).mpr (hu i))
      hc hc' (fun i => Real.rpow_pos_of_pos hc _) scale (Nat.mul_pos hm X.e_pos) hw hf ht
      jets bound prec (fun i _ _ => approx i _)

    obtain ⟨x, hroot, hclose⟩ := Set.nonempty_of_ncard_ne_zero
      (R.count.trans_ne (Finset.prod_ne_zero_iff.mpr (fun i _ => (hn i).ne')))
    refine ⟨x, hroot, fun H _ hle hx => (Nat.mul_le_mul_right _ lower).trans
      (high_degree hp hle hx cop w c hc hc' gap ?_)⟩
    intro i
    simpa only [sub_zero] using
      (congrArg (· ^ n i) (R.radius hroot hclose i)).trans (scale i)

end SAV.Inner
