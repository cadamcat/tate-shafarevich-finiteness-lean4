-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.MX.Draw
public import OAI.NumberTheory.ShaAV.Metric.Height

/-!
# Basic facts for assembling the transfer results

Compare `ShaFiniteness.Jets.Complete`, e.g. the idle switch proof.
-/

public section
noncomputable section

namespace SAV.MX

open OAI.NumberTheory.ShaFiniteness Filter

variable {X : AV} [X.Algebraic] (A : DynData X)

namespace DynData
variable [MetricKit] [X.Standard]

lemma height_tor (t : A.u.Γ) : X.height (A.tor t) = 0 :=
  X.height_of_nsmul_eq_zero A.u.D_pos (A.rat _ (A.tor_mem t)).alg (A.tor_killed t)

/-- Idle switch (all branch points at zero). -/
lemma idle [ArchTorusKit] (M : Type) : ∃ S : SwitchV A.arena M, S.z = 0 := by
  refine ⟨⟨0, fun _ _ => by simp, 0, fun _ _ _ => rfl, ?_, ?_⟩, rfl⟩
  · refine ⟨fun _ _ => A.zero_mem, fun i _ => ?_,
      fun _ _ _ _ _ => .inl (fun _ _ => rfl)⟩
    change X.height 0 ≤ _
    rw [X.height_zero]
    (set_option backward.isDefEq.respectTransparency false in
     have q3 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X A.u) 22
     have q4 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r A.u.base)) (Nat.cast (OfNat.ofNat (nat_lit 22)))) _ q3 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 21)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 21))
     have q5 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0) q4
     have q7 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN (Nat.cast (Param.r A.u.base)) 11
     have q9 := fun (q2 : (¬0 ≤ ParamV.X A.u ^ 22 :)) => have q6 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q5 q2 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q6) q7 :)
     have q10 := @id (0 ≤ ParamV.allowance A.u none) (Classical.byContradiction q9)
     have q12 := fun (q1 : i = none) => @Eq.ndrec (ParamV.Index A.u) none (fun i => 0 ≤ ParamV.allowance A.u i) q10 i (Eq.symm q1)
     let q16 := ParamV.P A.u
     have q17 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv 1 (q16 ^ 100000000 :)
     have q18 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q16 100000000
     have q19 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q18 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q16 q16 _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q16) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99999999)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q16 99999999))
     have q20 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q19
     have q21 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q20
     have q22 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' ((q16 ^ 100000000)⁻¹ :)
     have q23 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q21 q22
     have q24 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q17 q23
     have q25 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0) q24
     have q28 := OAI.NumberTheory.HeckeWeil.Money.DB.invSame (q16 ^ 100000000 :)
     have q29 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q16 50000000
     have q30 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn q28 q29
     have q32 := fun (q15 : (¬0 ≤ 1 / q16 ^ 100000000 :)) => have q26 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q25 q15 :); have q27 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q26 :);
       (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q27 q30 :)
     have q35 := fun (q13 : Fin (ParamV.cap A.u)) (q14 : i = some q13) => have q33 := (@id (0 ≤ ParamV.allowance A.u (some q13)) (Classical.byContradiction q32) :);
       (@Eq.ndrec (ParamV.Index A.u) (some q13) (fun i => 0 ≤ ParamV.allowance A.u i) q33 i (Eq.symm q14) :)
     exact @Option.casesOn (Fin (ParamV.cap A.u)) (fun t => i = t → 0 ≤ ParamV.allowance A.u i) i q12 q35 rfl)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _ qi2
     have q3 := @num X A
     have q4 := @gal X A
     have q15 := @ArenaV.Light._proof_7 _ q3
     have q18 := Eq.trans (@congrArg _ Prop _ _ Not (@eq_self X.pts 0)) not_true_eq_false
     have q22 := @instNonemptyOfInhabited (Gal(↥A.K/ℚ)) AlgEquiv.instInhabited
     have q27 := @instNonemptyOfInhabited (ParamV.Index A.u) instInhabitedOption
     have q29 := @IntermediateField.charZero _ ℂ _ Complex.instField DivisionRing.toRatAlgebra A.K Rat.instCharZero
     have q30 := @ArenaV.Light._proof_8 _ q3
     let q38 := ParamV.P A.u
     have q40 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q38 Param.A
     have q41 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q38
     have q42 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1999
     have q43 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q41 q42
     have q44 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q38 1999
     have q45 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q43 q44
     have q46 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q38 (Nat.cast (OfNat.ofNat (nat_lit 2000)))) _ q40 q45
     have q47 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0) q46
     have q50 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q38 1000
     have q52 := fun (q39 : (¬0 ≤ q38 ^ Param.A :)) => have q48 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q47 q39 :); have q49 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q48 :);
       (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q49 q50 :)
     exact fun (q1 : Finset Nat.Primes) (q2 : ∀ q ∈ q1, ArenaV.Hot (arena A) q) => have q35 := (fun (q5 : Nat.Primes) (q6 : q5 ∈ q1) => have q9 := (OAI.NumberTheory.RankCircuits.primeFact q5 :); have q10 := (ArenaV.Light._proof_2 q5 :);
       have q11 := (ArenaV.Light._proof_3 q5 :); have q12 := (ArenaV.Light._proof_4 q5 :); have q13 := (ArenaV.Light._proof_6 q5 :); have q32 := (fun (q7 : OAI.NumberTheory.RankCircuits.FinEmb (↥A.K) q5) (q8 : q7 ∈ Finset.univ) =>
       have q26 := (fun (q14 : ParamV.Index A.u) => have q24 := (fun (q16 : Gal(↥A.K/ℚ)) => have q21 := (fun (q17 : Gal(↥A.K/ℚ)) => have q19 := (@congrArg _ Prop _ _ (And (OAI.NumberTheory.RankCircuits.IsInertia q7 (q16 * q17⁻¹))) q18 :);
       have q20 := (and_false (OAI.NumberTheory.RankCircuits.IsInertia q7 (q16 * q17⁻¹)) :); (Eq.trans q19 q20 :) :); (Eq.trans (@congrArg _ Prop _ _ Exists (funext q21)) (propext (@exists_const False _ q22)) :) :); (Eq.trans
       (@congrArg _ Prop _ _ Exists (funext q24)) (propext (@exists_const False _ q22)) :) :); have q28 := (Eq.trans (@congrArg _ Prop _ _ Exists (funext q26)) (propext (@exists_const False _ q27)) :); (@ite_cond_eq_false ℝ _
       (@Fintype.decidableExistsFintype (ParamV.Index A.u) (fun (i : ParamV.Index A.u) => @Exists (Gal(↥A.K/ℚ)) (fun (σ : Gal(↥A.K/ℚ)) => @Exists (Gal(↥A.K/ℚ)) (fun (τ : Gal(↥A.K/ℚ)) => @And (OAI.NumberTheory.RankCircuits.IsInertia q7
       (σ * τ⁻¹)) (@Ne ((arena A).Zone) (@OfNat.ofNat (ParamV.Index A.u → Gal(↥A.K/ℚ) → (arena A).Zone) (nat_lit 0) _ i σ) (@OfNat.ofNat (ParamV.Index A.u → Gal(↥A.K/ℚ) → (arena A).Zone) (nat_lit 0) _ i τ))))) (fun (a : ParamV.Index A.u) =>
       @Fintype.decidableExistsFintype (Gal(↥A.K/ℚ)) (fun (σ : Gal(↥A.K/ℚ)) => @Exists (Gal(↥A.K/ℚ)) (fun (τ : Gal(↥A.K/ℚ)) => @And (OAI.NumberTheory.RankCircuits.IsInertia q7 (σ * τ⁻¹)) (@Ne ((arena A).Zone) (@OfNat.ofNat
       (ParamV.Index A.u → Gal(↥A.K/ℚ) → (arena A).Zone) (nat_lit 0) _ a σ) (@OfNat.ofNat (ParamV.Index A.u → Gal(↥A.K/ℚ) → (arena A).Zone) (nat_lit 0) _ a τ)))) (fun (x30 : Gal(↥A.K/ℚ)) => @Fintype.decidableExistsFintype (Gal(↥A.K/ℚ)) (fun
       (τ : Gal(↥A.K/ℚ)) => @And (OAI.NumberTheory.RankCircuits.IsInertia q7 (x30 * τ⁻¹)) (@Ne ((arena A).Zone) (@OfNat.ofNat (ParamV.Index A.u → Gal(↥A.K/ℚ) → (arena A).Zone) (nat_lit 0) _ a x30) (@OfNat.ofNat
       (ParamV.Index A.u → Gal(↥A.K/ℚ) → (arena A).Zone) (nat_lit 0) _ a τ))) (fun (x31 : Gal(↥A.K/ℚ)) => @instDecidableAnd (OAI.NumberTheory.RankCircuits.IsInertia q7 (x30 * x31⁻¹)) (@Ne ((arena A).Zone) (@OfNat.ofNat
       (ParamV.Index A.u → Gal(↥A.K/ℚ) → (arena A).Zone) (nat_lit 0) _ a x30) (@OfNat.ofNat (ParamV.Index A.u → Gal(↥A.K/ℚ) → (arena A).Zone) (nat_lit 0) _ a x31)) (Classical.propDecidable (OAI.NumberTheory.RankCircuits.IsInertia q7
       (x30 * x31⁻¹))) (@instDecidableNot (@Eq ((arena A).Zone) (@OfNat.ofNat (ParamV.Index A.u → Gal(↥A.K/ℚ) → (arena A).Zone) (nat_lit 0) _ a x30) (@OfNat.ofNat (ParamV.Index A.u → Gal(↥A.K/ℚ) → (arena A).Zone) (nat_lit 0) _ a x31))
       (@Classical.propDecidable (@Eq ((arena A).Zone) (@OfNat.ofNat (ParamV.Index A.u → Gal(↥A.K/ℚ) → (arena A).Zone) (nat_lit 0) _ a x30) (@OfNat.ofNat (ParamV.Index A.u → Gal(↥A.K/ℚ) → (arena A).Zone)
       (nat_lit 0) _ a x31))))) _) _) _) 1 0 q28 :) :); have q33 := (Eq.trans (Finset.expect_congr rfl q32) (@Finset.expect_const_zero _ ℝ _ _ _) :); have q34 := (@congrArg _ ℝ _ _ (HMul.hMul (OAI.NumberTheory.RankCircuits.diffLog
       (↥A.K) q5)) q33 :); (Eq.trans q34 (@mul_zero ℝ _ _) :) :); have q36 := (@Finset.sum_const_zero Nat.Primes ℝ q1 Real.instAddCommMonoid :); have q37 := (@congrArg _ (ℝ → Prop) _ _ LE.le (Eq.trans (Finset.sum_congr rfl q35) q36) :);
       (Eq.mpr (id (congrFun' q37 (q38 ^ Param.A :))) (Classical.byContradiction q52) :))

omit [MetricKit] [X.Algebraic] [X.Standard] in
lemma level_dyadic (d : ℕ) (hd : d ∣ A.u.D) : ∃ l : ℕ, d = 2^l := by
  rw [A.u.D_dyadic] at hd
  obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨l, hl⟩

end DynData

variable [NNData] [ArchTorusKit] {A} {l : ℕ} (W : Draw A l)

namespace Draw

lemma good_degree : ∀ᶠ j in atTop, 4^l * W.m ≤ W.m + W.n j := by
  filter_upwards [W.good, (A.tendsto_J l).eventually (eventually_ge_atTop (4^l * W.m))]
    with _ hg hd
  exact hg.degree.symm ▸ hd

variable [NNTheory] [PathKit]

lemma cc_eval (j : ℕ) (z : X) (p : A.Path) (x y : A.Slot l j) :
    PowerSeries.constantCoeff ((W.pack j).eval z p x y) = (W.pack j).center z x y :=
  constantCoeff_pathEval _ _ _ _ _ _ _ _ _ _ _ p.2.1

lemma eval_still (j : ℕ) (z : X) (x y : A.Slot l j) :
    (W.pack j).eval z A.still x y = PowerSeries.C ((W.pack j).center z x y) :=
  pathEval_zero ..

variable [X.Standard]

/-- At full level, a torsion shift is a permutation. -/
lemma perm (hl : 2^l = A.u.D) :
    ∀ᶠ j in atTop, ∀ t x y, (W.pack j).center (A.tor t) x y ≠ 0 →
      y.1.val = x.1.val + (A.arena.iso t).val := by
  filter_upwards [W.identity] with j h t x y
  obtain ⟨g, hg⟩ := A.point_surjective l (A.tor t) (hl.symm ▸ A.tor_killed t)
  let r : A.Slot l j := (x.1 + g, x.2)
  have hr : A.point l r.1 = A.point l x.1 + A.tor t :=
    (map_add ..).trans (congrArg _ hg)
  have eq : (W.pack j).center (A.tor t) x y = (W.pack j).center 0 r y := by
    rw [W.center_eq, W.center_eq, staticEval_apply, staticEval_apply, add_zero, hr]
  rw [eq, h, Matrix.one_apply]
  split
  next h =>
    rw [← h, ← A.torus_point r.1, hr, map_add, A.torus_point, A.torus_tor]
    exact fun _ => rfl
  next => exact fun h => (h rfl).elim

end Draw

end SAV.MX
