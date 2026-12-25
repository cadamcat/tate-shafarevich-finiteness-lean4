-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Analytic.Scan

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.GScan

open Real NumberField Filter

variable {F : Type} [Field F] {I L : Type} [Fintype I] [Fintype L]
variable {A U : Type}

theorem cert (s : I → Scan) (σ : Arch F) (d : ℝ)
    (z : I × L → A → 𝓞 F) (u : A → U) (c : I → L → U → ℂ)
    (hr : ∀ i x, RMS (fun l ↦ σ (z (i,l) x) - c i l (u x))
      (exp (s i).w + exp ((s i).w - (s i).g)))
    (hz : ∀ i l x, ‖σ (z (i,l) x) - c i l (u x)‖ ≤ 2 * exp ((s i).w + (s i).g))
    (hc : ∀ i l x, ‖c i l (u x)‖ ≤ exp ((s i).w + d * (s i).b.a - 3*(s i).g)) :
    ∃ C : Config.Cert (fun P ↦ (s P.1).b) z u σ d,
      C.bound ≤ Fintype.card L * ∑ i, (s i).fee := by
  obtain ⟨reach, hre⟩ := Finite.exists_le (fun i ↦ 3 * (s i).g)
  refine ⟨{
    reach := reach
    theta := ∑ i, Fintype.card L * (s i).theta
    g := fun P ↦ (s P.1).lhs
    h := fun P ↦ (s P.1).rhs
    gauge_g := fun P ↦ (s P.1).gauge_lhs
    gauge_h := fun P ↦ (s P.1).gauge_rhs
    factor := ?_ }, ?_⟩
  · intro M ε _ hε
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (0:ℝ) < t := by exact_mod_cast ht
    let y (P : I × L) (x : A) := σ (z P x) - c P.1 P.2 (u x)
    refine ⟨fun P x ↦ (s P.1).Core t (y P x),
      fun P b ↦ (s P.1).Left t (c P.1 P.2 b),
      fun P x ↦ (s P.1).Right t (y P x),
      fun P x j k ↦ (s P.1).factor_scan _ _ _ _,
      ?_, fun P x _ _ hp _ ↦ (s P.1).factor_left ht' hε (hc _ _ x) hp,
      fun P x _ _ hq _ ↦ (s P.1).factor_right ht' hε (hre _) (hz _ _ x) hq⟩
    intro x p q _ _
    rw [norm_prod, Fintype.prod_prod_type]
    refine (Finset.prod_le_prod (fun _ _ ↦ Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _))
      (fun i _ ↦ (s i).factor_core ht' (hr i x) (fun l ↦ hz i l x)
        (fun l ↦ p (i,l)) (fun l ↦ q (i,l)))).trans ?_
    rw [← exp_sum, ← Finset.mul_sum, exp_le_exp]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 _ _ _
     let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have qq3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
     have qq4 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
     have qq5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 ε) qq3 qq4
     have qq6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq5 hε
     have qq7 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t) 1 Cash.Proof.eps))
     have qq8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast t)) qq3 qq7
     have qq9 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq8 ht'
     have qq10 := @Cash.Proof.epsR ℝ qq2 (Cash.Proof.pre ε 1 Cash.Proof.eps)
     have qq11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (Nat.cast t) _ _ _ 1 qq10) rfl
     have qq12 := @Cash.Proof.normAtom ℝ qq2 (∑ i, Nat.cast (Fintype.card L) * Scan.theta (s i))
     have qq13 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre (∑ i, Nat.cast (Fintype.card L) * Scan.theta (s i)) 1 Cash.Proof.eps)
     have qq14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast t) _ _ _ 1 qq13) (@Eq.refl Bool true)
     have qq15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast t)) qq12 qq14
     have qq16 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre ε 1 Cash.Proof.eps)
     have qq17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast t) _ _ _ 1 qq16) rfl
     have qq18 := Cash.Proof.mulR _ _ _ _ _ _ qq17 qq14 (@Cash.Proof.ajs ℝ _ _ _)
     have qq19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast t)) (@Cash.Proof.normAdd ℝ _ _ ε _ _ _ qq12 (@Cash.Proof.normAtom ℝ qq2 ε) (@Cash.Proof.ajs ℝ _ _ _)) qq18
     have qq20 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Nat.cast t) 1 (Cash.Proof.pre ε 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq21 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Nat.cast t) 1 (Cash.Proof.pre (∑ i, Nat.cast (Fintype.card L) * Scan.theta (s i)) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq22 := Cash.Proof.both _ _ _ _ _ _ _ qq21 qq20 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
     have qq23 := Cash.Proof.normSub _ _ _ _ _ qq15 (Cash.Proof.normNeg _ _ _ qq19 qq22) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ qq21 (@Cash.Proof.azl ℝ _ _))
     have qq26 := fun (qq1 : ¬Nat.cast t * ∑ i, Nat.cast (Fintype.card L) * Scan.theta (s i) ≤ Nat.cast t * (∑ i, Nat.cast (Fintype.card L) * Scan.theta (s i) + ε)) => have qq24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq23
       (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq25 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq6 qq9 qq11) qq24 qq20 :); (Cash.Proof.hfalse qq25 :)
     exact Classical.byContradiction qq26)
  · simp only [Config.Cert.bound, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (s i).bound (Nat.cast_nonneg _)

open DeskTheory DeskTheory.Coupon

variable [NumberField F] {K : Type} [Field K] [NumberField K]

lemma wt_base (ι : K →+* F) (f : Arch K → ℝ) :
    wt F * ∑ σ : Arch F, f (σ.comp ι) = wt K * ∑ σ, f σ := by
  classical
  let := ι.toAlgebra
  rw [← Fintype.sum_fiberwise (fun σ : Arch F ↦ σ.comp ι), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let := σ.toAlgebra
  let e : { τ : Arch F // τ.comp ι = σ } ≃ (F →ₐ[K] ℂ) :=
    { toFun := fun τ ↦ ⟨τ.val, RingHom.ext_iff.mp τ.property⟩
      invFun := fun τ ↦ ⟨τ.toRingHom, RingHom.ext (fun x ↦ τ.commutes x)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Finset.sum_congr rfl (g := fun _ ↦ f σ) (fun τ _ ↦ congrArg f τ.property),
    Finset.sum_const, Finset.card_univ, Fintype.card_congr e, AlgHom.card, nsmul_eq_mul,
    wt, wt, ← Module.finrank_mul_finrank ℚ K F, Nat.cast_mul]
  have : 0 < (Module.finrank K F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  field_simp

variable (ι : K →+* F)
variable {s : I → Finset (L → 𝓞 K)} {M : Type}

def port (z : I → L → M → 𝓞 K) (p : I × L) (x : Symbols s M) :=
  RingOfIntegers.mapRingHom ι (reading z p.1 p.2 x)

variable {ι} {b : I → Band} {w : I → ℝ} {g : I → Arch K → ℝ} {z : I → L → M → 𝓞 K}

omit [NumberField F] in
lemma cert_port (hs : ∀ i, HR.Alphabet (w i) (g i) (s i))
    (hg : ∀ i σ, 10 ≤ g i σ) (hsym : ∀ i σ, g i (star σ) = g i σ)
    (τ : Arch F) (d : ℝ) (q : M → U)
    (hf : ∀ i l, Forecast (b i) (w i) (g i (τ.comp ι)) (fun m ↦ τ.comp ι (z i l m)) d q) :
    ∃ C : Config.Cert (fun p ↦ b p.1) (port (s := s) ι z) (fun a ↦ q a.1) τ d,
      C.bound ≤ Fintype.card L *
        ∑ i, ((b i).feeG (w i) + 100 / (b i).a * exp (-g i (τ.comp ι))) := by
  let σ := τ.comp ι
  unfold Forecast at hf
  choose c hc using hf
  have h (i l) (x : Symbols s M) :
      ‖τ (port ι z (i,l) x) - c i l (q x.1) - σ ((x.2 i).val l)‖ ≤ exp (w i - g i σ) := by
    change ‖σ (↑(z i l x.1) + ↑((x.2 i).val l)) - _ - _‖ ≤ _
    rw [map_add, sub_right_comm, add_sub_cancel_right]
    exact (hc i l x.1).1
  refine cert (fun i ↦ ⟨b i, w i, g i σ, hg i σ⟩) τ d _ _ c
    (fun i x ↦ ((hs i).rms_norm (x.2 i).property σ).close (exp_pos _).le (fun l ↦ h i l x))
    ?_ (fun i l x ↦ (hc i l x.1).2)
  intro i l x
  change _ ≤ 2 * exp (w i + g i σ)
  rw [two_mul]
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add ((h i l x).trans (exp_le_exp.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qqi1 _ _ qqi2 _
                                                      let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                      have qq3 := @Cash.Proof.normAtom ℝ qq2 (g i (RingHom.comp τ ι))
                                                      have qq4 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                      have qq5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq2 10) qq4
                                                      have qq6 := Cash.Proof.normSub _ _ _ _ _ qq3 qq5 (@Cash.Proof.ajs ℝ _ _ _)
                                                      have qq7 := @Cash.Proof.certify _ qq2 Cash.Proof.Kind.ge _ _ _ qq6 (hg i σ)
                                                      have qq8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 Cash.Proof.eps) rfl
                                                      have qq9 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq2 (⟨10, 0, 0⟩) rfl) qq8
                                                      have qq10 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (g i (RingHom.comp τ ι)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq11 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (w i) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (g i
                                                        (RingHom.comp τ ι)) 1 Cash.Proof.eps))
                                                      have qq12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (w i)) (Cash.Proof.normNeg _ _ _ qq3 qq10) qq11
                                                      have qq13 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (w i)) qq3 (@Cash.Proof.ajs ℝ _ _ _)
                                                      have qq14 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (w i) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq15 := Cash.Proof.both _ _ _ _ _ _ _ qq10 qq14 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                                      have qq16 := @Cash.Proof.aLeaf ℝ qq2 (Cash.Proof.pre (g i (RingHom.comp τ ι)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                      have qq17 := Cash.Proof.both _ _ _ _ _ _ _ qq16 qq14 (@Cash.Proof.azr ℝ _ _)
                                                      have qq18 := Cash.Proof.normSub _ _ _ _ _ qq12 (Cash.Proof.normNeg _ _ _ qq13 qq15) qq17
                                                      have qq20 := @Cash.Proof.epsR ℝ qq2 (Cash.Proof.pre (g i (RingHom.comp τ ι)) 1 Cash.Proof.eps)
                                                      have qq21 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) qq20 rfl
                                                      have qq25 := fun (qq1 : ¬w i - g i σ ≤ w i + g i σ) => have qq19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq18 (Cash.Proof.negLE _ _ _ qq1) :);
                                                        have qq22 := (Cash.Proof.hmul _ _ _ _ _ qq19 (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 1⟩) rfl) qq21 :); have qq23 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq9 qq22
                                                        (@Cash.Proof.aj ℝ _ _ _) :); have qq24 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq7 qq23 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) qq10
                                                        (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)) :); (Cash.Proof.hfalse qq24 :)
                                                      exact Classical.byContradiction qq25))))
      ((hs i).bound_norm (x.2 i).property σ (hsym i σ) l))

omit [NumberField K] [Fintype L] in
lemma e_symbols [Nonempty M] [Finite M] (hs : ∀ i, (s i).Nonempty) :
    log (Nat.card (Symbols s M)) = log (Nat.card M) + ∑ i, log (s i).card := by
  unfold Symbols
  rw [Nat.card_prod, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.cast_mul, Nat.cast_prod]
  have hp (i) : 0 < ((s i).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hs i))
  rw [log_mul (Nat.cast_pos.mpr Nat.card_pos).ne'
    (Finset.prod_pos (fun i _ ↦ hp i)).ne', log_prod (fun i _ ↦ (hp i).ne')]

lemma range_fst {A B : Type} [Nonempty B] (f : A → U) :
    Config.rangeLog (fun x : A × B ↦ f x.1) = Config.rangeLog f := by
  rw [Config.rangeLog, Config.rangeLog]
  have : Set.range (fun x : A × B ↦ f x.1) = Set.range f := by ext; simp
  rw [this]

variable [Nonempty M] [Finite M] {S : Scene} {P : Setup F S}

lemma ok {x : Desk P (Symbols s M)} (hx : Marker x (fun p ↦ b p.1) (port ι z))
    (hs : ∀ i, HR.Alphabet (w i) (g i) (s i))
    (hg : ∀ i σ, 10 ≤ g i σ) (hsym : ∀ i σ, g i (star σ) = g i σ) :
    DeskOK ι b w g z x := by
  refine ⟨fun i l ↦ hx.tag (i,l), ?_, ?_⟩
  · rw [hx.e, e_symbols (fun i ↦ (hs i).nonempty), Fintype.sum_prod_type]
    simp [Finset.sum_sub_distrib, add_sub_assoc]
  intro d hd U q hf
  choose C hC using (fun τ ↦ cert_port hs hg hsym τ d (q (τ.comp ι))
    (fun i l ↦ hf i l (τ.comp ι)))
  refine (hx.liquid (fun τ a ↦ q (τ.comp ι) a.1) (fun _ ↦ d) (fun _ ↦ hd) C).trans ?_
  have ne (i) : Nonempty ↥(s i) := (hs i).nonempty.to_subtype
  simp_rw [range_fst]
  let cost (σ : Arch K) := ∑ i, ((b i).feeG (w i) + 100 / (b i).a * exp (-g i σ))
  refine le_trans (b := wt K * ∑ σ, (d * Config.rangeLog (q σ) + Fintype.card L * cost σ))
    ?_ (le_of_eq ?_)
  · rw [← wt_base ι]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ ↦ ?_)
      (by unfold wt; positivity)
    exact add_le_add le_rfl (hC τ)
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add,
      ← mul_assoc, mul_left_comm (wt K)]
    unfold cost
    congr 2
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Embeddings.card, nsmul_eq_mul, ← Finset.mul_sum]
    have h : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 _ _ _
     have qq2 := @to_charZero _ _ qqi2
     let qq3 := Band.feeG (b i) (w i)
     have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
     let qq5 := 100 / (b i).a
     let qq6 := ∑ i_1, rexp (-g i i_1)
     let qq7 := wt K * (Nat.cast (Module.finrank ℚ K) * qq3 + qq5 * qq6)
     let qq8 := wt K * ∑ σ, rexp (-g i σ)
     let qq9 := qq3 + qq5 * qq8
     let qq11 : ℝ := Nat.cast (Module.finrank ℚ K)
     let qq12 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let qq13 := Cash.Proof.pre qq11 1 Cash.Proof.eps
     have qq14 := @Cash.Proof.cLeaf ℝ qq12 qq13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq12 qq11) qq14
     let qq16 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq13
     have qq17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq12) qq15 (@Cash.Proof.azl ℝ qq12 qq16)
     have qq19 := fun (qq10 : qq11 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq17 qq10
     let qq21 := qq11⁻¹
     have qq22 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ qq12 qq11) (@Cash.Proof.normAtom ℝ qq12 qq11) (@Cash.Proof.normAtom ℝ qq12 qq21)
     have qq23 := @Cash.Proof.epsL ℝ qq12 (Cash.Proof.pre qq21 1 Cash.Proof.eps)
     have qq24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq11 _ _ _ 1 qq23) (@Eq.refl Bool true)
     have qq25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq12 qq11) qq22 qq24
     have qq26 := @Cash.Proof.cLeaf ℝ qq12 (Cash.Proof.pre qq11 1 (Cash.Proof.pre qq21 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq12) (Cash.Proof.normNeg _ _ _ qq25 qq26) (@Cash.Proof.aj ℝ _ _ _)
     have qq29 := fun (qq20 : qq11 * qq11⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq27 qq20
     have qq30 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq12 qq11))
     have qq32 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq11 _ _ _ _ (@Cash.Proof.normAtom ℝ qq12 qq11) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq12) (@Cash.Proof.azl ℝ _ _))
       (@Cash.Proof.azr ℝ _ _)) h
     have qq33 := @Cash.Proof.cLeaf ℝ qq12 qq13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq35 := fun (qq31 : Cash.Proof.Holds Cash.Proof.Kind.eq qq16) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq31 qq32 qq33)
     have qq36 := Or.resolve_left (Or.imp qq19 qq29 (And.right (And.right qq30))) qq35
     let qq37 := Cash.Proof.pre qq3 1 Cash.Proof.eps
     have qq38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq12 qq37) rfl
     have qq39 := Cash.Proof.preL qq21 _ _ _ 1 (@Cash.Proof.epsL ℝ qq12 qq37)
     have qq40 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL qq11 _ _ _ 1 qq39) (@Eq.refl Bool true)
     let qq41 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq37
     let qq42 := Cash.Proof.pre qq11 1 (Cash.Proof.pre qq21 1 qq37)
     let qq43 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq42
     have qq44 := Cash.Proof.mulL _ _ _ _ _ _ qq38 qq40 (@Cash.Proof.aj ℝ qq12 qq41 qq43)
     let qq46 := Cash.Proof.pre (b i).a⁻¹ 1 Cash.Proof.eps
     have qq47 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ qq12 qq46) rfl
     have qq48 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq12 100) (@Cash.Proof.normAtom ℝ qq12 ((b i).a⁻¹)) qq47
     have qq49 := Eq.trans (@Cash.Rules.div_rule ℝ qq12 100 ((b i).a)) qq48
     let qq50 := Cash.Proof.pre qq6 1 Cash.Proof.eps
     have qq51 := Cash.Proof.preL qq21 _ _ _ 1 (@Cash.Proof.epsL ℝ qq12 qq50)
     have qq52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq51 (@Eq.refl Bool true)
     have qq53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq12 qq21) (@Cash.Proof.normAtom ℝ qq12 qq6) qq52
     have qq54 := Cash.Proof.preL ((b i).a⁻¹) _ _ _ 1 (@Cash.Proof.epsL ℝ qq12 qq50)
     let qq55 := Cash.Proof.pre (b i).a⁻¹ 1 qq50
     have qq56 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.preR ℝ _ qq21 qq46 qq50 qq55 1 qq54) (@Eq.refl Bool true)
     have qq57 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq12 qq3) (Cash.Proof.normMul _ qq8 _ _ _ qq49 qq53 qq56) (@Cash.Proof.aj ℝ _ qq41 _)
     have qq58 := Cash.Proof.preL qq11 _ _ _ 1 (@Cash.Proof.epsL ℝ qq12 qq37)
     have qq59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq58 rfl
     have qq60 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq12 qq11) (@Cash.Proof.normAtom ℝ qq12 qq3) qq59
     have qq61 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) qq54 rfl
     let qq62 := Cash.Proof.leaf ⟨100, 0, 0⟩ qq55
     have qq63 := @Cash.Proof.normMul ℝ _ qq5 qq6 (Cash.Proof.leaf ⟨100, 0, 0⟩ qq46) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq50) qq62 qq49 (@Cash.Proof.normAtom ℝ qq12 qq6) qq61
     have qq64 := @Cash.Proof.ajs ℝ qq12 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq11 1 qq37)) qq62
     have qq65 := @Cash.Proof.preL ℝ _ qq21 Cash.Proof.eps qq55 qq55 1 (@Cash.Proof.epsL ℝ qq12 qq55)
     have qq66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) qq65 (@Eq.refl Bool true)
     have qq67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ qq11 _ qq37 _ 1 qq39) rfl
     let qq68 := Cash.Proof.pre qq21 1 qq55
     let qq69 := Cash.Proof.leaf ⟨100, 0, 0⟩ qq68
     let qq70 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq42
     have qq71 := Cash.Proof.mulR _ _ _ _ _ _ qq66 qq67 (@Cash.Proof.ajs ℝ qq12 qq69 qq70)
     have qq72 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq12 qq21) (Cash.Proof.normAdd _ _ _ _ _ qq60 qq63 qq64) qq71
     have qq73 := @Cash.Proof.cLeaf ℝ qq12 qq42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq74 := @Cash.Proof.cLeaf ℝ qq12 qq68 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
     let qq75 := Cash.Proof.leaf ⟨0, 100, 0⟩ qq68
     have qq76 := @Cash.Proof.both ℝ _ qq70 qq69 qq43 qq75 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq73 qq74 (@Cash.Proof.azl ℝ qq12 Cash.Proof.z)
     have qq77 := Cash.Proof.normSub _ _ _ _ _ qq57 (Cash.Proof.normNeg qq7 _ _ qq72 qq76) (@Cash.Proof.left1 ℝ _ qq41 qq69 _ qq43 _ (@Cash.Proof.right1 ℝ _ qq43 qq75 qq69 _ qq43 qq74 (@Cash.Proof.azr ℝ _ qq43))
       (@Cash.Proof.aj ℝ qq12 qq41 qq43))
     have qq78 := fun (qq45 : Cash.Proof.cmp Cash.Proof.Kind.gt qq7 qq9) => Cash.Proof.certify _ _ _ _ qq77 qq45
     have qq80 := @Cash.Proof.cLeaf ℝ qq12 qq37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq81 := Cash.Proof.both _ _ _ _ _ _ _ qq80 qq74 (@Cash.Proof.azl ℝ qq12 Cash.Proof.z)
     have qq82 := @Cash.Proof.left1 ℝ _ qq70 qq69 qq75 Cash.Proof.z qq70 qq74 (@Cash.Proof.azr ℝ qq12 qq70)
     let qq83 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq37
     have qq84 := Cash.Proof.right1 _ _ _ _ _ qq82 (@Cash.Proof.aj ℝ qq12 qq83 qq70)
     have qq85 := Cash.Proof.normSub qq7 _ _ _ _ qq72 (Cash.Proof.normNeg _ _ _ qq57 qq81) qq84
     have qq86 := fun (qq79 : Cash.Proof.cmp Cash.Proof.Kind.gt qq9 qq7) => Cash.Proof.certify _ _ _ _ qq85 qq79
     have qq88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq12 qq37) rfl
     have qq89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq12 qq42) (@Eq.refl Bool true)
     have qq90 := @Cash.Proof.mulL ℝ _ qq41 qq43 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq83 qq70 (Cash.Proof.node qq83 qq70) qq88 qq89 (@Cash.Proof.aj ℝ qq12 qq83 qq70)
     have qq91 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ qq36 qq44) qq90
     have qq92 := @Cash.Proof.cLeaf ℝ qq12 qq42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq93 := Cash.Proof.both _ _ _ _ _ _ _ qq80 qq92 (@Cash.Proof.azl ℝ qq12 Cash.Proof.z)
     have qq95 := fun (qq87 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node qq41 qq43)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq87 qq91 qq93)
     have qq98 := fun (qq1 : ¬qq7 = qq9) => have qq96 := (Or.resolve_left (Or.imp qq78 qq86 (Cash.Proof.neCases _ _ _ qq1)) qq95 :); have qq97 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq36 qq44) qq96 qq93 :);
       (Cash.Proof.hfalse qq97 :)
     exact Classical.byContradiction qq98)

end OAI.NumberTheory.RankCircuits.GScan
