-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Psi

/-! Prime number theorem. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open PNT Filter Real DirSeries
open scoped Topology

lemma primes_card (t : ℝ) : ((primesLE t).card : ℝ) ≤ exp t := by
  have h : (primesLE t).card ≤ (Finset.Ioc 0 ⌊exp t⌋₊).card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro p hp
    apply Finset.mem_Ioc.mpr
    exact ⟨p.property.pos, Nat.le_floor ((log_le_iff_le_exp
      (by exact_mod_cast p.property.pos)).mp (mem_primesLE.mp hp))⟩
  rw [Nat.card_Ioc, Nat.sub_zero] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (exp_pos t).le)

variable (K : Type*) [Field K]

def single (t : ℝ) := ∑ p ∈ primesLE t, von K (p,1)

lemma single_rat (t : ℝ) : single ℚ t = W t := by
  simp [single, von, coeff_rat, PP.p, W_eq_sum]

lemma single_sum (t : ℝ) :
    single K t = ∑ q ∈ through t with q.k = 1, von K q := by
  refine Finset.sum_bij (fun p _ ↦ (p,1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · simp [PP.y, PP.k, PP.p]
  · simp
  · rintro ⟨p,n⟩ h
    simp [PP.y, PP.k, PP.p] at h
    obtain rfl : n = 1 := h.2
    exact ⟨p, by simpa using h.1, rfl⟩

variable [NumberField K] [IsGalois ℚ K]

lemma von_sum_one {t : ℝ} (ht : 0 ≤ t) (p : Nat.Primes) (S : Finset PP)
    (h : ∀ q ∈ S, q.p = p ∧ q.y ≤ t) :
    ∑ q ∈ S, von K q ≤ d K * t := by
  have hp := logp_pos p
  have hc : S.card ≤ (Finset.Ioc 0 ⌊t/logp p⌋₊).card := by
    refine Finset.card_le_card_of_injOn PP.k ?_ ?_
    · intro q hq
      obtain ⟨rfl,hq'⟩ := h q hq
      exact Finset.mem_Ioc.mpr ⟨q.k_pos, Nat.le_floor ((le_div_iff₀ hp).mpr hq')⟩
    · exact fun q hq r hr e ↦ Prod.ext ((h q hq).1.trans (h r hr).1.symm) (Subtype.ext e)
  rw [Nat.card_Ioc, Nat.sub_zero] at hc
  have hn := (le_div_iff₀ hp).mp ((Nat.cast_le.mpr hc).trans
    (Nat.floor_le (div_nonneg ht hp.le)))
  refine (Finset.sum_le_card_nsmul _ _ (d K * logp p) (fun q hq ↦ ?_)).trans ?_
  · rw [von, (h q hq).1]
    exact mul_le_mul_of_nonneg_right (coeff_le K q) hp.le
  · rw [nsmul_eq_mul]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     have q6 := fun (q1 : ¬Nat.cast (Finset.card S) * (d K * logp p) ≤ d K * t) => have q2 : (0 : ℝ) < (d K) := ((@d_pos _ _ qi2) :); have q3 : ((Nat.cast (Finset.card S) * logp p) : ℝ) ≤ t := (hn :);
       have q4 : ((d K * t) : ℝ) < (Nat.cast (Finset.card S) * (d K * logp p)) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (sub_pos.mpr q2)) (sub_nonneg.mpr q3)) + q4 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q6)

lemma higher {t : ℝ} (ht : 0 ≤ t) : |psi K t - single K t| ≤ exp (t/2) * (d K * t) := by
  rw [psi, single_sum, ← Finset.sum_filter_add_sum_filter_not (through t) (fun q ↦ q.k = 1),
    add_sub_cancel_left, abs_of_nonneg (Finset.sum_nonneg (fun _ _ ↦ von_nonneg ..))]
  have hp : ∀ q ∈ (through t).filter (fun q ↦ ¬q.k = 1), q.p ∈ primesLE (t/2) := by
    simp only [Finset.mem_filter, mem_through, mem_primesLE]
    rintro q ⟨hq,hk⟩
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have qq4 := @Cash.Proof.certify _ qq3 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (logp_pos (PP.p q))
     have qq6 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Nat.cast (PP.k q))) (@Cash.Proof.normOne ℝ qq3) (@Cash.Proof.ajs ℝ _ _ _)
     have qq7 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq8 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Nat.cast (PP.k q)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq9 := Cash.Proof.both _ _ _ _ _ _ _ qq7 qq8 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq10 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast (PP.k q)) Cash.Proof.eps) _ _ qq6 qq9
     have qq11 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (PP.k q)) 1 Cash.Proof.eps))
     have qq12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 1) qq10 (Cash.Proof.right0 _ _ _ _ _ qq7 qq11)
     have qq14 := fun (qq5 : Cash.Proof.cmp Cash.Proof.Kind.gt (PP.k q) 1) => have qq13 := (@Cash.Proof.sendGap ℝ qq3 ℕ (Cash.embeddingNat ℝ) (PP.k q) 1 rfl qq5 :); (Cash.Proof.certify _ _ _ _ qq12 qq13 :)
     have qq16 := @Cash.Proof.aLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq17 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNat ℝ qq3 1) (@Cash.Proof.normOne ℝ qq3) qq16
     have qq18 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have qq19 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 1) Cash.Proof.eps) _ _ qq17 qq18
     have qq20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Nat.cast (PP.k q))) qq19 (@Cash.Proof.ajs ℝ _ _ _)
     have qq22 := fun (qq15 : Cash.Proof.cmp Cash.Proof.Kind.gt 1 (PP.k q)) => have qq21 := (@Cash.Proof.sendGap ℝ qq3 ℕ (Cash.embeddingNat ℝ) 1 (PP.k q) rfl qq15 :); (Cash.Proof.certify _ _ _ _ qq20 qq21 :)
     have qq24 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have qq25 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ qq3) (@Cash.Proof.normOne ℝ qq3) qq24
     have qq26 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ qq25 qq7
     have qq27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Nat.cast (PP.k q))) qq26 (@Cash.Proof.ajs ℝ _ _ _)
     have qq28 := @Cash.Proof.sendGap ℝ qq3 ℕ (Cash.embeddingNat ℝ) 0 (PP.k q) rfl (PP.k_pos q)
     have qq29 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ qq27 qq28) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ qq7 (@Cash.Proof.azl ℝ _ _))
     have qq30 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Nat.cast (PP.k q)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq32 := fun (qq23 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.ge (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } (Cash.Proof.pre (Nat.cast (PP.k q)) (nat_lit 1) Cash.Proof.eps))) =>
       have qq31 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq23 qq29 qq30 :); (Cash.Proof.hfalse qq31 :)
     have qq33 := Or.resolve_left (Or.imp qq14 qq22 (Cash.Proof.neCases _ _ _ hk)) qq32
     have qq34 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq35 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre (Nat.cast (PP.k q)) 1 Cash.Proof.eps)
     have qq36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq35 rfl
     have qq37 := Cash.Proof.mulL _ _ _ _ _ _ qq34 qq36 (@Cash.Proof.aj ℝ _ _ _)
     have qq38 := Cash.Proof.hmul _ _ _ _ _ qq33 (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 1⟩) rfl) qq37
     have qq39 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre (logp (PP.p q)) 1 Cash.Proof.eps)
     have qq40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq39 rfl
     have qq41 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre (Nat.cast (PP.k q)) 1 Cash.Proof.eps)
     have qq42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL (logp (PP.p q)) _ _ _ 1 qq41) rfl
     have qq43 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (logp (PP.p q)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (logp (PP.p q)) 1 (Cash.Proof.pre (Nat.cast (PP.k q)) 1 Cash.Proof.eps)))
     have qq44 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ qq4 qq38 (Cash.Proof.mulR _ _ _ _ _ _ qq40 qq42 qq43)
     have qq45 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq46 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq3 2) qq45
     have qq47 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre t 1 Cash.Proof.eps)
     have qq48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq47 rfl
     have qq49 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 t) qq46 qq48
     have qq50 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have qq51 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq3 t 2) qq49) qq50
     have qq52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (logp (PP.p q))) qq51 (@Cash.Proof.aj ℝ _ _ _)
     have qq54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (logp (PP.p q)) _ _ _ 1 qq35) rfl
     have qq55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Nat.cast (PP.k q))) (@Cash.Proof.normAtom ℝ qq3 (logp (PP.p q))) qq54
     have qq56 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (logp (PP.p q)) 1 (Cash.Proof.pre (Nat.cast (PP.k q)) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 t) (Cash.Proof.normNeg _ _ _ qq55 qq56) (@Cash.Proof.ajs ℝ _ _ _)
     have qq58 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq57 hq
     have qq59 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre (logp (PP.p q)) 1 (Cash.Proof.pre (Nat.cast (PP.k q)) 1 Cash.Proof.eps))
     have qq60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq59 (@Eq.refl Bool true)
     have qq61 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (logp (PP.p q)) 1 (Cash.Proof.pre (Nat.cast (PP.k q)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
     have qq62 := Cash.Proof.hmul _ _ _ _ _ qq58 (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq60 qq48 qq61)
     have qq65 := fun (qq1 : ¬logp (PP.p q) ≤ t / 2) => have qq53 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq52 (Cash.Proof.negLE _ _ _ qq1) :); have qq63 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq53 qq62
       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :); have qq64 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq44 qq63
       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) :); (Cash.Proof.hfalse qq64 :)
     exact Classical.byContradiction qq65)
  rw [← Finset.sum_fiberwise_of_maps_to hp]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun p _ ↦ von_sum_one K ht p _ ?_)).trans ?_
  · simp; aesop
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (primes_card _) (mul_nonneg (d_pos K).le ht)

lemma prime_limit : Tendsto (fun t ↦ exp (-t)*single K t) atTop (𝓝 1) := by
  refine (psi_limit K).congr_dist ?_
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.atTop_div_const (show (0:ℝ) < 2 by norm_num))).const_mul (2*d K)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall (fun _ ↦ dist_nonneg)) ?_ ht
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (higher K ht) (exp_pos _).le).trans ?_
  simp only [Function.comp_apply, id_eq, pow_one]
  rw [← mul_assoc, ← exp_add, show -t + t/2 = -(t/2) by (set_option backward.isDefEq.respectTransparency false in
                                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         let q3 := t / 2
                                                         let q4 := -t + q3
                                                         let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                         have q7 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                         have q8 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 2) q7
                                                         let q9 := Cash.Proof.pre t 1 Cash.Proof.eps
                                                         have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q9) rfl
                                                         have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 t) q8 q10
                                                         have q12 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                         have q13 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 t 2) q11) q12
                                                         have q14 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 t) q14
                                                         have q16 := @Cash.Proof.aLeaf ℝ q6 q9 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                         have q17 := Cash.Proof.normAdd _ _ _ _ _ q15 (Eq.trans (@Cash.Rules.div_rule ℝ q6 t 2) q11) q16
                                                         have q18 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                         have q19 := Cash.Proof.normSub _ _ _ _ _ q13 (Cash.Proof.normNeg _ _ _ q17 q18) q18
                                                         have q20 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 (-q3)) => Cash.Proof.certify _ _ _ _ q19 q5
                                                         have q22 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg _ _ _ q13 q18) q18
                                                         have q23 := fun (q21 : Cash.Proof.cmp Cash.Proof.Kind.gt (-q3) q4) => Cash.Proof.certify _ _ _ _ q22 q21
                                                         have q25 := @Cash.Proof.mzl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                         have q26 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q6) q25
                                                         have q28 := fun (q24 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q27 := (Cash.Proof.hadd _ _ _ _ _ q24 q26 (@Cash.Proof.azl ℝ q6 Cash.Proof.z) :);
                                                           (Cash.Proof.hfalse q27 :)
                                                         have q31 := fun (q1 : ¬q4 = -q3) => have q29 := (Or.resolve_left (Or.imp q20 q23 (Cash.Proof.neCases _ _ _ q1)) q28 :); have q30 := (Cash.Proof.hadd _ _ _ _ _ q29
                                                           (@Cash.Proof.hz ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z) :); (Cash.Proof.hfalse q30 :)
                                                         exact Classical.byContradiction q31)]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _ _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q5 := fun (q1 : ¬rexp (-(t / 2)) * (d K * t) ≤ 2 * d K * (t / 2 * rexp (-(t / 2)))) => have q3 : ((2 * d K * (t / 2 * rexp (-(t / 2)))) : ℝ) < (rexp (-(t / 2)) * (d K * t)) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination q3 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q5)

attribute [local instance] ratGal

theorem basic : PNT.Basic := by
  rw [PNT.Basic, Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards with t ht
    exact (exp_pos _).ne' ht |>.elim)]
  have h := (prime_limit ℚ).sub_const 1
  rw [sub_self] at h
  refine h.congr (fun t ↦ ?_)
  rw [single_rat, exp_neg]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (rexp t)⁻¹ * W t - 1
   let q3 := (W t - rexp t) / rexp t
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q6 := @Cash.Rules.div_rule ℝ q5 (W t - rexp t) (rexp t)
   have q7 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (W t) 1 Cash.Proof.eps)
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR ((rexp t)⁻¹) _ _ _ 1 q7) rfl
   have q9 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (rexp t)⁻¹ 1 Cash.Proof.eps)
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (rexp t) _ _ _ 1 q9) rfl
   have q11 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp t)⁻¹ 1 (Cash.Proof.pre (W t) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp t) 1 (Cash.Proof.pre (rexp t)⁻¹ 1 Cash.Proof.eps)))
   have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) (Cash.Proof.mulL _ _ _ _ _ _ q8 q10 q11)
   have q13 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (W t) 1 Cash.Proof.eps)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL ((rexp t)⁻¹) _ _ _ 1 q13) rfl
   have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 ((rexp t)⁻¹)) (@Cash.Proof.normAtom ℝ q5 (W t)) q14
   have q16 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q16
   have q18 := Cash.Proof.normSub _ _ _ _ _ q15 q17 (@Cash.Proof.ajs ℝ _ _ _)
   have q19 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q20 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (rexp t)⁻¹ 1 (Cash.Proof.pre (W t) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q22 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans q6 q12) (Cash.Proof.normNeg _ _ _ q18 q21) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q20 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q23 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q22 q4
   have q25 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (rexp t) 1 (Cash.Proof.pre (rexp t)⁻¹ 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q26 := Cash.Proof.both _ _ _ _ _ _ _ q20 q25 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q27 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q28 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp t) 1 (Cash.Proof.pre (rexp t)⁻¹ 1 Cash.Proof.eps)))
   have q29 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q20 q27) q28
   have q30 := Cash.Proof.normSub _ _ _ _ _ q18 (Cash.Proof.normNeg _ _ _ (Eq.trans q6 q12) q26) q29
   have q31 := fun (q24 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ q30 q24
   let q34 := Cash.Proof.pre (rexp t) 1 Cash.Proof.eps
   have q35 := @Cash.Proof.cLeaf ℝ q5 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp t)) q35
   have q37 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
   have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q36 q37
   have q40 := fun (q33 : rexp t = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q38 q33
   have q42 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp t)) (@Cash.Proof.normAtom ℝ q5 (rexp t)) (@Cash.Proof.normAtom ℝ q5 ((rexp t)⁻¹))
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (rexp t) _ _ _ 1 q9) rfl
   have q44 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp t)) q42 q43
   have q45 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (rexp t) 1 (Cash.Proof.pre (rexp t)⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q46 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp t) 1 (Cash.Proof.pre (rexp t)⁻¹ 1 Cash.Proof.eps)))
   have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q44 q45) q46
   have q49 := fun (q41 : rexp t * (rexp t)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q47 q41
   have q50 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 (rexp t)))
   have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q53 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q34)
   have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp t)) q52 q53
   have q55 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q54 (exp_pos t)
   have q56 := @Cash.Proof.cLeaf ℝ q5 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q58 := fun (q51 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q51 q55 q56)
   have q59 := Or.resolve_left (Or.imp q40 q49 (And.right (And.right q50))) q58
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q61 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (rexp t) 1 (Cash.Proof.pre (rexp t)⁻¹ 1 Cash.Proof.eps))
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q61 (@Eq.refl Bool true)
   have q63 := Cash.Proof.heqMul _ _ _ q59 (Cash.Proof.mulL _ _ _ _ _ _ q60 q62 q28)
   have q65 := fun (q32 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp t) 1 (Cash.Proof.pre (rexp t)⁻¹ 1 Cash.Proof.eps))))) =>
     have q64 := (Cash.Proof.hadd _ _ _ _ _ q32 q63 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q16 q25 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q64 :)
   have q68 := fun (q1 : ¬q2 = q3) => have q66 := (Or.resolve_left (Or.imp q23 q31 (Cash.Proof.neCases _ _ _ q1)) q65 :); have q67 := (Cash.Proof.hadd _ _ _ _ _ q66 q59 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q19 q45
     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q67 :)
   exact Classical.byContradiction q68)

theorem effective (rh : RH ℚ) : PNT.Effective := by
  obtain ⟨C,hC,h⟩ := psi_effective ℚ rh
  refine ⟨C+1, by positivity, fun t ht ↦ ?_⟩
  have he := higher ℚ ht
  rw [d_rat, single_rat] at he
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := W t - rexp t
   let q3 := |q2|
   let q4 := rexp (t / 2)
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q6 := psi ℚ t - rexp t
   let q7 := Cash.Proof.pre (rexp t) 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q9 := Cash.Proof.pre (psi ℚ t) 1 Cash.Proof.eps
   have q10 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := Cash.Proof.both _ _ _ _ _ _ _ q8 q10 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q11
   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (|q6|)) q12 (@Cash.Proof.ajs ℝ _ _ _)
   have q14 := And.left (And.right (@Cash.Rules.abs_rule ℝ q5 q6))
   have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 q14
   have q17 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp t)) q17
   let q19 := Cash.Proof.pre (W t) 1 Cash.Proof.eps
   let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
   let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (W t)) q18 (@Cash.Proof.ajs ℝ q5 q20 q21)
   let q23 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q24 := @Cash.Proof.cLeaf ℝ q5 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q24
   let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
   have q27 := @Cash.Proof.aj ℝ q5 q21 (Cash.Proof.node q20 q26)
   have q28 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q20 q26) q27
   have q30 := fun (q16 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q22 q25 q28) q16
   have q32 := @Cash.Proof.cLeaf ℝ q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q33 := Cash.Proof.both _ _ _ _ _ _ _ q8 q32 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
   let q35 := Cash.Proof.node q34 q26
   have q36 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q35
   have q37 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q34 q26) q36
   have q38 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q22 q33) q25 q37
   have q40 := fun (q31 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q38 q31
   have q41 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q2))
   let q43 := Cash.Proof.pre t 1 Cash.Proof.eps
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q43) rfl
   have q45 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.normAtom ℝ q5 t) q44
   have q46 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q43)
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
   have q48 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q45 q47
   let q49 := psi ℚ t - W t
   let q50 := Cash.Proof.pre |q49| 1 Cash.Proof.eps
   have q51 := @Cash.Proof.cLeaf ℝ q5 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (|q49|)) q51
   let q53 := Cash.Proof.pre q4 1 q43
   let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
   let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
   have q56 := Cash.Proof.normSub _ _ _ _ _ q48 q52 (@Cash.Proof.aj ℝ q5 q54 q55)
   have q57 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q56 he
   have q58 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q59 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (exp_pos (t / 2))
   have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
   have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q60 (@Cash.Proof.azr ℝ q5 q61)
   have q63 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q62 ht
   have q64 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q61
   have q65 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) q63 q64
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q53) (@Eq.refl Bool true)
   have q67 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q4 _ _ _ 1 q67) rfl
   let q69 := Cash.Proof.pre q4 1 (Cash.Proof.pre t 2 Cash.Proof.eps)
   let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ q69
   have q71 := Cash.Proof.mulL _ _ _ _ _ _ q66 q68 (@Cash.Proof.aj ℝ q5 q54 q70)
   have q72 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q65 (@Cash.Proof.hmul ℝ _ _ _ _ q61 q54 q59 q63 q47) q71
   have q73 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q59 q72 (@Cash.Proof.right1 ℝ _ q54 q70 _ _ _ (@Cash.Proof.aj ℝ _ _ q70) (@Cash.Proof.aj ℝ _ q54 _))
   have q74 := @Cash.Proof.aLeaf ℝ q5 q53 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q75 := Cash.Proof.leaf ⟨2, 0, 0⟩ q53
   have q76 := Cash.Proof.left0 _ _ _ _ _ q74 (@Cash.Proof.aj ℝ q5 q75 q55)
   let q77 := Cash.Proof.pre q4 1 Cash.Proof.eps
   let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q77
   let q79 := Cash.Proof.node q78 q70
   have q80 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q75 q55) q79
   have q81 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q57 q73 (Cash.Proof.right0 _ _ _ _ _ q76 q80)
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q77) rfl
   have q83 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q77)
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
   let q85 := Cash.Proof.pre C 1 q77
   let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ q85
   have q87 := Cash.Proof.mulL _ _ _ _ _ _ q82 q84 (@Cash.Proof.aj ℝ q5 q78 q86)
   have q88 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ C _ _ _ _ (@Cash.Proof.normAtom ℝ _ C) (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q5 q4) q87
   have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q43) rfl
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
   have q92 := @Cash.Proof.ajs ℝ q5 q61 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps))
   have q93 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps))
   have q94 := @Cash.Proof.aLeaf ℝ q5 q43 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q95 := Cash.Proof.both _ _ _ _ _ _ _ q93 q94 (@Cash.Proof.aj ℝ _ _ _)
   have q96 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q89 q44 q64) (Cash.Proof.mulR _ _ _ _ _ _ q90 q91 q92) q95
   have q97 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAdd ℝ _ _ t _ q61 _ (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.normAtom ℝ q5 t) q64)) q96
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q77) rfl
   have q99 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre t 2 Cash.Proof.eps)
   have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q99) rfl
   have q101 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps)) q78 q78 q70 q79 q98 q100 (@Cash.Proof.aj ℝ q5 q78 q70)
   have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q46 rfl
   have q103 := @Cash.Proof.mulR ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps))) (Cash.Proof.leaf ⟨2, 0, 0⟩ q43) q78 q79 q75
     (Cash.Proof.node q75 q79) q101 q102 (@Cash.Proof.ajs ℝ q5 q79 q75)
   have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q85) (@Eq.refl Bool true)
   have q105 := Cash.Proof.preL C _ _ _ 1 (Cash.Proof.preL q4 _ _ _ 1 q99)
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 rfl
   let q107 := Cash.Proof.pre C 1 q69
   let q108 := Cash.Proof.leaf ⟨1, 0, 0⟩ q107
   have q109 := Cash.Proof.mulR _ _ _ _ _ _ q104 q106 (@Cash.Proof.ajs ℝ q5 q86 q108)
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q46) rfl
   let q111 := Cash.Proof.node q108 q86
   let q112 := Cash.Proof.pre C 1 q53
   let q113 := Cash.Proof.leaf ⟨2, 0, 0⟩ q112
   have q114 := Cash.Proof.mulR _ _ _ _ _ _ q109 q110 (@Cash.Proof.ajs ℝ q5 q111 q113)
   have q115 := Cash.Proof.mulL _ _ _ _ _ _ q103 q114 (@Cash.Proof.aj ℝ _ _ _)
   have q116 := @Cash.Proof.cLeaf ℝ q5 q53 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q117 := @Cash.Proof.cLeaf ℝ q5 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q118 := @Cash.Proof.cLeaf ℝ q5 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q119 := @Cash.Proof.both ℝ _ q78 q70 (Cash.Proof.leaf ⟨0, 1, 0⟩ q77) (Cash.Proof.leaf ⟨0, 1, 0⟩ q69) Cash.Proof.z Cash.Proof.z Cash.Proof.z q117 q118 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q120 := Cash.Proof.both _ _ _ _ _ _ _ q116 q119 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q121 := @Cash.Proof.cLeaf ℝ q5 q112 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q122 := @Cash.Proof.cLeaf ℝ q5 q107 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q123 := @Cash.Proof.cLeaf ℝ q5 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q124 := Cash.Proof.leaf ⟨0, 1, 0⟩ q107
   let q125 := Cash.Proof.leaf ⟨0, 1, 0⟩ q85
   have q126 := @Cash.Proof.both ℝ _ q108 q86 q124 q125 Cash.Proof.z Cash.Proof.z Cash.Proof.z q122 q123 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q127 := Cash.Proof.both _ _ _ _ _ _ _ q121 q126 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q128 := Cash.Proof.both _ _ _ _ _ _ _ q120 q127 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q129 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q88 q97 q115) q128
   have q130 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q129 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q132 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q133 := Cash.Proof.both _ _ _ _ _ _ _ q17 q132 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   let q134 := Cash.Proof.pre |q6| 1 Cash.Proof.eps
   let q135 := Cash.Proof.leaf ⟨1, 0, 0⟩ q134
   let q136 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   let q137 := Cash.Proof.node q21 q136
   have q138 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (|q6|)) (Cash.Proof.normNeg _ _ _ q12 q133) (@Cash.Proof.ajs ℝ q5 q135 q137)
   have q139 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q6))
   have q140 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q138 (And.left q139)
   let q141 := Cash.Proof.node q21 q124
   let q142 := Cash.Proof.node q125 q136
   have q143 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q124 q21) (@Cash.Proof.aj ℝ q5 q125 q136) (@Cash.Proof.aj ℝ q5 q141 q142)
   let q144 := Cash.Proof.leaf ⟨0, 2, 0⟩ q112
   let q145 := Cash.Proof.node q141 q142
   have q146 := Cash.Proof.left1 _ _ _ _ _ q143 (@Cash.Proof.aj ℝ q5 q144 q145)
   let q147 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   let q148 := Cash.Proof.node q144 q145
   let q149 := Cash.Proof.node q147 q135
   have q150 := Cash.Proof.both _ _ _ _ _ _ _ q146 (@Cash.Proof.aj ℝ q5 q147 q135) (@Cash.Proof.aj ℝ q5 q148 q149)
   let q151 := Cash.Proof.leaf ⟨0, 2, 0⟩ q53
   let q152 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q77) (Cash.Proof.leaf ⟨0, 1, 0⟩ q69)
   have q153 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q151 q152) (Cash.Proof.node q148 q149)
   have q155 := @Cash.Proof.cLeaf ℝ q5 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q156 := Cash.Proof.both _ _ _ _ _ _ _ q10 q155 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q157 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q136 q34 _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ q20 q34 (@Cash.Proof.normAtom ℝ q5 (W t)) q32) (@Cash.Proof.aj ℝ _ q136 q34)) q156
   let q158 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
   let q159 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   have q160 := @Cash.Proof.aj ℝ q5 q158 (Cash.Proof.node q159 q20)
   have q161 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (|q49|)) q157 q160
   have q162 := And.left (And.right (@Cash.Rules.abs_rule ℝ q5 q49))
   have q163 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q161 q162
   have q164 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 C) (@Cash.Proof.normAtom ℝ q5 q4) q84
   have q165 := @Cash.Proof.cLeaf ℝ q5 q134 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q166 := Cash.Proof.leaf ⟨0, 1, 0⟩ q134
   have q167 := @Cash.Proof.normNeg ℝ _ (|q6|) q135 q166 (@Cash.Proof.normAtom ℝ q5 (|q6|)) q165
   have q168 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q113 q111) q166
   have q169 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q164 q97 q114) q167 q168
   have q170 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q169 (h _ ht)
   let q171 := Cash.Proof.node q86 q159
   have q172 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q159 q86) (@Cash.Proof.aj ℝ q5 q108 q171)
   let q173 := Cash.Proof.node q108 q171
   have q174 := Cash.Proof.right1 _ _ _ _ _ q172 (@Cash.Proof.aj ℝ q5 q113 q173)
   let q175 := Cash.Proof.node q113 q173
   let q176 := Cash.Proof.node q20 q166
   have q177 := Cash.Proof.both _ _ _ _ _ _ _ q174 (@Cash.Proof.aj ℝ q5 q20 q166) (@Cash.Proof.aj ℝ q5 q175 q176)
   have q178 := @Cash.Proof.aj ℝ q5 q158 (Cash.Proof.node q175 q176)
   have q179 := Cash.Proof.hadd _ _ _ _ _ q163 q170 (Cash.Proof.left1 _ _ _ _ _ q177 q178)
   have q180 := @Cash.Proof.cLeaf ℝ q5 q112 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q181 := @Cash.Proof.cLeaf ℝ q5 q107 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q182 := @Cash.Proof.left1 ℝ _ q21 q124 q108 Cash.Proof.z q21 q181 (@Cash.Proof.azr ℝ q5 q21)
   have q183 := @Cash.Proof.cLeaf ℝ q5 q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q184 := @Cash.Proof.both ℝ _ q125 q136 q86 q159 Cash.Proof.z Cash.Proof.z Cash.Proof.z q183 q10 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q185 := @Cash.Proof.both ℝ _ q141 q142 q108 q171 q21 Cash.Proof.z q21 q182 q184 (@Cash.Proof.azr ℝ q5 q21)
   have q186 := @Cash.Proof.both ℝ _ q144 q145 q113 q173 Cash.Proof.z q21 q21 q180 q185 (@Cash.Proof.azl ℝ q5 q21)
   have q187 := @Cash.Proof.left1 ℝ _ q147 q135 q166 Cash.Proof.z q147 q165 (@Cash.Proof.azr ℝ q5 q147)
   let q188 := Cash.Proof.node q20 q147
   have q189 := @Cash.Proof.right1 ℝ _ q20 q166 q149 q147 q188 q187 (@Cash.Proof.aj ℝ q5 q20 q147)
   have q190 := Cash.Proof.both _ _ _ _ _ _ _ q186 q189 (@Cash.Proof.aj ℝ q5 q21 q188)
   let q191 := Cash.Proof.node q151 q158
   have q192 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q151 q158) (@Cash.Proof.aj ℝ q5 q191 q152)
   let q193 := Cash.Proof.node q21 q188
   have q194 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q191 q152) q193
   have q196 := @Cash.Proof.cLeaf ℝ q5 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q197 := @Cash.Proof.both ℝ _ q75 q55 q151 q158 Cash.Proof.z Cash.Proof.z Cash.Proof.z q116 q196 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q198 := @Cash.Proof.both ℝ _ (Cash.Proof.node q75 q55) q79 q191 q152 Cash.Proof.z Cash.Proof.z Cash.Proof.z q197 q119 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q199 := Cash.Proof.right0 _ _ _ _ _ q198 (@Cash.Proof.azl ℝ q5 q193)
   have q201 := @Cash.Proof.cLeaf ℝ q5 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q202 := Cash.Proof.both _ _ _ _ _ _ _ q155 q201 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q203 := Cash.Proof.both _ _ _ _ _ _ _ q17 q202 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q208 := @Cash.Proof.aLeaf ℝ q5 q53 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q209 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
   have q210 := Cash.Proof.right0 _ _ _ _ _ q208 (@Cash.Proof.aj ℝ q5 q209 q55)
   let q211 := Cash.Proof.node q209 q55
   have q212 := Cash.Proof.left0 _ _ _ _ _ q210 (@Cash.Proof.aj ℝ q5 q211 q152)
   have q213 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q211 q152) (Cash.Proof.node (Cash.Proof.node q144 (Cash.Proof.node q124 q125)) q147)
   have q215 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q49))
   have q216 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q158 _ _ (@Cash.Proof.normAtom ℝ q5 (|q49|)) (@Cash.Proof.normNeg ℝ _ _ _ _ q157 (@Cash.Proof.both ℝ _ q159 q20 q136 q34 _ _ _ q132 q32
     (@Cash.Proof.azl ℝ q5 Cash.Proof.z))) (@Cash.Proof.aj ℝ _ q158 _)) (And.left q215)
   let q217 := Cash.Proof.node q86 q136
   have q218 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q136 q86) (@Cash.Proof.aj ℝ q5 q108 q217)
   let q219 := Cash.Proof.node q108 q217
   have q220 := Cash.Proof.right1 _ _ _ _ _ q218 (@Cash.Proof.aj ℝ q5 q113 q219)
   let q221 := Cash.Proof.node q113 q219
   let q222 := Cash.Proof.node q34 q166
   have q223 := Cash.Proof.both _ _ _ _ _ _ _ q220 (@Cash.Proof.aj ℝ q5 q34 q166) (@Cash.Proof.aj ℝ q5 q221 q222)
   have q224 := @Cash.Proof.aj ℝ q5 q158 (Cash.Proof.node q221 q222)
   have q225 := Cash.Proof.hadd _ _ _ _ _ q216 q170 (Cash.Proof.left1 _ _ _ _ _ q223 q224)
   have q226 := Cash.Proof.right0 _ _ _ _ _ q183 (@Cash.Proof.azl ℝ q5 q136)
   have q227 := Cash.Proof.both _ _ _ _ _ _ _ q181 q226 (@Cash.Proof.azl ℝ q5 q136)
   have q228 := Cash.Proof.both _ _ _ _ _ _ _ q180 q227 (@Cash.Proof.azl ℝ q5 q136)
   let q229 := Cash.Proof.node q147 q166
   have q230 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q147 q166) (@Cash.Proof.aj ℝ q5 q34 q229)
   let q231 := Cash.Proof.node q34 q229
   have q232 := Cash.Proof.both _ _ _ _ _ _ _ q228 q230 (@Cash.Proof.aj ℝ q5 q136 q231)
   have q233 := @Cash.Proof.left1 ℝ _ q209 q55 q158 Cash.Proof.z q209 q196 (@Cash.Proof.azr ℝ q5 q209)
   have q234 := @Cash.Proof.left0 ℝ _ q211 q152 q158 q209 (Cash.Proof.node q209 q152) q233 (@Cash.Proof.aj ℝ q5 q209 q152)
   have q235 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q209 q152) (Cash.Proof.node q136 q231)
   have q237 := @Cash.Proof.cLeaf ℝ q5 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q238 := @Cash.Proof.both ℝ _ q54 q79 q209 q152 Cash.Proof.z Cash.Proof.z Cash.Proof.z q237 q119 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q239 := @Cash.Proof.right0 ℝ _ q147 q166 q26 Cash.Proof.z q166 q201 (@Cash.Proof.azl ℝ q5 q166)
   have q240 := @Cash.Proof.both ℝ _ q20 q26 q34 q229 Cash.Proof.z q166 q166 q32 q239 (@Cash.Proof.azl ℝ q5 q166)
   have q241 := @Cash.Proof.both ℝ _ q21 (Cash.Proof.node q20 q26) q136 q231 q137 q166 (Cash.Proof.node q137 q166) (@Cash.Proof.aj ℝ q5 q21 q136) q240 (@Cash.Proof.aj ℝ q5 q137 q166)
   have q242 := Cash.Proof.both _ _ _ _ _ _ _ q238 q241 (@Cash.Proof.azl ℝ q5 (Cash.Proof.node q137 q166))
   have q245 := fun (q1 : (¬q3 ≤ (C + 1) * q4 * (1 + t) ^ 2 :)) => have q131 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q130 (@Cash.Proof.negLE ℝ _ q3 _ q1) :); have q154 := (Cash.Proof.hadd _ _ _ _ _ q131 q140
     (Cash.Proof.left1 _ _ _ _ _ q150 q153) :); have q195 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q154 q179 (Cash.Proof.both _ _ _ _ _ _ _ q192 q190 q194) :);
     have q200 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q81 q195 q199 :); have q205 := (fun (q42 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q35)) =>
     have q204 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q42 q200 q203 :); (Cash.Proof.hfalse q204 :) :); have q206 := (Or.resolve_right (Or.imp q30 q40 (And.right q41)) q205 :);
     have q207 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q206 q73 (@Cash.Proof.ajs ℝ _ _ _) :); have q214 := (Cash.Proof.hadd _ _ _ _ _ q131 q57 (Cash.Proof.left0 _ _ _ _ _ q212 q213) :);
     have q236 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q214 q225 (Cash.Proof.both _ _ _ _ _ _ _ q234 q232 q235) :); have q243 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q207 q236 q242 :);
     have q244 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q243 (@Cash.Proof.both ℝ _ _ q135 q137 q166 _ _ _ q133 q165 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q244 :)
   exact Classical.byContradiction q245)

end OAI.NumberTheory.RankCircuits.Zeta
