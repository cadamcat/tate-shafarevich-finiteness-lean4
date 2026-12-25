-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Seed.Often
public import OAI.NumberTheory.ShaFiniteness.Spec.Table
public import OAI.NumberTheory.ShaFiniteness.Switches

/-!
# Event probabilities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec


open OAI.NumberTheory.RankCircuits EC Seed Module
variable {K : Amb} [NumberField K] {p : Nat.Primes}

lemma both {f g : Pad p → Prop} {a b}
    (hf : Often K (1-a) f) (hg : Often K b g) :
    Often K (b-a) (fun e => f e ∧ g e) := by
  classical
  obtain ⟨s,hs,hf⟩ := hf
  obtain ⟨t,ht,hg⟩ := hg
  refine ⟨s ∩ t, ?_, fun e he => ⟨hf _ (Finset.mem_inter.mp he).1,
    hg _ (Finset.mem_inter.mp he).2⟩⟩
  have h := Finset.card_le_univ (s ∪ t)
  rw [NumberField.Embeddings.card] at h
  have eq := Finset.card_union_add_card_inter s t
  rify at h eq
  linarith!

lemma every {ι : Type} [Fintype ι] {f : ι → Pad p → Prop} {a}
    (h : ∀ i, Often K (1-a) (f i)) :
    Often K (1-Fintype.card ι * a) (fun e => ∀ i, f i e) := by
  classical
  suffices ∀ s : Finset ι, Often K (1-s.card * a) (fun e => ∀ i ∈ s, f i e) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Finset.univ, by simp [NumberField.Embeddings.card], by simp⟩
  | @insert i s hi ih =>
    simpa only [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, ← sub_sub, Finset.forall_mem_insert] using both (h i) ih

variable [IsGalois ℚ K]

lemma branches {f : Pad p → Prop} {r} (h : Often K r f) (e : Pad p) :
    ∃ s : Finset Gal(K/ℚ), r * Nat.card Gal(K/ℚ) ≤ s.card ∧
      ∀ σ ∈ s, f ((above σ).trans e) := by
  let w := padRes K e
  let E : Gal(K/ℚ) ≃ FinEmb K p :=
    Equiv.ofBijective (fun σ => w.comp σ) (by
      rw [Nat.bijective_iff_injective_and_card, IsGalois.card_aut_eq_finrank,
        Nat.card_eq_fintype_card, NumberField.Embeddings.card]
      exact ⟨fun _ _ h => AlgEquiv.ext fun x => w.injective (RingHom.congr_fun h x), rfl⟩)
  obtain ⟨s,hs,h⟩ := h
  refine ⟨s.map E.symm.toEmbedding, ?_, fun σ hσ => h _ ?_⟩
  · rwa [Finset.card_map, IsGalois.card_aut_eq_finrank]
  · obtain ⟨_,hw,rfl⟩ := Finset.mem_map.mp hσ
    rw [vertical_res]
    change E (E.symm _) ∈ _
    rwa [E.apply_symm_apply]

variable {E : Geo} {u : Param} {B : Arena E u K} {M : Type}

lemma event (S : Switch B M)
    (sh : FinEmb K B.p → M → u.Γ) (tag : VPlace K B.p → M → u.Γ)
    {f g : Pad B.p → Prop}
    (hf : Often K (1 - (u.P ^ 100)⁻¹) f)
    (hg : Often K (u.X ^ 40)⁻¹ g)
    (h : ∀ (e : Pad B.p) (σ : Gal(K/ℚ)), f e → g e → f ((above σ).trans e) →
      S.CanShift (padRes K e) σ (tag (VPlace.mk (padRes K ((above σ).trans e))))
        (sh (padRes K e))) :
    ∃ ev, S.Realizes ev sh tag := by
  have ev : Often K (2 * u.X ^ 40)⁻¹ (fun e => f e ∧ g e) :=
    (both hf hg).imp (by (set_option backward.isDefEq.respectTransparency false in
                          have q1 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ Real.instIsOrderedAddMonoid
                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          have q3 := @le_sub_iff_add_le _ _ _ (@covariant_swap_add_of_covariant_add _ _ _ q1) ((2 * Param.X u ^ 40)⁻¹ :) ((Param.P u ^ 100)⁻¹ :) ((Param.X u ^ 40)⁻¹ :)
                          have q4 := id (@congrArg _ Prop _ _ (fun _a => _a) (propext q3))
                          let q6 : ℝ := Nat.cast u.t
                          let q7 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6
                          let q8 := HeckeWeil.Money.scale 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999244917375077893832460947921254352547290388889600 q7
                          let q9 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0)) + q8
                          let q10 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q9
                          let q11 : ℝ := Nat.cast (Param.r u)
                          let q12 := Real.log q11
                          let q13 := HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697177600000 q12
                          let q14 := q11 ^ 40
                          let q15 := q14⁻¹
                          let q16 := Real.log q15
                          let q17 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q16
                          let q18 := q13 + q17
                          let q19 := Real.log q14
                          have q20 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q19
                          have q21 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1)) _ q20
                          have q22 := HeckeWeil.Money.payRight _ _ _ q10 _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q21)
                          let q23 := q11 ^ 100
                          let q24 := Real.log q23
                          let q25 := q23 ^ 100
                          let q26 := Real.log q25
                          let q27 := HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 q24 + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q26
                          let q28 := q25⁻¹
                          let q29 := Real.log q28
                          let q30 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6)
                          let q31 := HeckeWeil.Money.scale 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999244917375077893832460947921254352547290388889600 q30
                          let q32 := q27 + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q29 + q31)
                          let q33 := Real.log q7
                          let q34 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q33
                          let q35 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q34
                          let q36 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log q6)
                          let q37 := q36 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.exp
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                          let q38 := q35 + q37
                          let q39 := q32 + q38
                          let q40 := HeckeWeil.Money.scale 0 q19
                          let q41 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1) + q40
                          have q42 := HeckeWeil.Money.payRight _ _ _ q41 _
                            (@HeckeWeil.Money.payLeft 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788710400 q13 _ q17 q12
                            (@HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697177600000 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788710400 q12))
                          have q43 := HeckeWeil.Money.payLeft _ _ _ q39 _ (HeckeWeil.Money.payRight _ _ _ q10 _ q42)
                          let q44 := HeckeWeil.Money.scale 85410874097155554329307026465373821075455999999999999999999999999999999999999999999999999999999999238852454395788562038947502951174656103966310400 q12
                          have q45 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 40 (q10 + (q41 + q18) + q39)
                            (q10 + (q41 + (q44 + q17)) + q39) q12 q43
                          have q46 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q11 40)
                          have q47 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q39 _ q22) q45 q46
                          have q48 := HeckeWeil.Money.payRight _ _ _ q10 _ (HeckeWeil.Money.payLeft _ _ _ (q44 + q17) _ q21)
                          have q49 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q39 _ q48)
                          let q50 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q19
                          let q51 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1) + q50
                          have q52 := HeckeWeil.Money.payRight _ _ _ q51 _
                            (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q17 _ q44 q16
                            (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q16))
                          have q53 := HeckeWeil.Money.payLeft _ _ _ q39 _ (HeckeWeil.Money.payRight _ _ _ q10 _ q52)
                          have q54 := HeckeWeil.Money.payLe _ _ _ _ _ _ q49 q53 (HeckeWeil.Money.flipEq _ _ (Real.log_inv q14))
                          have q55 := HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788710400 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697177600000 q12
                          let q56 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q16
                          have q57 := HeckeWeil.Money.payRight _ _ _ q51 _ (HeckeWeil.Money.payLeft _ _ _ q56 _ q55)
                          have q58 := HeckeWeil.Money.payLeft _ _ _ q39 _ (HeckeWeil.Money.payRight _ _ _ q10 _ q57)
                          let q59 := HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788710400 q12 + q56
                          let q60 := q51 + q59
                          let q61 := q10 + q60
                          have q62 := HeckeWeil.Money.payScale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 100 (q61 + q39)
                            (q10 + (q51 + (q44 + q56)) + q39) q12 q58
                          have q63 := HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 q24
                          have q64 := HeckeWeil.Money.payLeft _ _ _
                            (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q26) _ q63
                          have q65 := HeckeWeil.Money.payLeft _ _ _
                            (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q29 + q31) _ q64
                          have q66 := HeckeWeil.Money.payRight _ _ _ q61 _ (HeckeWeil.Money.payLeft _ _ _ q38 _ q65)
                          have q67 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q11 100)
                          have q68 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q26
                          have q69 := HeckeWeil.Money.payRight _ _ _
                            (HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 q24) _ q68
                          have q70 := HeckeWeil.Money.payLeft _ _ _
                            (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q29 + q31) _ q69
                          have q71 := HeckeWeil.Money.payRight _ _ _ q61 _ (HeckeWeil.Money.payLeft _ _ _ q38 _ q70)
                          have q72 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q23 100)
                          have q73 := HeckeWeil.Money.payLe _ _ _ _ _ _
                            (@HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 100 _ _ q24 q66) q71 q72
                          have q74 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q62 q66 q67) q73
                          have q75 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q47 q54) q74
                          have q76 := HeckeWeil.Money.payRight _ _ _
                            (HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 q24 + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q26) _
                            (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q31 q29
                            (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q29))
                          have q77 := HeckeWeil.Money.payRight _ _ _ q61 _ (HeckeWeil.Money.payLeft _ _ _ q38 _ q76)
                          let q78 := HeckeWeil.Money.scale 0 q29
                          have q79 := HeckeWeil.Money.payLeft _ _ _ q38 _ (HeckeWeil.Money.payLeft _ _ _ (q78 + q31) _ q69)
                          have q80 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q61 _ q79)
                          have q81 := HeckeWeil.Money.payLe _ _ _ _ _ _ q77 q80 (@HeckeWeil.Money.weakenEq q29 _ (@Real.log_inv q25))
                          have q82 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                          have q83 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q82
                          have q84 := HeckeWeil.Money.payLeft _ _ _ q60 _ (HeckeWeil.Money.payLeft _ _ _ q9 _ q83)
                          let q85 := q27 + (q78 + q31)
                          let q86 := q85 + q38
                          let q87 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q9
                          let q88 := q87 + q60
                          let q89 := q88 + q86
                          have q90 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q89 (q61 + q86) 1
                            (HeckeWeil.Money.payLeft _ _ _ q86 _ q84)
                          have q91 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                          have q92 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q91
                          have q93 := HeckeWeil.Money.payLeft _ _ _ q60 _ (HeckeWeil.Money.payLeft _ _ _ q9 _ q92)
                          have q94 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q89
                            (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q9 + q60 + q86)
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q86 _ q93)
                          have q95 := HeckeWeil.Money.payLe _ _ _ _ _ _ q90 q94 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                          have q96 := HeckeWeil.Money.payRight _ _ _ q85 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q37 _ q35 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q36 _
                            (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                          have q97 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q86 _ q93) (HeckeWeil.Money.payRight _ _ _ q88 _ q96) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                          have q98 := HeckeWeil.Money.payRight _ _ _ q87 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q51 _ q59 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q50 _
                            (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                          let q99 := q35 + (q36 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                          let q100 := q85 + q99
                          have q101 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) (HeckeWeil.Money.payLeft _ _ _ q100 _ q98) (HeckeWeil.Money.flipEq _ _ Real.log_one)
                          have q102 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q81 q95) (HeckeWeil.Money.stepLL _ _ _ q97 q101)
                          let q103 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1) + q50
                          let q104 := q103 + q59
                          have q105 := HeckeWeil.Money.payLeaf 0 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999244917375077893832460947921254352547290388889600 q7
                          have q106 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q105
                          have q107 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q106
                          have q108 := HeckeWeil.Money.payLeft _ _ _ q100 _ (HeckeWeil.Money.payLeft _ _ _ q104 _ q107)
                          have q109 := HeckeWeil.Money.payLeft _ _ _ q99 _
                            (@HeckeWeil.Money.payRight 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999244917375077893832460947921254352547290388889600 _ _ q27 q30
                            (@HeckeWeil.Money.payRight 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999244917375077893832460947921254352547290388889600 q31 _ q78 q30
                            (@HeckeWeil.Money.payLeaf 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999244917375077893832460947921254352547290388889600 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999244917375077893832460947921254352547290388889600 q30)))
                          let q110 := HeckeWeil.Money.scale 0 q7
                          let q111 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q110) + q104
                          have q112 := HeckeWeil.Money.NormLemma.ticomm q6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          have q113 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                          have q114 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q112 q113)
                          have q115 := HeckeWeil.Money.payLe _ _ _ _ _ _ q108 (HeckeWeil.Money.payRight _ _ _ q111 _ q109) q114
                          let q116 := q27 + (q78 + HeckeWeil.Money.scale 169460618726627354804760554501020569305087999999999999999999999999999999999999999999999999999999998489834750155787664921895842508705094580777779200 q30)
                          have q117 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                          have q118 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log q6) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q34 _ q117)
                          have q119 := HeckeWeil.Money.payRight _ _ _ q111 _ (HeckeWeil.Money.payRight _ _ _ q116 _ q118)
                          have q120 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log q6)
                          have q121 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q120
                          have q122 := HeckeWeil.Money.payRight _ _ _ q116 _ (HeckeWeil.Money.payRight _ _ _ q35 _ q121)
                          have q123 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q119 (HeckeWeil.Money.payRight _ _ _ q111 _ q122)
                          have q124 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q33
                          have q125 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q124
                          have q126 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log q6) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q125
                          have q127 := HeckeWeil.Money.payRight _ _ _ q111 _ (HeckeWeil.Money.payRight _ _ _ q116 _ q126)
                          have q136 := fun (q128 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q129 : HeckeWeil.Money.scale 10000 (Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q131 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                            (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q128 :);
                            have q132 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                            (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q129 :); have q135 := (fun (q130 : Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q133 := (HeckeWeil.Money.stepTL _ _ _ q132 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                            (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q130) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q131 q133) :) :); (HeckeWeil.Money.refuteLe _ _ q135 :)
                          have q137 := HeckeWeil.Money.protectCut _ q136 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                          have q138 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                          have q139 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                            (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                            (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                          have q140 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q139
                          have q141 := HeckeWeil.Money.NormLemma.tr _ _ _ q140 (@HeckeWeil.Money.NormLemma.ti1' _)
                          have q142 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q141
                          have q143 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q142) (HeckeWeil.Money.NormLemma.rr q6)
                          have q144 := HeckeWeil.Money.Translate.yes _ _ q143 (Param.t_big u)
                          have q145 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q144
                          have q146 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q137 q145)
                          have q147 := HeckeWeil.Money.payLe _ _ _ _ _ _ q123 q127 (HeckeWeil.Money.flipEq _ _ q146)
                          have q148 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0))
                          have q149 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q110 _ q148)
                          let q150 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q33
                          let q151 := q116 + (q150 + (HeckeWeil.Money.scale 0 (Real.log q6) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))
                          have q152 := HeckeWeil.Money.payLeft _ _ _ q151 _ (HeckeWeil.Money.payLeft _ _ _ q104 _ q149)
                          let q153 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q110
                          let q154 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q153 + q104 + q151
                          have q155 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q154 (q111 + q151) (Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0)) q152
                          have q156 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
                          have q157 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q156
                          have q158 := HeckeWeil.Money.payLeft _ _ _ q104 _ (HeckeWeil.Money.payLeft _ _ _ q153 _ q157)
                          let q159 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q153
                          let q160 := q159 + q104
                          have q161 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q154 (q160 + q151) 1
                            (HeckeWeil.Money.payLeft _ _ _ q151 _ q158)
                          have q162 := HeckeWeil.Money.payLt _ _ _ _ _ _ q155 q161 HeckeWeil.Money.LogConst.upper
                          have q163 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log (Real.exp
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                          have q164 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log q6)) _ q163
                          have q165 := HeckeWeil.Money.payRight _ _ _ q116 _ (HeckeWeil.Money.payRight _ _ _ q150 _ q164)
                          have q166 := HeckeWeil.Money.payRight _ _ _ q160 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q116 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q37 q150 _
                            (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q36 _ _ q120)))
                          have q167 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q160 _ q165) q166 (@HeckeWeil.Money.DB.logPosLe _ q6 (@Real.exp_pos _) q144)
                          have q168 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q115 q147) (HeckeWeil.Money.stepTL _ _ _ q162 q167)
                          let q169 := q150 + q37
                          have q170 := HeckeWeil.Money.payLeft _ _ _ q169 _
                            (@HeckeWeil.Money.payRight 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999244917375077893832460947921254352547290388889600 _ _ q27 q30
                            (@HeckeWeil.Money.payRight 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999244917375077893832460947921254352547290388889600 q31 _ q78 q30
                            (@HeckeWeil.Money.payLeaf 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999244917375077893832460947921254352547290388889600 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999244917375077893832460947921254352547290388889600 q30)))
                          have q171 := HeckeWeil.Money.payRight _ _ _ q159 _
                            (@HeckeWeil.Money.payRight 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999244917375077893832460947921254352547290388889600 q59 _ q103 q12
                            (@HeckeWeil.Money.payLeft 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999244917375077893832460947921254352547290388889600 _ q13 q56 q12
                            (@HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788710400 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999244917375077893832460947921254352547290388889600 q12)))
                          let q172 := q85 + q169
                          have q173 := HeckeWeil.Money.DB.rpPos _ q6 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                          have q174 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q6)
                          have q175 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q174
                          have q176 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q175
                          have q177 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q11) q176
                          have q178 := HeckeWeil.Money.Translate.yes _ _ q177 (Param.r_eq u)
                          have q179 := HeckeWeil.Money.DB.logPosLe _ _ q173 (HeckeWeil.Money.flipEq _ _ q178)
                          have q180 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q160 _ q170) (HeckeWeil.Money.payLeft _ _ _ q172 _ q171) q179
                          have q181 := HeckeWeil.Money.payLeaf 0 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999244917375077893832460947921254352547290388887867 q7
                          have q182 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q181
                          have q183 := HeckeWeil.Money.payRight _ _ _
                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q182
                          have q184 := HeckeWeil.Money.payLeft _ _ _ (q103 + (q13 + q56)) _ q183
                          have q185 := HeckeWeil.Money.payLt _ _ _ _ _ _
                            (@HeckeWeil.Money.payZero 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999244917375077893832460947921254352547290388887867 _)
                            (HeckeWeil.Money.payLeft _ _ _ q172 _ q184) (HeckeWeil.Money.DB.mulPP _ _ q137 q145)
                          let q186 := HeckeWeil.Money.scale 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999244917375077893832460947921254352547290388887867 q7
                          let q187 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 0 (Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0)) + q186)
                          have q188 := HeckeWeil.Money.payRight _ _ _ q187 _
                            (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q18 _ q103 q16
                            (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q17 q56 q13 q16
                            (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q16)))
                          let q189 := q103 + q18
                          have q190 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0))
                          have q191 := HeckeWeil.Money.payRight _ _ _
                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q186 _ q190)
                          have q192 := HeckeWeil.Money.payLeft _ _ _ q172 _ (HeckeWeil.Money.payLeft _ _ _ q189 _ q191)
                          let q193 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q186) + q189
                          have q194 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1 (q187 + q189 + q172)
                            (q193 + q172) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q192
                          have q195 := HeckeWeil.Money.payLeft _ _ _ q169 _
                            (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q27 q29
                            (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q78 _ q31 q29
                            (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q29)))
                          have q196 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q194 (HeckeWeil.Money.payRight _ _ _ q193 _ q195)
                          have q197 := HeckeWeil.Money.stepTL _ _ _ q173 (HeckeWeil.Money.flipEq _ _ q178)
                          have q198 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q14) (HeckeWeil.Money.DB.evenPos _ 40 q197)
                          let q200 := HeckeWeil.Money.NormLemma.qp 1 0 * q14
                          let q201 := q200⁻¹
                          let q202 := q201 + q28
                          let q205 := HeckeWeil.Money.scale 2 q201
                          let q207 := HeckeWeil.Money.scale 2 q28
                          have q208 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q202 + HeckeWeil.Money.scale 2 q15) _ (@HeckeWeil.Money.payLeft 2 q205 _ q207 q201 (@HeckeWeil.Money.payLeaf 2 2 q201))
                          have q209 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q201) _ (HeckeWeil.Money.payLeaf 2 2 q28)
                          have q210 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q202 + HeckeWeil.Money.scale 2 q15) _ q209
                          let q212 := HeckeWeil.Money.scale 4 q28
                          have q213 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q202) _ (HeckeWeil.Money.payLeaf 0 2 q15)
                          have q214 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q201 + q212) _ q213
                          have q215 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q15) _ (HeckeWeil.Money.payLeaf 0 2 q202)
                          have q216 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q201 + q212) _ q215
                          let q218 := q205 + q212
                          let q219 := HeckeWeil.Money.scale 2 q202
                          let q220 := q219 + HeckeWeil.Money.scale 0 q15
                          have q221 := HeckeWeil.Money.payScale 1 2 (q218 + q220) (HeckeWeil.Money.scale 4 q201 + q212 + q220) q201 (@HeckeWeil.Money.payLeft 2 _ _ _ q201 (@HeckeWeil.Money.payLeft 2 q205 _ q212 q201
                            (@HeckeWeil.Money.payLeaf 2 2 q201)))
                          have q226 := fun (q199 : q202 = q202) (q203 : q15 < q202) (q204 : q205 ≤ q15) => have q211 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q202 (@HeckeWeil.Money.payLeft 2 _ _ _ q202
                            (@HeckeWeil.Money.payLeaf 0 2 q202))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q208 q210) (HeckeWeil.Money.weakenEq _ _ q199) :); have q217 := (HeckeWeil.Money.stepLT _ _ _ q211
                            (HeckeWeil.Money.payLt _ _ _ _ _ _ q214 q216 q203) :); have q222 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q221 (@HeckeWeil.Money.payRight 1 q220 _ q218 q15 (@HeckeWeil.Money.payRight 1 _ _ q219 q15
                            (@HeckeWeil.Money.payLeaf 0 1 q15))) q204 :); have q225 := (fun (q206 : q207 ≤ q15) => have q223 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q28
                            (@HeckeWeil.Money.payLeft 2 _ q218 _ q28 (@HeckeWeil.Money.payRight 2 q207 q212 q205 q28 (HeckeWeil.Money.payLeaf 2 2 q28)))) (@HeckeWeil.Money.payRight 1 _ _ _ q15 (@HeckeWeil.Money.payRight 1 _ _ q219 q15
                            (@HeckeWeil.Money.payLeaf 1 1 q15))) q206 :); have q224 := (HeckeWeil.Money.stepTL _ _ _ q217 (HeckeWeil.Money.stepLL _ _ _ q222 q223) :); (HeckeWeil.Money.crash _ q224 :) :);
                            (HeckeWeil.Money.refuteLe _ _ q225 :)
                          have q227 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q11) (HeckeWeil.Money.NormLemma.qp_nat 39)
                          have q228 := HeckeWeil.Money.NormLemma.tr _ _ _ q227 (HeckeWeil.Money.NormLemma.rpnat q11 39)
                          have q229 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q11 (Nat.cast (OfNat.ofNat (nat_lit 40)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 40) q228
                          have q230 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q229
                          have q231 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q11) (HeckeWeil.Money.NormLemma.qp_nat 99)
                          have q232 := HeckeWeil.Money.NormLemma.tr _ _ _ q231 (HeckeWeil.Money.NormLemma.rpnat q11 99)
                          have q233 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q11 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) q232
                          have q234 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q233 (HeckeWeil.Money.NormLemma.qp_nat 99)
                          have q235 := HeckeWeil.Money.NormLemma.tr _ _ _ q234 (HeckeWeil.Money.NormLemma.rpnat q23 99)
                          have q236 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 100))) :) _ (HeckeWeil.Money.Translate.rpowN (Param.P u) 100) q235
                          have q237 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q230) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q236)
                          have q238 := HeckeWeil.Money.Translate.r_le _ _ _ _ q237 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q229)
                          let q241 := Real.log q201
                          let q242 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q241
                          have q247 := fun (q240 : q242 ≤ q16) (q243 : 0 < q15) => have q246 := (fun (q244 : q15 < q205) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.Bridge.cmpLt _ q15 q16 (HeckeWeil.Money.Bridge.right q15) _ q205 q242
                            (@HeckeWeil.Money.Bridge.dyadic _ q201 q241 (@HeckeWeil.Money.Bridge.right q201) 1) q243 q244) q240 :); (HeckeWeil.Money.refuteLt _ _ q246 :)
                          let q249 := Real.log q200
                          have q253 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 1 1 q19)
                          have q254 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q16 + (HeckeWeil.Money.scale 1 q249 + HeckeWeil.Money.scale 1 q241)) _ q253
                          let q256 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 q19
                          have q257 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q249) _ (HeckeWeil.Money.payLeaf 0 1 q241)
                          have q258 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q16) _ q257
                          have q259 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q241) _ (HeckeWeil.Money.payLeaf 0 1 q249)
                          have q260 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q16) _ q259
                          have q261 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q256 _ q260)
                          have q263 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          have q264 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q19) _ q263
                          have q265 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q16 + (HeckeWeil.Money.scale 0 q249 + HeckeWeil.Money.scale 0 q241)) _ q264
                          have q266 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q16 + (HeckeWeil.Money.scale 0 q249 + HeckeWeil.Money.scale 0 q241)) _ q253
                          have q271 := fun (q248 : q249 = Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + q19) (q250 : q241 = -q249) (q251 : q16 = -q19) => have q255 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q254)
                            (@HeckeWeil.Money.payRight 1 _ _ _ q16 (@HeckeWeil.Money.payLeft 1 _ _ _ q16 (@HeckeWeil.Money.payLeaf 1 1 q16))) (HeckeWeil.Money.flipEq _ _ q251) :); have q262 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                            (HeckeWeil.Money.payRight _ _ _ q256 _ q258) q261 (@HeckeWeil.Money.weakenEq q241 _ q250) :); have q267 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q265 q266)
                            (@HeckeWeil.Money.payRight 1 _ _ _ q249 q260) (@HeckeWeil.Money.flipEq q249 _ q248) :); have q270 := (fun (q252 : q16 < q242) => have q268 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                            (@HeckeWeil.Money.payRight 1 _ _ _ q16 (@HeckeWeil.Money.payLeft 1 _ _ _ q16 (@HeckeWeil.Money.payLeaf 1 1 q16))) (@HeckeWeil.Money.payPlus 1 _ _ _ _ q241 (@HeckeWeil.Money.payScale 1 1 _ _ _
                            (@HeckeWeil.Money.payLeft 1 _ _ _ _ q264)) (@HeckeWeil.Money.payRight 1 _ _ _ q241 (@HeckeWeil.Money.payRight 1 _ _ _ q241 q257))) q252 :); have q269 := (HeckeWeil.Money.stepLT _ _ _
                            (HeckeWeil.Money.stepLL _ _ _ q255 q262) (HeckeWeil.Money.stepLT _ _ _ q267 q268) :); (HeckeWeil.Money.crash _ q269 :) :); (HeckeWeil.Money.refuteLt _ _ q270 :)
                          have q272 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 q14) (HeckeWeil.Money.DB.evenPos _ 40 q197)
                          have q273 := HeckeWeil.Money.protectCut _ q271 (HeckeWeil.Money.DB.mulLogP _ _ q272) (Real.log_inv q200) (Real.log_inv q14)
                          let q277 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0)) + q186
                          have q278 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
                          have q279 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q278
                          have q280 := HeckeWeil.Money.payLeft _ _ _ q189 _ (HeckeWeil.Money.payLeft _ _ _ q277 _ q279)
                          let q281 := q32 + q169
                          have q282 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ q33 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q169 q32 q33
                            (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q150 q37 q33 q125))) (HeckeWeil.Money.payLeft _ _ _ q281 _ q280)
                          have q283 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 75482795759870253719299608918944551738015744
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          have q284 := HeckeWeil.Money.payRight _ _ _
                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q186 _ q283)
                          have q285 := HeckeWeil.Money.payLeft _ _ _ q281 _ (HeckeWeil.Money.payLeft _ _ _ q189 _ q284)
                          let q286 := q193 + q281
                          have q287 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q286
                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q277 + q189 + q281) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q285
                          have q288 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q282 (HeckeWeil.Money.payNeg _ _ _ _ q287)
                          let q289 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q277 + q189
                          let q290 := q32 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q34 + q37)
                          have q291 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q289 + q290) q286 (q33 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q288
                          have q292 := HeckeWeil.Money.payLeaf 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999244917375077893832460947921254352547290388887867 1733 q7
                          have q293 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q292
                          have q294 := HeckeWeil.Money.payRight _ _ _
                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q293
                          have q295 := HeckeWeil.Money.payLeft _ _ _ q290 _ (HeckeWeil.Money.payLeft _ _ _ q189 _ q294)
                          have q296 := HeckeWeil.Money.payLe _ _ _ _ _ _ q291 q295 (@HeckeWeil.Money.Bridge.tangent _ q7 q33 (@HeckeWeil.Money.Bridge.right q7) 128 (HeckeWeil.Money.DB.mulPP _ _ q137 q145))
                          have q297 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log 1)
                          have q298 := HeckeWeil.Money.payLeft _ _ _ q18 _ (HeckeWeil.Money.payLeft _ _ _ q50 _ q297)
                          let q299 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q8)
                          have q300 := HeckeWeil.Money.payLeft _ _ _ q290 _ (HeckeWeil.Money.payRight _ _ _ q299 _ q298)
                          let q301 := q51 + q18
                          have q302 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 1179418683747972714364056389358508620906496
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          have q303 := HeckeWeil.Money.payRight _ _ _
                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q8 _ q302)
                          have q304 := HeckeWeil.Money.payLeft _ _ _ q290 _ (HeckeWeil.Money.payLeft _ _ _ q301 _ q303)
                          let q305 := q10 + q301
                          have q306 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q299 + q301 + q290) (q305 + q290) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q304
                          have q307 := HeckeWeil.Money.payRight _ _ _ q305 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q38 q32 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q35 q37 _
                            (HeckeWeil.Money.payLeft _ _ _ q34 _ q117)))
                          have q308 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          have q320 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 177240000 q12) _ (HeckeWeil.Money.payLeaf 0 17724 q19)
                          let q321 := HeckeWeil.Money.scale 176531040 q7
                          have q322 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q321 _ q320)
                          let q323 := HeckeWeil.Money.scale 17724 q16 + HeckeWeil.Money.scale 1772400 q24
                          let q324 := HeckeWeil.Money.scale 17724 q26
                          let q325 := HeckeWeil.Money.scale 176531040 q30
                          let q326 := q324 + (HeckeWeil.Money.scale 17724 q29 + q325)
                          let q327 := q323 + q326
                          have q328 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payRight 708960 _ _ q321 q12
                            (@HeckeWeil.Money.payRight 708960 _ _ q40 q12 (@HeckeWeil.Money.payLeaf 177240000 708960 q12)))
                          have q329 := HeckeWeil.Money.payScale 17724 40 (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0)) + (q321 + (q40 + HeckeWeil.Money.scale 177240000 q12)) + q327) (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0)) + (q321 + (q40 + HeckeWeil.Money.scale 177948960 q12)) + q327) q12 (HeckeWeil.Money.payLeft _ _ _ q327 _ q328)
                          have q331 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 177948960 q12) _ (HeckeWeil.Money.payLeaf 0 17724 q19)
                          have q332 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q321 _ q331)
                          have q333 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q327 _ q332)
                          let q334 := HeckeWeil.Money.scale 17724 q19
                          let q335 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q321 + (q334 + HeckeWeil.Money.scale 177948960 q12))
                          have q336 := HeckeWeil.Money.payRight _ _ _ q335 _ (@HeckeWeil.Money.payLeft 17724 q323 _ q326 q16 (@HeckeWeil.Money.payLeft 17724 _ _ _ q16 (@HeckeWeil.Money.payLeaf 17724 17724 q16)))
                          have q338 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payRight 177240000 _ _ q321 q12
                            (@HeckeWeil.Money.payRight 177240000 _ _ q334 q12 (@HeckeWeil.Money.payLeaf 708960 177240000 q12)))
                          let q339 := HeckeWeil.Money.scale 35448 q16 + HeckeWeil.Money.scale 1772400 q24
                          let q340 := q339 + q326
                          let q341 := q334 + HeckeWeil.Money.scale 708960 q12
                          let q342 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q321 + q341)
                          have q343 := HeckeWeil.Money.payScale 1772400 100 (q342 + q340) (q335 + q340) q12 (HeckeWeil.Money.payLeft _ _ _ q340 _ q338)
                          have q344 := HeckeWeil.Money.payRight _ _ _ q342 _ (@HeckeWeil.Money.payLeft 1772400 q339 _ q326 q24 (@HeckeWeil.Money.payRight 1772400 _ _ _ q24 (@HeckeWeil.Money.payLeaf 1772400 1772400 q24)))
                          have q346 := HeckeWeil.Money.payRight _ _ _ q342 _ (@HeckeWeil.Money.payRight 17724 q326 _ q339 q26 (@HeckeWeil.Money.payLeft 17724 q324 _ _ q26 (@HeckeWeil.Money.payLeaf 17724 17724 q26)))
                          have q348 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35448 q26) _ (@HeckeWeil.Money.payLeft 17724 q78 _ q325 q29 (@HeckeWeil.Money.payLeaf 0 17724 q29))
                          have q349 := HeckeWeil.Money.payRight _ _ _ q342 _ (HeckeWeil.Money.payRight _ _ _ q339 _ q348)
                          have q350 := HeckeWeil.Money.payLeft _ _ _ (q78 + q325) _ (HeckeWeil.Money.payLeaf 17724 17724 q26)
                          have q351 := HeckeWeil.Money.payRight _ _ _ q342 _ (HeckeWeil.Money.payRight _ _ _ q339 _ q350)
                          let q355 := q324 + (q78 + q325)
                          let q356 := q339 + q355
                          have q357 := HeckeWeil.Money.payLeft _ _ _ q341 _ (HeckeWeil.Money.payLeaf 0 176531040 q7)
                          have q358 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q357
                          have q359 := HeckeWeil.Money.payRight _ _ _ q339 _ (@HeckeWeil.Money.payRight 176531040 _ _ q324 q30 (@HeckeWeil.Money.payRight 176531040 q325 _ q78 q30 (@HeckeWeil.Money.payLeaf 176531040 176531040 q30)))
                          let q360 := q110 + q341
                          let q361 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q360
                          let q363 := q339 + (q324 + (q78 + HeckeWeil.Money.scale 353062080 q30))
                          have q364 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 6931 1)
                          have q365 := HeckeWeil.Money.payLeft _ _ _ q363 _ (HeckeWeil.Money.payLeft _ _ _ q360 _ q364)
                          let q366 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q360 + q363
                          have q367 := HeckeWeil.Money.payScale 1 6931 q366 (q361 + q363) 1 q365
                          have q368 := HeckeWeil.Money.payLeaf 27724 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          have q369 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q368
                          have q370 := HeckeWeil.Money.payLeft _ _ _ q363 _ (HeckeWeil.Money.payLeft _ _ _ q360 _ q369)
                          have q371 := HeckeWeil.Money.payScale 1 10000 q366 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q360 + q363) (Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0)) q370
                          have q372 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payRight 176531040 q341 _ q110 q12
                            (@HeckeWeil.Money.payRight 176531040 _ _ q334 q12 (@HeckeWeil.Money.payLeaf 708960 176531040 q12)))
                          have q375 := HeckeWeil.Money.payZero 176531040 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q110 + (q334 + HeckeWeil.Money.scale 177240000 q12)) + q356)
                          have q376 := HeckeWeil.Money.payLeft _ _ _ (q334 + HeckeWeil.Money.scale 177240000 q12) _ (HeckeWeil.Money.payLeaf 0 176531040 q7)
                          have q377 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q376
                          have q379 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1772400 q24) _ (HeckeWeil.Money.payLeaf 17724 17724 q16)
                          let q380 := q321 + (q334 + HeckeWeil.Money.scale 177240000 q12)
                          let q381 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q380
                          have q382 := HeckeWeil.Money.payRight _ _ _ q381 _ (HeckeWeil.Money.payLeft _ _ _ q355 _ q379)
                          let q383 := q323 + q355
                          have q384 := HeckeWeil.Money.payLeaf 37724 17724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          have q385 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q384
                          have q386 := HeckeWeil.Money.payLeft _ _ _ q383 _ (HeckeWeil.Money.payLeft _ _ _ q380 _ q385)
                          let q387 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 55448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q380
                          have q388 := HeckeWeil.Money.payScale 17724 1 (q381 + q383) (q387 + q383) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q386
                          have q389 := HeckeWeil.Money.payRight _ _ _ q323 _ (@HeckeWeil.Money.payRight 17724 _ _ q324 q29 (@HeckeWeil.Money.payLeft 17724 q78 _ q325 q29 (@HeckeWeil.Money.payLeaf 0 17724 q29)))
                          have q390 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q388 (HeckeWeil.Money.payRight _ _ _ q387 _ q389)
                          have q391 := HeckeWeil.Money.payLeaf 27724 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          have q392 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q391
                          have q393 := HeckeWeil.Money.payLeft _ _ _ q327 _ (HeckeWeil.Money.payLeft _ _ _ q380 _ q392)
                          have q394 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q380 + q327) (q387 + q327) (Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0)) q393
                          have q400 := fun (q309 : q19 = HeckeWeil.Money.scale 40 q12) (q310 : q16 = -q19) (q311 : q24 = HeckeWeil.Money.scale 100 q12) (q312 : q26 = HeckeWeil.Money.scale 100 q24) (q313 : q29 = -q26) (q314 : q30 = q7)
                            (q315 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q316 : q30 ≤ q12) (q317 : 0 < q7) (q318 : q16 < HeckeWeil.Money.scale 1 (Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0)) + q29) => have q330 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q327 _ q322) q329 (HeckeWeil.Money.weakenEq _ _ q309) :);
                            have q337 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q333 q336 (HeckeWeil.Money.flipEq _ _ q310) :); have q345 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q343 q344 (HeckeWeil.Money.flipEq _ _ q311) :);
                            have q347 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 17724 100 _ _ q24 q344) q346 (HeckeWeil.Money.flipEq _ _ q312) :); have q352 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q349
                            (HeckeWeil.Money.payNeg _ _ _ _ q351) (@HeckeWeil.Money.weakenEq q29 _ q313) :); have q353 := (HeckeWeil.Money.stepLL _ _ _ q345 (HeckeWeil.Money.stepLL _ _ _ q347 q352) :);
                            have q354 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q330 q337) q353 :); have q362 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q356 _ q358)
                            (HeckeWeil.Money.payRight _ _ _ q361 _ q359) (HeckeWeil.Money.flipEq _ _ q314) :); have q373 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 176531040 q356 q363 _ q30 q359)
                            (HeckeWeil.Money.payLeft _ _ _ q356 _ q372) q316 :); have q374 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q367 q371 q315) q373 :); have q378 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q375
                            (HeckeWeil.Money.payLeft _ _ _ q356 _ q377) q317 :); have q399 := (fun (q319 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q395 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q394
                            (@HeckeWeil.Money.payLeft 6931 _ _ q327 _ (@HeckeWeil.Money.payLeft 6931 _ _ q380 _ q364)) q319 :); have q396 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q382 q390 q318) q395 :);
                            have q397 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q362 q374) (HeckeWeil.Money.stepTT _ _ _ q378 q396) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q354 q397) :) :);
                            (HeckeWeil.Money.refuteLt _ _ q399 :)
                          have q407 := fun (q5 : (¬(2 * Param.X u ^ 40)⁻¹ + (Param.P u ^ 100)⁻¹ ≤ (Param.X u ^ 40)⁻¹ :)) => have q239 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q238 q5) :);
                            have q274 := (HeckeWeil.Money.protectCut _ q226 (HeckeWeil.Money.NormLemma.rr q202) q239 (HeckeWeil.Money.protectCut _ q247 q273 q198) :); have q275 := (HeckeWeil.Money.Bridge.cmpLt _ _ _
                            (HeckeWeil.Money.Bridge.right q15) _ q207 _ (@HeckeWeil.Money.Bridge.dyadic _ q28 q29 (@HeckeWeil.Money.Bridge.right q28) 1) q198 q274 :); have q276 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                            (HeckeWeil.Money.payLeft _ _ _ q172 _ q188) q196 q275 :); have q401 := (HeckeWeil.Money.protectCut _ q400 (HeckeWeil.Money.DB.powLog q11 40) (Real.log_inv q14) (HeckeWeil.Money.DB.powLog q11 100)
                            (HeckeWeil.Money.DB.powLog q23 100) (Real.log_inv q25) (HeckeWeil.Money.DB.rpLog _ _ _ q112 q113) HeckeWeil.Money.LogConst.lower q179 (HeckeWeil.Money.DB.mulPP _ _ q137 q145) q275 :);
                            have q402 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                            (HeckeWeil.Money.Bridge.dyadic _ _ _ q308 2) HeckeWeil.Money.DB.onePos q401 :); have q403 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q300 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q306 q307) q402 :);
                            have q404 := (HeckeWeil.Money.stepTL _ _ _ q276 (HeckeWeil.Money.stepLL _ _ _ q296 q403) :); have q405 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q180 q185) q404 :);
                            have q406 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q75 q102) (HeckeWeil.Money.stepTT _ _ _ q168 q405) :); (HeckeWeil.Money.crash _ q406 :)
                          exact Eq.mpr q4 (Classical.byContradiction q407))) (fun _ => id)
  have ok : Often K (1 - 1/u.X) f :=
    hf.imp (sub_le_sub le_rfl (by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 : ℝ := Nat.cast (Param.r u)
                                   let q3 := q2 ^ 100
                                   let q4 := q3 ^ 100
                                   let q5 := HeckeWeil.Money.scale 100 (Real.log q3) + HeckeWeil.Money.scale 1 (Real.log q4)
                                   let q6 : ℝ := Nat.cast u.t
                                   let q7 := HeckeWeil.Money.scale 9999 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6))
                                   let q8 := q5 + (HeckeWeil.Money.scale 1 (Real.log q4⁻¹) + q7)
                                   let q9 := Real.log q2
                                   let q10 := Real.log q2⁻¹
                                   have q11 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q10) _ (HeckeWeil.Money.payLeaf 10000 1 q9)
                                   let q12 := HeckeWeil.Money.scale 9999 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6)
                                   have q13 := HeckeWeil.Money.payLeft _ _ _ q8 _ (HeckeWeil.Money.payRight _ _ _ q12 _ q11)
                                   have q14 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10001 q9) _ (HeckeWeil.Money.payLeaf 1 1 q10)
                                   have q15 := HeckeWeil.Money.payLeft _ _ _ q8 _ (HeckeWeil.Money.payRight _ _ _ q12 _ q14)
                                   have q16 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q13) q15 (HeckeWeil.Money.flipEq _ _ (Real.log_inv q2))
                                   have q17 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q10) _ (HeckeWeil.Money.payLeaf 1 10000 q9)
                                   have q18 := HeckeWeil.Money.payLeft _ _ _ q8 _ (HeckeWeil.Money.payRight _ _ _ q12 _ q17)
                                   let q19 := HeckeWeil.Money.scale 2 q10 + HeckeWeil.Money.scale 1 q9
                                   let q20 := q12 + q19
                                   have q21 := HeckeWeil.Money.payScale 100 100 (q20 + q8) (q12 + (HeckeWeil.Money.scale 2 q10 + HeckeWeil.Money.scale 10001 q9) + q8) q9 q18
                                   have q22 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log q4)) _ (HeckeWeil.Money.payLeaf 100 100 (Real.log q3))
                                   have q23 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log q4⁻¹) + q7) _ q22
                                   have q24 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q2 100)
                                   have q25 := HeckeWeil.Money.payLe _ _ _ _ _ _ q21 (HeckeWeil.Money.payRight _ _ _ q20 _ q23) q24
                                   have q26 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 (Real.log q3)) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log q4))
                                   have q27 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log q4⁻¹) + q7) _ q26
                                   have q28 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q3 100)
                                   have q29 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 100 _ _ _ (HeckeWeil.Money.payRight _ _ _ q20 _ q23)) (HeckeWeil.Money.payRight _ _ _ q20 _ q27) q28
                                   have q30 := HeckeWeil.Money.payLeft _ _ _ q7 _ (HeckeWeil.Money.payLeaf 0 1 (Real.log q4⁻¹))
                                   have q31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 (Real.log q3) + HeckeWeil.Money.scale 2 (Real.log q4)) _ q30
                                   have q32 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q20 _ q31) (@HeckeWeil.Money.payNeg 1 _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q20 _ (@HeckeWeil.Money.payLeft 1 q5 _ _ _ q26)))
                                     (@HeckeWeil.Money.weakenEq _ _ (@Real.log_inv q4))
                                   have q33 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q16 q25) (HeckeWeil.Money.stepLL _ _ _ q29 q32)
                                   let q34 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6)
                                   have q35 := HeckeWeil.Money.payLeaf 9999 9999 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6) :)
                                   have q36 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log q4⁻¹)) _ q35
                                   have q37 := HeckeWeil.Money.payRight _ _ _ (q34 + q19) _ (HeckeWeil.Money.payRight _ _ _ q5 _ q36)
                                   have q38 := HeckeWeil.Money.NormLemma.ticomm q6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                   have q39 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                   have q40 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q38 q39)
                                   have q41 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 9999 _ q20 _ _ (@HeckeWeil.Money.payLeft 9999 _ q12 q19 _ (@HeckeWeil.Money.payLeaf 0 9999 _))) q37 q40
                                   let q42 := q5 + (HeckeWeil.Money.scale 0 (Real.log q4⁻¹) + q7)
                                   have q43 := HeckeWeil.Money.payLeft _ _ _ q42 _ (@HeckeWeil.Money.payRight 9999 q19 _ q34 q9 (@HeckeWeil.Money.payRight 9999 _ _ _ q9 (@HeckeWeil.Money.payLeaf 1 9999 q9)))
                                   have q44 := HeckeWeil.Money.DB.rpPos _ q6 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                   have q45 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q6)
                                   have q46 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q45
                                   have q47 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q46
                                   have q48 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q47
                                   have q49 := HeckeWeil.Money.Translate.yes _ _ q48 (Param.r_eq u)
                                   have q50 := HeckeWeil.Money.DB.logPosLe _ _ q44 (HeckeWeil.Money.flipEq _ _ q49)
                                   have q51 := HeckeWeil.Money.stepLL _ _ _ q41 (HeckeWeil.Money.payLe _ _ _ _ _ _ q37 q43 q50)
                                   have q52 := HeckeWeil.Money.stepTL _ _ _ q44 (HeckeWeil.Money.flipEq _ _ q49)
                                   have q53 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q2) q52
                                   have q54 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                   have q55 := HeckeWeil.Money.NormLemma.tr _ _ _ q54 (HeckeWeil.Money.NormLemma.rpnat q2 99)
                                   have q56 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q2 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) q55
                                   have q57 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q56 (HeckeWeil.Money.NormLemma.qp_nat 99)
                                   have q58 := HeckeWeil.Money.NormLemma.tr _ _ _ q57 (HeckeWeil.Money.NormLemma.rpnat q3 99)
                                   have q59 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 100))) :) _ (HeckeWeil.Money.Translate.rpowN (Param.P u) 100) q58
                                   have q60 := HeckeWeil.Money.NormLemma.tr _ (1 * q2⁻¹) _ (HeckeWeil.Money.Translate.rdiv 1 (Param.X u)) (HeckeWeil.Money.NormLemma.ti1' (q2⁻¹))
                                   have q61 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q59) q60
                                   have q63 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 q9) _ (HeckeWeil.Money.payLeaf 1 1 q10)
                                   have q64 := HeckeWeil.Money.payLeft _ _ _ q42 _ (HeckeWeil.Money.payRight _ _ _ q34 _ q63)
                                   have q65 := HeckeWeil.Money.payRight _ _ _ (q34 + (HeckeWeil.Money.scale 1 q10 + HeckeWeil.Money.scale 10000 q9)) _ (@HeckeWeil.Money.payRight 1 _ _ q5 _ q30)
                                   have q75 := fun (q67 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q68 : HeckeWeil.Money.scale 10000 (Real.log
                                     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q70 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                     (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q67 :);
                                     have q71 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                     (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q68 :); have q74 := (fun (q69 : Real.log
                                     (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q72 := (HeckeWeil.Money.stepTL _ _ _ q71 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                     (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q69) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q70 q72) :) :); (HeckeWeil.Money.refuteLe _ _ q74 :)
                                   have q76 := HeckeWeil.Money.protectCut _ q75 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                   have q77 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                   have q78 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                                     (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                   have q79 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q78
                                   have q80 := HeckeWeil.Money.NormLemma.tr _ _ _ q79 (@HeckeWeil.Money.NormLemma.ti1' _)
                                   have q81 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q80
                                   have q82 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q81) (HeckeWeil.Money.NormLemma.rr q6)
                                   have q83 := HeckeWeil.Money.Translate.yes _ _ q82 (Param.t_big u)
                                   have q84 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q83
                                   have q85 := HeckeWeil.Money.payZero 9999 (q34 + (HeckeWeil.Money.scale 1 q10 + HeckeWeil.Money.scale 10000 q9) + q8)
                                   have q86 := HeckeWeil.Money.payLeaf 0 9999 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6)
                                   have q87 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q10 + HeckeWeil.Money.scale 10000 q9) _ q86
                                   have q88 := HeckeWeil.Money.payLt _ _ _ _ _ _ q85 (HeckeWeil.Money.payLeft _ _ _ q8 _ q87) (HeckeWeil.Money.DB.mulPP _ _ q76 q84)
                                   have q91 := fun (q1 : (¬(Param.P u ^ 100)⁻¹ ≤ 1 / Param.X u :)) => have q62 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q61 q1) :);
                                     have q66 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q64 q65 (HeckeWeil.Money.DB.logPosLt _ _ q53 q62) :); have q89 := (HeckeWeil.Money.stepLT _ _ _ q51 (HeckeWeil.Money.stepTT _ _ _ q66 q88) :);
                                     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q33 q89) :)
                                   exact Classical.byContradiction q91))) (fun _ => id)
  obtain ⟨s,hs,hs'⟩ := ev
  refine ⟨s,?_,?_⟩
  · rw [Nat.card_eq_fintype_card, NumberField.Embeddings.card, mul_comm]
    exact (inv_mul_le_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                have q3 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                have q4 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u))
                                have q5 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                                have q6 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q5
                                have q7 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q6
                                have q8 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q4 q7) (Param.r_eq u)
                                have q9 := HeckeWeil.Money.stepTL _ _ _ q3 (HeckeWeil.Money.flipEq _ _ q8)
                                let q11 : ℝ := Nat.cast (Param.r u) ^ 40
                                have q15 := fun (q10 : q11 ≤ 0) => have q14 := (fun (q12 : @LT.lt ℝ _ 0 (Nat.cast (Param.r u))) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.evenPos _ 40 q12) q10 :);
                                  (HeckeWeil.Money.refuteLt _ _ q14 :)
                                have q20 := fun (q16 : HeckeWeil.Money.NormLemma.qp 1 0 * q11 ≤ 0) => have q19 := (fun (q17 : 0 < q11) => have q18 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 q11) q17 :);
                                  (HeckeWeil.Money.absurdLt _ _ q18 q16 :) :); (HeckeWeil.Money.refuteLt _ _ q19 :)
                                have q21 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q4 (HeckeWeil.Money.NormLemma.qp_nat 39)
                                have q22 := HeckeWeil.Money.NormLemma.rpnat (Nat.cast (Param.r u)) 39
                                have q23 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u)) (Nat.cast (OfNat.ofNat (nat_lit 40)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 40)
                                  (HeckeWeil.Money.NormLemma.tr _ _ _ q21 q22)
                                have q24 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q23
                                have q25 := HeckeWeil.Money.Translate.r_lt _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q24
                                have q28 := fun (q1 : (¬0 < 2 * Param.X u ^ 40 :)) => have q26 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q25 q1) :); have q27 := (HeckeWeil.Money.protectCut _ q15
                                  (HeckeWeil.Money.protectCut _ q20 q26) :); (HeckeWeil.Money.badPair _ _ q9 q27 :)
                                exact Classical.byContradiction q28))).mp hs
  · intro w hw
    obtain ⟨e,rfl⟩ := padRes_surjective _ _ w
    obtain ⟨s',hs,hh⟩ := branches ok e
    exact ⟨s',hs, fun σ hσ => vertical_res e σ ▸
      h e σ (hs' e hw).1 (hs' e hw).2 (hh _ hσ)⟩

end OAI.NumberTheory.ShaFiniteness.Spec
