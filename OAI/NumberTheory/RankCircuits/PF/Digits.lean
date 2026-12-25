-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.PF.Rules

/-!
# Multiplicity queries

Splitting local masks into binary digits, analogous to
`OAI.NumberTheory.RankCircuits.Modular.Digits`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

/-- Binary place. -/
def byte (a i : ℕ) := a / 2^i % 2

lemma byte_sum {a n : ℕ} (ha : a ≤ 2^n) :
    a = ∑ i : Fin (n+1), 2^i.val * byte a i.val := by
  induction n generalizing a with
  | zero => interval_cases a <;> simp [byte]
  | succ n ih =>
    rw [pow_succ] at ha
    have h := ih (a := a/2) (by omega)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, byte, pow_succ', pow_zero, Nat.div_one, one_mul,
      mul_assoc, ← Nat.div_div_eq_div_mul, ← Finset.mul_sum]
    unfold byte at h
    rw [← h]
    omega

lemma box_digits [Fintype S] [Nonempty S] [DecidableEq S]
    {L : Layout S X} {g : X → ℕ} {n : ℕ} (hg : L.Pure g) (ha : ∀ x, g x ≤ 2^n) :
    ∃ (d : (S → Fin (n+1)) → ℕ) (f : (S → Fin (n+1)) → X → ℕ),
      (∀ i, Box L (f i)) ∧
      ∀ x, g x = ∑ i, d i * f i x := by
  obtain ⟨G,hG,b,e⟩ := bounded_factors hg ha
  refine ⟨fun i => ∏ s, 2^(i s).val, fun i x => ∏ s, byte (G s x) (i s).val, ?_, ?_⟩

  · intro i
    refine ⟨Layout.pure_prod (fun s _ => ((hG s).then_apply (fun z => byte z _)).pure),
      fun x => Finset.prod_le_one' (fun _ _ => by unfold byte; omega)⟩
  intro x
  rw [e, Finset.prod_congr rfl (fun i _ => byte_sum (b i x)), Fintype.prod_sum]
  simp [Finset.prod_mul_distrib]

variable [Fintype V] [Nonempty V]

lemma Market.quote_many {M : Layout V A} {b : ℝ}
    {I : Type} [Fintype I] {u : I → A → UnitAddCircle} {n e : ℕ}
    (hd : Fintype.card I ≤ (n+1)^e) (h : ∀ i, P.Quote M (u i) b) :
    P.Quote M (fun a => ∑ i, u i a) (b + P.spread * e * log (n+1)) := by
  have he : fmt I ≤ e * log (n+1) := by
    rw [← Real.log_pow, fmt, Nat.card_eq_fintype_card]
    rcases Nat.eq_zero_or_pos (Fintype.card I) with hc|hc
    · simpa [hc] using Real.log_nonneg (show (1:ℝ) ≤ (n+1)^e from one_le_pow₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                   have qq2 := @Cash.Rules.natNonneg ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) n
                                                                                   have qq6 := fun (qq1 : @Not (@LE.le ℝ _ 1 (Nat.cast n + 1))) => have qq3 : (0 : ℝ) ≤ (Nat.cast n) := (qq2 :);
                                                                                     have qq4 : ((Nat.cast n + 1) : ℝ) < 1 := ((not_le.mp qq1) :); (lt_irrefl _ (by linear_combination qq3 + qq4 : (0 : ℝ) < 0) :)
                                                                                   exact Classical.byContradiction qq6)))
    exact Real.log_le_log (by (set_option backward.isDefEq.respectTransparency false in
                               rename_i qqi1
                               let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               have qq3 := @Cash.Proof.normAtom ℝ qq2 (Nat.cast (Fintype.card I))
                               have qq4 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Nat.cast (Fintype.card I)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have qq5 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (Fintype.card I)) 1 Cash.Proof.eps))
                               have qq6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) (Cash.Proof.normNeg _ _ _ qq3 qq4) qq5
                               have qq8 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                               have qq9 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ qq2) (@Cash.Proof.normOne ℝ qq2) qq8
                               have qq10 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have qq11 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ qq9 qq10
                               have qq12 := Cash.Proof.normSub _ _ _ _ _ qq3 qq11 (@Cash.Proof.ajs ℝ _ _ _)
                               have qq13 := @Cash.Proof.sendGap ℝ qq2 ℕ (Cash.embeddingNat ℝ) 0 (Fintype.card I) rfl hc
                               have qq14 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ qq12 qq13) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ qq10 (@Cash.Proof.azl ℝ _ _))
                               have qq15 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Nat.cast (Fintype.card I)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have qq17 := fun (qq1 : @Not (@LT.lt ℝ _ 0 (Nat.cast (Fintype.card I)))) => have qq7 := (@Cash.Proof.certify _ qq2 Cash.Proof.Kind.ge _ _ _ qq6 (Cash.Proof.negLT _ _ _ qq1) :);
                                 have qq16 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq7 qq14 qq15 :); (Cash.Proof.hfalse qq16 :)
                               exact Classical.byContradiction qq17)) (by exact_mod_cast hd)
  refine (quote_sum (card_le_bits _) h).mono ?_
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := fee P
   let qq3 := log (Nat.cast n + 1)
   let qq4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have qq5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq6 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 Cash.Proof.eps))
   have qq7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq5 qq6
   have qq8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq7 (@fee_pos V S P)
   have qq11 := fun (qq9 : 0 < (log 2)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq4)
     (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) qq9
   have qq13 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (log 2)) qq13
   have qq15 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))
   have qq16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) qq14 qq15
   have qq18 := fun (qq12 : log 2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq16 qq12
   have qq19 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq4 (log 2)))
   have qq21 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (log 2)) qq5 (@Cash.Proof.azr ℝ _ _)) log2pos
   have qq24 := fun (qq20 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq20 qq22 qq21)
   have qq25 := Or.resolve_right (Or.imp qq11 qq18 (And.left qq19)) qq24
   have qq26 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)
   have qq27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq26) rfl
   have qq28 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre qq3 1 Cash.Proof.eps)
   have qq29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast e) _ _ _ 1 qq28) (@Eq.refl Bool true)
   have qq30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (Nat.cast e)) (@Cash.Proof.normAtom ℝ qq4 qq3) qq29
   let qq31 := Cash.Proof.pre (fmt I) 1 Cash.Proof.eps
   have qq32 := @Cash.Proof.cLeaf ℝ qq4 qq31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (fmt I)) qq32
   have qq34 := Cash.Proof.normSub _ _ _ _ _ qq30 qq33 (@Cash.Proof.aj ℝ _ _ _)
   have qq35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq34 he
   let qq36 := Cash.Proof.pre (Nat.cast e) 1 (Cash.Proof.pre qq3 1 Cash.Proof.eps)
   have qq37 := Cash.Proof.preL ((log 2)⁻¹) _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq36)
   have qq38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq37) (@Eq.refl Bool true)
   have qq39 := Cash.Proof.preL ((log 2)⁻¹) _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq31)
   have qq40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq39) (@Eq.refl Bool true)
   have qq41 := Cash.Proof.mulR _ _ _ _ _ _ qq38 qq40 (@Cash.Proof.ajs ℝ _ _ _)
   have qq42 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq8 qq25 qq27) qq35 qq41
   have qq45 := fun (qq43 : log 2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq16 qq43
   have qq47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (log 2) _ _ _ 1 qq26) rfl
   have qq48 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (log 2)) (@Cash.Proof.normAtom ℝ qq4 ((log 2)⁻¹)) qq47
   have qq49 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (log 2) 1 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq4) (Cash.Proof.normNeg _ _ _ qq48 qq49) (@Cash.Proof.aj ℝ _ _ _)
   have qq52 := fun (qq46 : log 2 * (log 2)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq50 qq46
   have qq55 := fun (qq53 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ _ _ _ qq53 qq22 qq21)
   have qq56 := Or.resolve_left (Or.imp qq45 qq52 (And.right (And.right qq19))) qq55
   have qq57 := Cash.Proof.preB ((log 2)⁻¹) _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq4 qq36)
   have qq58 := @Cash.Proof.preL ℝ _ (log 2) (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps) (Cash.Proof.pre (log 2)⁻¹ 1 qq36) (Cash.Proof.pre (log 2)⁻¹ 2 qq36) 1 qq57
   have qq59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR qq2 _ _ _ 1 qq58) (@Eq.refl Bool true)
   let qq60 := Cash.Proof.pre qq2 1 (Cash.Proof.pre (log 2)⁻¹ 1 qq36)
   have qq61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq60) (@Eq.refl Bool true)
   let qq62 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq60
   let qq63 := Cash.Proof.pre qq2 1 (Cash.Proof.pre (log 2) 1 (Cash.Proof.pre (log 2)⁻¹ 2 qq36))
   let qq64 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq63
   have qq65 := Cash.Proof.mulL _ _ _ _ _ _ qq61 qq59 (@Cash.Proof.aj ℝ qq4 qq62 qq64)
   have qq66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq60) (@Eq.refl Bool true)
   have qq67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq63) (@Eq.refl Bool true)
   let qq68 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq60
   let qq69 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq63
   have qq70 := Cash.Proof.mulL _ _ _ _ _ _ qq66 qq67 (@Cash.Proof.aj ℝ qq4 qq68 qq69)
   have qq71 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ qq56 qq65) qq70
   have qq72 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq31) rfl
   have qq73 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 2) (@Cash.Proof.normAtom ℝ qq4 (fmt I)) qq72
   let qq74 : ℝ := Cash.Proof.pre (Nat.cast (bits I)) 1 Cash.Proof.eps
   have qq75 := Cash.Proof.preR (log 2) _ _ _ 1 (@Cash.Proof.epsR ℝ qq4 qq74)
   have qq76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq75 rfl
   have qq77 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (Nat.cast (bits I))) (@Cash.Proof.normAtom ℝ qq4 (log 2)) qq76
   let qq78 := Cash.Proof.pre (log 2) 1 qq74
   have qq79 := @Cash.Proof.cLeaf ℝ qq4 qq78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq80 := Cash.Proof.normSub _ _ _ _ _ qq73 (Cash.Proof.normNeg _ _ _ qq77 qq79) (@Cash.Proof.aj ℝ _ _ _)
   have qq81 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq80 (bits_le I)
   have qq82 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq31) rfl
   have qq83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq78) (@Eq.refl Bool true)
   have qq84 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq31) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq78)
   have qq85 := Cash.Proof.hmul _ _ _ _ _ qq81 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq82 qq83 qq84)
   have qq86 := Cash.Proof.preL ((log 2)⁻¹) _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq74)
   have qq87 := Cash.Proof.preL qq2 _ _ _ 1 (Cash.Proof.preR (log 2) _ _ _ 1 qq86)
   have qq88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) qq87 rfl
   have qq89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq39) rfl
   let qq90 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 (Cash.Proof.pre (log 2)⁻¹ 1 qq31))
   let qq91 := Cash.Proof.pre qq2 1 (Cash.Proof.pre (log 2) 1 (Cash.Proof.pre (log 2)⁻¹ 1 qq74))
   let qq92 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq91
   have qq93 := Cash.Proof.mulR _ _ _ _ _ _ qq89 qq88 (@Cash.Proof.ajs ℝ qq4 qq90 qq92)
   have qq94 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq8 qq25 qq27) qq85 qq93
   have qq95 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq74)
   have qq96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq95 rfl
   have qq97 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) (@Cash.Proof.normAtom ℝ qq4 (Nat.cast (bits I))) qq96
   let qq98 := Cash.Proof.pre qq2 1 qq74
   have qq99 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq98)
   have qq100 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 b) qq97 qq99
   have qq101 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre qq2 1 Cash.Proof.eps)
   have qq102 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq101 rfl
   have qq103 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 2) (@Cash.Proof.normAtom ℝ qq4 qq2) qq102
   have qq104 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq26) rfl
   have qq105 := Cash.Proof.normMul _ _ _ _ _ qq103 (@Cash.Proof.normAtom ℝ qq4 ((log 2)⁻¹)) qq104
   have qq106 := Eq.trans (@Cash.Rules.div_rule ℝ qq4 (2 * qq2) (log 2)) qq105
   have qq107 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre (Nat.cast e) 1 Cash.Proof.eps)
   have qq108 := Cash.Proof.preL qq2 _ _ _ 1 (Cash.Proof.preL ((log 2)⁻¹) _ _ _ 1 qq107)
   have qq109 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq108 (@Eq.refl Bool true)
   have qq110 := Cash.Proof.normMul _ _ _ _ _ qq106 (@Cash.Proof.normAtom ℝ qq4 (Nat.cast e)) qq109
   have qq111 := Cash.Proof.preL ((log 2)⁻¹) _ _ _ 1 (Cash.Proof.preL (Nat.cast e) _ _ _ 1 qq28)
   have qq112 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq111) (@Eq.refl Bool true)
   have qq113 := Cash.Proof.normMul (spread P * Nat.cast e) _ _ _ _ qq110 (@Cash.Proof.normAtom ℝ qq4 qq3) qq112
   have qq114 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 b) qq113 (@Cash.Proof.ajs ℝ _ _ _)
   have qq115 := @Cash.Proof.cLeaf ℝ qq4 qq60 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq116 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq117 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq60
   have qq118 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ qq60) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) qq117 (Cash.Proof.leaf ⟨0, 1, 0⟩
     (Cash.Proof.pre b 1 Cash.Proof.eps)) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq115 qq116 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq119 := Cash.Proof.normSub _ _ _ _ _ qq100 (Cash.Proof.normNeg _ _ _ qq114 qq118) (@Cash.Proof.right1 ℝ _ qq117 _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ qq116 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ qq117 _))
   have qq121 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq60) rfl
   have qq122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq98) (@Eq.refl Bool true)
   let qq123 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq98
   have qq124 := Cash.Proof.mulL _ _ _ _ _ _ qq121 qq122 (@Cash.Proof.aj ℝ qq4 qq68 qq123)
   have qq127 := @Cash.Proof.aLeaf ℝ qq4 qq60 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let qq128 := Cash.Proof.node qq90 qq117
   have qq129 := @Cash.Proof.right1 ℝ _ qq90 qq68 qq68 qq117 qq128 qq127 (@Cash.Proof.aj ℝ qq4 qq90 qq117)
   have qq130 := Cash.Proof.right1 _ _ _ _ _ qq129 (@Cash.Proof.aj ℝ qq4 qq92 qq128)
   have qq131 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq92 qq128) (Cash.Proof.node qq123 qq69)
   have qq132 := Cash.Proof.both _ _ _ _ _ _ _ qq130 (@Cash.Proof.ajs ℝ qq4 qq69 qq123) qq131
   have qq134 := Cash.Proof.preR qq2 _ _ _ 1 (Cash.Proof.preL (log 2) _ _ _ 1 qq86)
   have qq135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) qq134 (@Eq.refl Bool true)
   let qq136 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq91
   have qq137 := Cash.Proof.mulR _ _ _ _ _ _ qq59 qq135 (@Cash.Proof.ajs ℝ qq4 qq64 qq136)
   have qq138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ qq4 qq98) (@Eq.refl Bool true)
   let qq139 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq98
   have qq140 := Cash.Proof.mulR _ _ _ _ _ _ qq61 qq138 (@Cash.Proof.aj ℝ qq4 qq62 qq139)
   have qq141 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq136 qq62) (Cash.Proof.node qq139 qq64)
   have qq142 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq4 qq62 qq136) (@Cash.Proof.aj ℝ qq4 qq139 qq64) qq141
   have qq143 := Cash.Proof.heqMul _ _ _ qq56 (Cash.Proof.mulL _ _ _ _ _ _ qq140 qq137 qq142)
   have qq144 := @Cash.Proof.cLeaf ℝ qq4 qq98 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have qq145 := @Cash.Proof.cLeaf ℝ qq4 qq63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq146 := @Cash.Proof.both ℝ _ qq123 qq69 qq139 qq64 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq144 qq145 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq147 := @Cash.Proof.cLeaf ℝ qq4 qq91 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have qq148 := @Cash.Proof.aLeaf ℝ qq4 qq60 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq149 := Cash.Proof.node qq90 qq68
   have qq150 := @Cash.Proof.left1 ℝ _ qq90 qq117 qq62 qq68 qq149 qq148 (@Cash.Proof.aj ℝ qq4 qq90 qq68)
   have qq151 := Cash.Proof.both _ _ _ _ _ _ _ qq147 qq150 (@Cash.Proof.azl ℝ qq4 qq149)
   have qq152 := Cash.Proof.both _ _ _ _ _ _ _ qq151 qq146 (@Cash.Proof.azr ℝ qq4 qq149)
   have qq155 := fun (qq1 : ¬b + qq2 * Nat.cast (bits I) ≤ b + spread P * Nat.cast e * qq3) => have qq120 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq119 (@Cash.Proof.negLE ℝ _ _ _ qq1) :);
     have qq125 := (Cash.Proof.hmul _ _ _ _ _ qq120 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) qq124 :); have qq126 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq94 qq125 (@Cash.Proof.right0 ℝ _ qq68 qq123 _ _ _
     (@Cash.Proof.left1 ℝ _ qq92 qq90 qq68 _ _ (@Cash.Proof.aj ℝ _ qq90 qq68) (@Cash.Proof.aj ℝ _ qq92 _)) (@Cash.Proof.aj ℝ _ _ qq123)) :); have qq133 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq71 qq126 qq132 :);
     have qq153 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq133 qq143 qq152 :); have qq154 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq42 qq153 (@Cash.Proof.both ℝ _ _ qq62 qq90 qq68 _ _ _
     (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ qq60 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) :); (Cash.Proof.hfalse qq154 :)
   exact Classical.byContradiction qq155)


namespace Session

variable [Fintype S] [Nonempty S] [Fintype X]

lemma mulL (x y : K) : AddMonoidHom.mulLeft x y = x * y := rfl

lemma ask_many (s : Session P K) {L : Layout S X} {T : X → K}
    (ht : T ≠ 0) {M : Layout V A} {g : A × X → ℕ} {χ β}
    (hg : ((M.map P.inc).prod L).Pure g)
    (hχ : Admits s.v χ β)
    {n e : ℕ} (ha : ∀ x, g x ≤ 2^(e*n))
    {z : K} (hb : ∀ x d, d ≤ g x → s.v (d • z) ≤ 1) :
    P.Quote M (reply g (χ.comp (AddMonoidHom.mulLeft z)) T)
      (s.q L T + s.k * β + P.spread * (e * Fintype.card S : ℕ) * log (n+1)) := by
  classical
  obtain ⟨d,f,hf,eq⟩ := box_digits hg ha
  have hc : Fintype.card (S → Fin (e*n+1)) ≤ (n+1)^(e * Fintype.card S) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    gcongr
    rw [add_comm _ 1, add_comm n 1]
    exact_mod_cast (one_add_mul_le_pow (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 : (Cash.Proof.Setup ℚ) := { f := Rat.instField, o := Rat.linearOrder, h := Rat.instIsStrictOrderedRing }
                                            have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℚ q2) (@Cash.Proof.azl ℚ q2 Cash.Proof.z)
                                            have q4 := @Cash.Proof.azr ℚ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                            have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℚ q2 (Nat.cast n)) q3 q4
                                            have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 (@Cash.Rules.natNonneg ℚ q2 n)
                                            have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℚ q2 Cash.Proof.eps) rfl
                                            have q8 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℚ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℚ q2 (⟨3, 0, 0⟩) rfl) q7
                                            have q9 := Eq.trans (@Cash.Rules.castIntNum ℚ q2 2) (@Cash.Proof.normNat ℚ q2 2)
                                            have q10 := @Cash.Proof.cLeaf ℚ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                            have q11 := Eq.trans (@Cash.Rules.castIntNeg ℚ q2 2) (Cash.Proof.normNeg _ _ _ q9 q10)
                                            have q12 := @Cash.Proof.cLeaf ℚ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q13 := @Cash.Proof.cLeaf ℚ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℚ q2 Cash.Proof.z)
                                            have q15 := Cash.Proof.normNeg (Cash.Proof.node (Int.cast (Nat.cast n)) Cash.Proof.eps) _ _ (@Cash.Proof.normAdd ℚ _ _ _ _ _ _ (@Eq.trans ℚ _ _ _ (@Cash.Rules.castIntNat ℚ _ n)
                                              (@Cash.Proof.normAtom ℚ q2 (Nat.cast n))) (@Cash.Proof.normOne ℚ _) (@Cash.Proof.ajs ℚ _ _ _)) q14
                                            have q16 := @Cash.Proof.aLeaf ℚ q2 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) rfl
                                            have q17 := @Cash.Proof.aj ℚ q2 (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                            have q18 := Cash.Proof.normSub _ _ _ _ _ q11 q15 (Cash.Proof.right0 _ _ _ _ _ q16 q17)
                                            have q20 := @Cash.Proof.cLeaf ℚ q2 Cash.Proof.eps (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                            have q21 := @Cash.Proof.azl ℚ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                            have q24 := fun (q1 : ¬-2 ≤ Nat.cast n) => have q19 := (@Cash.Proof.sendGap ℚ q2 ℤ (Cash.embeddingInt ℚ) (Nat.cast n) (-2) rfl (Cash.Proof.negLE _ _ _ q1) :);
                                              have q22 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q8 (Cash.Proof.certify _ _ _ _ q18 q19) (Cash.Proof.right0 _ _ _ _ _ q20 q21) :);
                                              have q23 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q6 q22 q13 :); (Cash.Proof.hfalse q23 :)
                                            exact Classical.byContradiction q24) : (-2:ℤ) ≤ n) e)
  have H i :
      P.Quote M (reply (f i) (χ.comp (AddMonoidHom.mulLeft (d i • z))) T)
        (s.q L T + s.k * β) := by
    by_cases hz : ∀ x, f i x = 0
    · exact fun τ => .inl (fun a => by simpa [reply, hz] using (err_pos τ).le)
    push Not at hz
    obtain ⟨x,hx⟩ := hz

    have hd : d i ≤ g x := by
      rw [eq]
      exact le_trans (by (set_option backward.isDefEq.respectTransparency false in
                          let q2 : (Cash.Proof.Setup ℚ) := { f := Rat.instField, o := Rat.linearOrder, h := Rat.instIsStrictOrderedRing }
                          have q3 := @Cash.Proof.epsL ℚ q2 (Cash.Proof.pre (Nat.cast (f i x)) 1 Cash.Proof.eps)
                          have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast (d i)) _ _ _ 1 q3) rfl
                          have q5 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℚ q2 (Nat.cast (d i))) (@Cash.Proof.normAtom ℚ q2 (Nat.cast (f i x))) q4
                          have q6 := Eq.trans (@Cash.Rules.castNatMul ℚ q2 (d i) (f i x)) q5
                          have q7 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ q6 (@Cash.Proof.normOne ℚ q2) (@Cash.Proof.ajs ℚ _ _ _)
                          have q8 := @Cash.Proof.cLeaf ℚ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q9 := @Cash.Proof.cLeaf ℚ q2 (Cash.Proof.pre (Nat.cast (d i)) 1 (Cash.Proof.pre (Nat.cast (f i x)) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q10 := Cash.Proof.both _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.azl ℚ q2 Cash.Proof.z)
                          have q11 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast (d i * f i x)) Cash.Proof.eps) _ _ q7 q10
                          have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℚ q2 (Nat.cast (d i))) q11 (@Cash.Proof.right1 ℚ _ _ _ _ _ _ (@Cash.Proof.ajs ℚ _ _ _) (@Cash.Proof.aj ℚ _ _ _))
                          have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℚ q2) (@Cash.Proof.azl ℚ q2 Cash.Proof.z)
                          let q15 : ℚ := Cash.Proof.pre (Nat.cast (d i)) 1 Cash.Proof.eps
                          have q16 := @Cash.Proof.azr ℚ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
                          have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℚ q2 (Nat.cast (d i))) q14 q16
                          have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 (@Cash.Rules.natNonneg ℚ q2 (d i))
                          have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℚ _ _ _ _ _ _ (@Cash.Proof.normAtom ℚ q2 (Nat.cast (f i x))) q14 (@Cash.Proof.azr ℚ _ _)) (@Cash.Rules.natNonneg ℚ q2 (f i x))
                          have q21 := @Cash.Proof.azl ℚ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
                          have q24 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normAtom ℚ q2 (Nat.cast (f i x))) (@Cash.Proof.normOne ℚ q2) (@Cash.Proof.ajs ℚ _ _ _)
                          have q25 := @Cash.Proof.cLeaf ℚ q2 (Cash.Proof.pre (Nat.cast (f i x)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q26 := Cash.Proof.both _ _ _ _ _ _ _ q8 q25 (@Cash.Proof.azl ℚ q2 Cash.Proof.z)
                          have q27 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast (f i x)) Cash.Proof.eps) _ _ q24 q26
                          have q28 := @Cash.Proof.azl ℚ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (f i x)) 1 Cash.Proof.eps)))
                          have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNatZero ℚ q2) q27 q28
                          have q31 := fun (q23 : Cash.Proof.cmp Cash.Proof.Kind.gt (f i x) 0) => have q30 := (@Cash.Proof.sendGap ℚ q2 ℕ (Cash.embeddingNat ℚ) (f i x) 0 rfl q23 :); (Cash.Proof.certify _ _ _ _ q29 q30 :)
                          have q33 := @Cash.Proof.azl ℚ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                          have q34 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℚ q2) (@Cash.Proof.normOne ℚ q2) q33
                          have q35 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q34 q8
                          have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℚ q2 (Nat.cast (f i x))) q35 (@Cash.Proof.ajs ℚ _ _ _)
                          have q38 := fun (q32 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 (f i x)) => have q37 := (@Cash.Proof.sendGap ℚ q2 ℕ (Cash.embeddingNat ℚ) 0 (f i x) rfl q32 :); (Cash.Proof.certify _ _ _ _ q36 q37 :)
                          have q41 := fun (q39 : Cash.Proof.Holds (K := ℚ) Cash.Proof.Kind.ge (Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } Cash.Proof.eps)
                            (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } (Cash.Proof.pre (Nat.cast (f i x)) (nat_lit 1) Cash.Proof.eps)))) => Cash.Proof.hfalse (@Cash.Proof.hadd ℚ _ _ _ _ _ _ q39
                            (@Cash.Proof.hadd ℚ _ _ _ _ _ _ (@Cash.Proof.hpos ℚ q2 (⟨1, 0, 0⟩) rfl) q19 (@Cash.Proof.aj ℚ _ _ _)) (@Cash.Proof.both ℚ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℚ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℚ _ _ _ _ rfl)
                            (@Cash.Proof.azl ℚ q2 Cash.Proof.z)))
                          have q42 := Or.resolve_left (Or.imp q31 q38 (Cash.Proof.neCases _ _ _ hx)) q41
                          have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℚ q2 q15) rfl
                          have q44 := Cash.Proof.mulR _ _ _ _ _ _ q43 q4 (@Cash.Proof.ajs ℚ _ _ _)
                          have q47 := fun (q1 : ¬d i ≤ d i * f i x) => have q13 := (@Cash.Proof.sendGap ℚ q2 ℕ (Cash.embeddingNat ℚ) (d i * f i x) (d i) rfl (Cash.Proof.negLE _ _ _ q1) :);
                            have q20 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.certify _ _ _ _ q12 q13) (Cash.Proof.hmul _ _ _ _ _ q18 q19 q4) (@Cash.Proof.left1 ℚ _ _ _ _ _ _ (@Cash.Proof.left0 ℚ _ _ _ _ _ _
                            (@Cash.Proof.cLeaf ℚ _ _ _ _ rfl) (@Cash.Proof.azl ℚ _ _)) (@Cash.Proof.aj ℚ _ _ _)) :); have q22 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hpos ℚ q2 (⟨1, 0, 0⟩) rfl) q20
                            (Cash.Proof.right0 _ _ _ _ _ q8 q21) :); have q45 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q22 q42 q44 :); have q46 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q45
                            (@Cash.Proof.hadd ℚ _ _ _ _ _ _ (@Cash.Proof.hpos ℚ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q12 q13) (@Cash.Proof.right0 ℚ _ _ _ _ _ _ q8 (@Cash.Proof.azl ℚ _ _))) (@Cash.Proof.both ℚ _ _ _ _ _ _ _ _ q9
                            (@Cash.Proof.cLeaf ℚ _ q15 _ _ rfl) (@Cash.Proof.azl ℚ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q46 :)
                          exact Classical.byContradiction q47) : d i ≤ d i * f i x)
        (Finset.single_le_sum (fun j _ => Nat.zero_le (d j * f j x)) (Finset.mem_univ i))
    have hb' : s.v (d i • z) ≤ exp 0 := by simpa using hb x _ hd
    exact (s.ask ht (hf i) (hχ.mul hb')).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 _ _ _ _ qi2
                                                   have q4 := fun (q1 : ¬q s L T + s.k * (β + 0) ≤ q s L T + s.k * β) => have q2 : ((q s L T + s.k * β) : ℝ) < (q s L T + s.k * (β + 0)) := ((not_le.mp q1) :);
                                                     (lt_irrefl _ (by linear_combination q2 : (0 : ℝ) < 0) :)
                                                   exact Classical.byContradiction q4))
  refine (Market.quote_many hc H).adjust ?_ le_rfl
  intro a
  simp only [reply, AddMonoidHom.comp_apply, mulL, smul_mul_assoc,
    map_nsmul, smul_smul, eq, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

end Session
end OAI.NumberTheory.RankCircuits.PF
