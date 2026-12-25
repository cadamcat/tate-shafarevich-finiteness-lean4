-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.PF.Digits
public import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

/-! Bounded-kernel exchange. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open OAI.NumberTheory.ExtendedRiemannHypothesis

theorem mask_pow [Fintype S] [Fintype X] {L : Layout S X} {m : X → K} (hm : L.Pure m) (n : ℕ) :
    ∃ (B : Type) (_ : Fintype B), Fintype.card B ≤ (n+1) ^ Fintype.card X ∧
    ∃ c : B → K, ∃ mask : B → (Fin n → X) → ℕ,
      (∀ z, tpow m n z = ∑ i, c i * mask i z) ∧
      (∀ i, Box (L.pow n) (mask i)) ∧
      (∀ i z, mask i z ≠ 0 → c i = tpow m n z) := by
  classical
  obtain ⟨r, f, hf, h⟩ := hm.factor Finset.univ (by simp)
  let g (z : Fin n → X) (s : S) := ∏ j, f s (z j)
  have hpow (z) : tpow m n z = r ^ n * ∏ s, g z s := by
    rw [tpow_apply]
    simp_rw [h]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_comm]
  -- Mask out each possible tuple `g z`. These are determined by histograms
  -- (as in Tensor/Dual/Symmetric).
  let B : Type := Set.range g
  let := Fintype.ofFinite B
  let hit (z) : B := ⟨g z, z, rfl⟩
  let mask (i : B) (z) : ℕ := if i = hit z then 1 else 0
  refine ⟨B, inferInstance, ?_, fun i => r ^ n * ∏ s, i.val s, mask, fun z => ?_,
    fun i => ?_, ?_⟩
  · choose p hp using (fun i : B => i.property)
    have inj : Function.Injective (fun i => wordType (p i)) := by
      intro i j e
      obtain ⟨σ, hσ⟩ := perm_of_wordType_eq e
      apply Subtype.ext
      rw [← hp, ← hp]
      funext s
      exact Fintype.prod_equiv σ _ _ fun k => congrArg (f s) (hσ k).symm
    simpa using Fintype.card_le_of_injective _ inj
  · rw [hpow, Finset.sum_eq_single_of_mem (hit z) (Finset.mem_univ _) (by
      intro i _ hi
      simp [mask, hi])]
    simp [mask, hit]
  · refine ⟨?_, fun z => by unfold mask; split <;> simp⟩
    let gate (s : S) (z) : ℕ := if i.val s = g z s then 1 else 0
    refine ⟨Finset.univ, 1, gate, ?_, fun z => ?_⟩
    · intro s x y e
      have hxy : g x s = g y s := Finset.prod_congr rfl fun j _ => hf s _ _ (e j)
      simp [gate, hxy]
    · rw [one_mul]
      unfold mask
      split
      · next he => subst i; simp [gate, hit]
      · next hne =>
        have hneq : ¬ ∀ s, i.val s = g z s := fun e => hne (Subtype.ext (funext e))
        obtain ⟨s, hs⟩ := not_forall.mp hneq
        exact (Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)).symm

  · intro i z h
    have : i = hit z := by simpa [mask] using h
    subst i
    exact (hpow z).symm

namespace Session

variable (s : Session P K) [Fintype X] [Fintype Y] [Fintype Z]

lemma mult_bound {f : Y → K} (h : ColumnBound s.v s.na 1 f)
    {p : Y → ℕ} (hp : ∀ y, p y ≤ 1)
    {z : K} (hz : ∀ y, p y ≠ 0 → z = f y)
    {d : ℕ} (hd : d ≤ ∑ y, p y) : s.v (d • z) ≤ 1 := by
  rw [nsmul_eq_mul, map_mul]
  unfold ColumnBound at h
  split at h
  · next ha =>
      by_cases h0 : ∀ y, p y = 0
      · have : d = 0 := by simpa [h0] using hd
        simp [this]
      push Not at h0
      obtain ⟨y,hy⟩ := h0
      rw [hz y hy]
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 _
       let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q3 := @Cash.Proof.normAtom ℝ q2 (DFunLike.coe s.v (Nat.cast d))
       have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (DFunLike.coe s.v (Nat.cast d)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (DFunLike.coe s.v (Nat.cast d)) 1 Cash.Proof.eps))
       have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q3 q4) q5
       have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 (nat _ ha d)
       have q8 := @AbsoluteValue.nonneg K ℝ Field.toSemifield.toDivisionSemiring.toSemiring Real.semiring Real.partialOrder s.v (f y)
       have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q8
       have q10 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (DFunLike.coe s.v (f y)) 1 Cash.Proof.eps)
       have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
       have q12 := Cash.Proof.preL (DFunLike.coe s.v (Nat.cast d)) _ _ _ 1 q10
       have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q12 rfl
       have q14 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (DFunLike.coe s.v (f y)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (DFunLike.coe s.v (Nat.cast d)) 1 (Cash.Proof.pre (DFunLike.coe s.v
         (f y)) 1 Cash.Proof.eps)))
       have q15 := Cash.Proof.hmul _ _ _ _ _ q7 q9 (Cash.Proof.mulL _ _ _ _ _ _ q11 q13 q14)
       have q16 := @Cash.Proof.normAtom ℝ q2 (DFunLike.coe s.v (f y))
       have q17 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (DFunLike.coe s.v (f y)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q18 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (DFunLike.coe s.v (f y)) 1 Cash.Proof.eps))
       have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q16 q17) q18
       have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (h y)
       have q21 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q21
       have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
       have q24 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (DFunLike.coe s.v (Nat.cast d)) 1 (Cash.Proof.pre (DFunLike.coe s.v (f y)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
       have q25 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q3 q16 q23) q22 q24
       have q29 := fun (q1 : ¬DFunLike.coe s.v (Nat.cast d) * DFunLike.coe s.v (f y) ≤ 1) => have q26 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (Cash.Proof.negLE _ _ _ q1) :); have q27 := (Cash.Proof.hadd _ _ _ _ _ q20 q26
         (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q21 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q28 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q15 q27
         (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q17 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q28 :)
       exact Classical.byContradiction q29)
  · rw [s.arch (by simp_all only [Bool.not_eq_true])]
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (s.v.nonneg z)) ?_
    rw [Nat.cast_sum, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum (fun y _ => ?_)) h
    by_cases h : p y = 0
    · (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 _ _ _ _
       have q2 := @AbsoluteValue.nonneg K ℝ Field.toSemifield.toDivisionSemiring.toSemiring Real.semiring Real.partialOrder s.v (f y)
       let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
         (@Cash.Proof.azr ℝ _ _)) q2
       have q5 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (DFunLike.coe s.v z) 1 Cash.Proof.eps)
       have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast (p y)) _ _ _ 1 q5) rfl
       have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast (p y))) (@Cash.Proof.normAtom ℝ q3 (DFunLike.coe s.v z)) q6
       have q8 := @Cash.Proof.normAtom ℝ q3 (DFunLike.coe s.v (f y))
       have q9 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (DFunLike.coe s.v (f y)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q10 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast (p y)) 1 (Cash.Proof.pre (DFunLike.coe s.v z) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (DFunLike.coe s.v
         (f y)) 1 Cash.Proof.eps))
       have q11 := Cash.Proof.normSub _ _ _ _ _ q7 (Cash.Proof.normNeg _ _ _ q8 q9) q10
       let q13 : ℝ := Cash.Proof.pre (Nat.cast (p y)) 1 Cash.Proof.eps
       have q14 := @Cash.Proof.cLeaf ℝ q3 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast (p y))) q14
       have q16 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
       have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNatZero ℝ q3) q15 q16
       have q18 := @Cash.Proof.sendCmp ℝ q3 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.eq (p y) 0 h
       have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q13) rfl
       have q20 := Cash.Proof.heqMul _ _ _ (Cash.Proof.certify _ _ _ _ q17 q18) q19
       have q21 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Nat.cast (p y)) 1 (Cash.Proof.pre (DFunLike.coe s.v z) 1 Cash.Proof.eps))
       have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q21 (@Eq.refl Bool true)
       have q23 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q20 q6) q22
       have q26 := fun (q1 : ¬Nat.cast (p y) * DFunLike.coe s.v z ≤ DFunLike.coe s.v (f y)) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 (Cash.Proof.negLE _ _ _ q1) :); have q24 := (Cash.Proof.hadd _ _ _ _ _ q12 q23
         (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); have q25 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q4 q24 q9 :); (Cash.Proof.hfalse q25 :)
       exact Classical.byContradiction q26)
    rw [hz y h]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _ _ _
     let q2 := DFunLike.coe s.v (f y)
     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := @Cash.Proof.sendCmp ℝ q3 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge (p y) 1 (hp y)
     let q5 : ℝ := Cash.Proof.pre (Nat.cast (p y)) 1 Cash.Proof.eps
     have q6 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast (p y))) q6
     have q8 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
     have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 1) q7 q8
     have q11 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q12 := Cash.Proof.both _ _ _ _ _ _ _ q11 q6 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q13 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast (p y)) Cash.Proof.eps) _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast (p y))) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q12
     let q14 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
     have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNatZero ℝ q3) q13 (@Cash.Proof.azl ℝ q3 q14)
     have q17 := fun (q10 : Cash.Proof.cmp Cash.Proof.Kind.gt (p y) 0) => have q16 := (@Cash.Proof.sendGap ℝ q3 ℕ (Cash.embeddingNat ℝ) (p y) 0 rfl q10 :); (Cash.Proof.certify _ _ _ _ q15 q16 :)
     have q19 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have q20 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q3) (@Cash.Proof.normOne ℝ q3) q19
     have q21 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q20 q11
     let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
     have q23 := @Cash.Proof.ajs ℝ q3 q22 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast (p y))) q21 q23
     have q26 := fun (q18 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 (p y)) => have q25 := (@Cash.Proof.sendGap ℝ q3 ℕ (Cash.embeddingNat ℝ) 0 (p y) rfl q18 :); (Cash.Proof.certify _ _ _ _ q24 q25 :)
     have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast (p y))) q28 (@Cash.Proof.azr ℝ q3 q22)
     have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q29 (@Cash.Rules.natNonneg ℝ q3 (p y))
     have q31 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q22
     have q32 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q30 q31
     have q33 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q34 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q35 := Cash.Proof.both _ _ _ _ _ _ _ q33 q34 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q37 := fun (q27 : Cash.Proof.Holds Cash.Proof.Kind.ge q14) => have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q32 q35 :); (Cash.Proof.hfalse q36 :)
     have q38 := Or.resolve_left (Or.imp q17 q26 (Cash.Proof.neCases _ _ _ h)) q37
     have q39 := Cash.Proof.both _ _ _ _ _ _ _ q11 q34 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q40 := Cash.Proof.heq _ _ (Cash.Proof.certify _ _ _ _ q9 q4) q38 q39
     let q41 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q41) rfl
     have q43 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q5)
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q43 rfl
     let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
     let q46 := Cash.Proof.pre q2 1 q5
     have q47 := @Cash.Proof.ajs ℝ q3 q45 (Cash.Proof.leaf ⟨0, 1, 0⟩ q46)
     have q48 := Cash.Proof.heqMul _ _ _ q40 (Cash.Proof.mulL _ _ _ _ _ _ q42 q44 q47)
     have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
     let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
     have q51 := @Cash.Proof.normMul ℝ _ (Nat.cast (p y)) q2 q22 q45 q50 (@Cash.Proof.normAtom ℝ q3 (Nat.cast (p y))) (@Cash.Proof.normAtom ℝ q3 q2) q49
     have q52 := @Cash.Proof.cLeaf ℝ q3 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q52
     have q54 := @Cash.Proof.aj ℝ q3 q50 (Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
     have q57 := fun (q1 : ¬Nat.cast (p y) * q2 ≤ q2) => have q55 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q51 q53 q54) (Cash.Proof.negLE _ _ _ q1) :); have q56 := (Cash.Proof.hadd _ _ _ _ _ q48 q55
       (@Cash.Proof.both ℝ _ _ q45 q50 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q46 _ _ rfl) q52 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q56 :)
     exact Classical.byContradiction q57)

variable [Fintype V] [Nonempty V] [Fintype S] [Nonempty S]
  {L : Layout S X} {N : Layout S Y}


lemma q_mask {T : Z × X → K} {U : Z × Y → K} (ht : T ≠ 0) (hu : U ≠ 0)
    {f : X × Y → K} (h : ∀ x, ColumnBound s.v s.na 1 (fun y => f (x,y)))
    (hu' : ∀ z y, U (z,y) = ∑ x, T (z,x) * f (x,y))
    {I : Type} [Fintype I] (c : I → K) (m : I → X × Y → ℕ)
    (he : ∀ a, f a = ∑ i, c i * m i a)
    (hm : ∀ i, Box (L.prod N) (m i))
    (hc : ∀ i a, m i a ≠ 0 → c i = f a)
    {n e d : ℕ} (hd : Fintype.card I ≤ (n+1)^d)
    (ha : Fintype.card Y ≤ 2^(e*n))
    (R : Layout S Z) :
    s.q (R.prod N) U ≤ s.q (R.prod L) T +
      P.spread * (d + e * Fintype.card S : ℕ) * log (n+1) := by
  refine s.upper hu ?_
  intro A M g hg χ β hχ
  let w i (a : (A × Z × X) × Y) :=
    m i (a.1.2.2, a.2) * g (a.1.1, a.1.2.1, a.2)
  have hw i : Box (((M.map P.inc).prod (R.prod L)).prod N) (w i) :=
    by
      let D := ((M.map P.inc).prod (R.prod L)).prod N
      unfold w
      exact Box.mul ((hm i).pull (M := D) (f := fun a => (a.1.2.2, a.2))
        (fun _ _ _ e => ⟨e.1.2.2,e.2⟩)) (hg.pull (M := D) (f := fun a => (a.1.1, a.1.2.1, a.2))
        (fun _ _ _ e => ⟨e.1.1,e.1.2.1,e.2⟩))
  have ha' i a : (∑ y, w i (a,y)) ≤ 2^(e*n) :=
    (Finset.sum_le_sum (fun y _ => (hw i).2 (a,y))).trans (by simpa)
  have hb i (a : A × Z × X) d' (hd' : d' ≤ ∑ y, w i (a,y)) :
      s.v (d' • c i) ≤ 1 :=
    s.mult_bound (h a.2.2) (fun y => (hw i).2 (a,y))
      (fun y h => hc i _ (left_ne_zero_of_mul h)) hd'
  have H := Market.quote_many hd
    (fun i => s.ask_many ht (hw i).1.contract hχ (ha' i) (hb i))
  refine H.adjust ?_ (by (set_option backward.isDefEq.respectTransparency false in
                          rename_i qqi1 qqi2 _ qqi3 _ _ qqi4 _ _
                          let qq2 := q s (Layout.prod R L) T
                          let qq3 := Market.spread P
                          let qq4 := log (Nat.cast n + 1)
                          let qq5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                          have qq6 := @Cash.Proof.epsL ℝ qq5 (Cash.Proof.pre β 1 Cash.Proof.eps)
                          have qq7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL s.k _ _ _ 1 qq6) rfl
                          have qq8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 s.k) (@Cash.Proof.normAtom ℝ qq5 β) qq7
                          have qq9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq2) qq8 (@Cash.Proof.ajs ℝ _ _ _)
                          let qq10 : ℝ := Nat.cast (Fintype.card S)
                          have qq11 := @Cash.Proof.epsL ℝ qq5 (Cash.Proof.pre qq10 1 Cash.Proof.eps)
                          have qq12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast e) _ _ _ 1 qq11) rfl
                          have qq13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 (Nat.cast e)) (@Cash.Proof.normAtom ℝ qq5 qq10) qq12
                          have qq14 := Eq.trans (@Cash.Rules.castNatMul ℝ qq5 e (Fintype.card S)) qq13
                          have qq15 := @Cash.Proof.epsL ℝ qq5 (Cash.Proof.pre (Nat.cast e) 1 (Cash.Proof.pre qq10 1 Cash.Proof.eps))
                          have qq16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq3 _ _ _ 1 qq15) (@Eq.refl Bool true)
                          have qq17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq3) qq14 qq16
                          let qq18 := Cash.Proof.pre qq4 1 Cash.Proof.eps
                          have qq19 := Cash.Proof.preL qq10 _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq18)
                          have qq20 := Cash.Proof.preL qq3 _ _ _ 1 (Cash.Proof.preL (Nat.cast e) _ _ _ 1 qq19)
                          have qq21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq20 rfl
                          have qq22 := Cash.Proof.normMul _ _ _ _ _ qq17 (@Cash.Proof.normAtom ℝ qq5 qq4) qq21
                          have qq23 := Cash.Proof.normAdd _ _ _ _ _ qq9 qq22 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                          have qq24 := @Cash.Proof.epsL ℝ qq5 (Cash.Proof.pre (Nat.cast d) 1 Cash.Proof.eps)
                          have qq25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq3 _ _ _ 1 qq24) rfl
                          have qq26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq3) (@Cash.Proof.normAtom ℝ qq5 (Nat.cast d)) qq25
                          have qq27 := Cash.Proof.preL (Nat.cast d) _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq18)
                          have qq28 := @Cash.Proof.preL ℝ _ qq3 (Cash.Proof.pre (Nat.cast d) 1 Cash.Proof.eps) qq18 (Cash.Proof.pre (Nat.cast d) 1 qq18) 1 qq27
                          have qq29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq28 (@Eq.refl Bool true)
                          have qq30 := Cash.Proof.normMul _ _ _ _ _ qq26 (@Cash.Proof.normAtom ℝ qq5 qq4) qq29
                          have qq31 := Cash.Proof.normAdd _ _ _ _ _ qq23 qq30 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                          have qq32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq3) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatAdd ℝ _ d _) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 (Nat.cast d))
                            (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatMul ℝ qq5 e (Fintype.card S)) qq13) (@Cash.Proof.aj ℝ _ _ _))) (@Cash.Proof.mulR ℝ _ _ _ _ _ _ _ qq25 qq16 (@Cash.Proof.ajs ℝ _ _ _))
                          have qq33 := Cash.Proof.normMul _ _ _ _ _ qq32 (@Cash.Proof.normAtom ℝ qq5 qq4) (@Cash.Proof.mulL ℝ _ _ _ _ _ _ _ qq21 qq29 (@Cash.Proof.ajs ℝ _ _ _))
                          have qq34 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq2) qq33 (@Cash.Proof.ajs ℝ _ _ _)
                          have qq35 := Cash.Proof.normAdd _ _ _ _ _ qq34 qq8 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                          have qq36 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre qq2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq37 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre s.k 1 (Cash.Proof.pre β 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq38 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre qq3 1 (Cash.Proof.pre (Nat.cast d) 1 qq18)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq39 := Cash.Proof.both _ _ _ _ _ _ _ qq37 qq38 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                          have qq40 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre qq3 1 (Cash.Proof.pre (Nat.cast e) 1 (Cash.Proof.pre qq10 1 qq18))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq41 := Cash.Proof.both _ _ _ _ _ _ _ qq39 qq40 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                          have qq42 := Cash.Proof.both _ _ _ _ _ _ _ qq41 qq36 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                          have qq43 := Cash.Proof.normSub _ _ _ _ _ qq31 (Cash.Proof.normNeg _ _ _ qq35 qq42) qq42
                          have qq46 := fun (qq1 : ¬qq2 + s.k * β + qq3 * Nat.cast (e * Fintype.card S) * qq4 + qq3 * Nat.cast d * qq4 ≤ qq2 + qq3 * Nat.cast (d + e * Fintype.card S) * qq4 + s.k * β) =>
                            have qq44 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq43 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq45 := (Cash.Proof.hadd _ _ _ _ _ qq44 (@Cash.Proof.hz ℝ qq5) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z) :);
                            (Cash.Proof.hfalse qq45 :)
                          exact Classical.byContradiction qq46))
  intro a
  simp only [reply, Fintype.sum_prod_type, hu', he, Finset.mul_sum, map_sum, Finset.smul_sum,
    Finset.sum_smul, w, AddMonoidHom.comp_apply, mulL]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.sum_comm]

  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [← map_nsmul, ← map_nsmul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
  congr 1
  ring

lemma q_exchange {T : X → K} {U : Y → K} (ht : T ≠ 0) (hu : U ≠ 0)
    {f : X × Y → K} (hf : (L.prod N).Pure f)
    (h : ∀ x, ColumnBound s.v s.na 1 (fun y => f (x,y)))
    (hu' : ∀ y, U y = ∑ x, T x * f (x,y))
    (n : ℕ) (R : Layout S Z) {W : Z → K} (hw : W ≠ 0) :
    s.q (R.prod (N.pow n)) (tmul W (tpow U n)) ≤
      s.q (R.prod (L.pow n)) (tmul W (tpow T n)) +
        P.spread * (Fintype.card (X × Y) + bits Y * Fintype.card S : ℕ) * log (n+1) := by
  obtain ⟨I,_,hd,c,m,he,hm,hc⟩ := mask_pow hf n

  let a (p : (Fin n → X) × (Fin n → Y)) (i : Fin n) := (p.1 i, p.2 i)
  have ha : ((L.pow n).prod (N.pow n)).Local ((L.prod N).pow n) a :=
    fun _ _ _ e i => ⟨e.1 i,e.2 i⟩
  refine s.q_mask (f := fun p => tpow f n (a p)) (tmul_ne_zero hw (tpow_ne_zero ht n))
    (tmul_ne_zero hw (tpow_ne_zero hu n)) ?_ ?_ c _ (fun p => he (a p))
    (fun i => (hm i).pull ha) (fun _ _ => hc _ _) hd ?_ R
  · intro x
    unfold ColumnBound at h ⊢
    simp only [tpow_apply,a,map_prod]
    cases hb : s.na
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [← Fintype.prod_sum (fun i y => s.v (f (x i,y)))]
      exact Finset.prod_le_one
        (fun _ _ => Finset.sum_nonneg (fun _ _ => s.v.nonneg _))
        (fun _ _ => h _)
    · simp only [hb, ↓reduceIte] at h ⊢
      exact fun y => Finset.prod_le_one (fun _ _ => s.v.nonneg _) (fun _ _ => h _ _)
  · simp only [tmul_apply,tpow_apply,a,hu', Fintype.prod_sum, Finset.prod_mul_distrib,
      Finset.mul_sum, mul_assoc, implies_true]
  rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
  gcongr
  exact card_le_bits Y

end Session
end OAI.NumberTheory.RankCircuits.PF
