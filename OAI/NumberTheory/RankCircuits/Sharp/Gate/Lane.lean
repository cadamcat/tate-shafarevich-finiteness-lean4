-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Prefix
public import OAI.NumberTheory.RankCircuits.Sharp.Layout

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real NumberField Encoder

variable {K : Type} [Field K] {Ω : Type}

/-- Integral signal as field signal. -/
abbrev liftO (x : Ω → 𝓞 K) (i : Ω) : K := x i

abbrev Watch.oe (w : Watch K Ω) (x : Ω → 𝓞 K) := w.e (liftO x)

variable [NumberField K]

lemma Width.integer {a} {x : Ω → 𝓞 K} (h : ∀ i (σ : Arch K), ‖σ (x i)‖ ≤ exp a) :
    Width .wide a (liftO x) where
  finite := (Embeddings.finite_of_norm_le K ℂ _).subset
    (by rintro _ ⟨i,rfl⟩; exact ⟨(x i).property,h i⟩)
  integral i := ⟨_,rfl⟩
  norm i σ _ := h i σ

/-- Prefix parameters available in each field. -/
structure Crown.Fuel (ϖ : 𝓞 K) where
  C : ℝ
  ready : Sharp.Fuel (.wide (K := K)) C
  W : ℝ
  nonneg : 0 ≤ W
  bound (σ : Arch K) : ‖σ ϖ‖ ≤ exp W

namespace Crown

lemma fuel (ϖ : 𝓞 K) {C} (h : Sharp.Fuel (.wide (K := K)) C) : Nonempty (Fuel ϖ) := by
  obtain ⟨t,ht⟩ := (Set.finite_range (fun σ : Arch K => ‖σ ϖ‖)).bddAbove
  exact ⟨C,h,max t 0,le_max_right ..,fun σ =>
    (ht (Set.mem_range_self σ)).trans (by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @Cash.Rules.max_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 0
                                           have q7 := fun (q1 : ¬t ≤ rexp (max t 0)) => have q3 : (t : ℝ) ≤ (max t 0) := ((And.left q2) :); have q4 : ((rexp (max t 0)) : ℝ) < t := ((not_le.mp q1) :);
                                             have q5 : ((max t 0 + 1) : ℝ) ≤ (rexp (max t 0)) := ((add_one_le_exp (max t 0)) :); (lt_irrefl _ (by linear_combination q3 + q4 + q5 : (0 : ℝ) < 0) :)
                                           exact Classical.byContradiction q7))⟩

namespace Fuel

variable {ϖ : 𝓞 K} (f : Fuel ϖ)

def B := 1000 * budget f.C f.W

omit [NumberField K] in
lemma budget_ok : 1 ≤ budget f.C f.W := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q6 := fun (q1 : ¬1 ≤ budget f.C f.W) => have q2 : (1 : ℝ) ≤ f.C := ((Fuel.big (@ready K qi1 ϖ f)) :); have q3 : ((16 * f.C + f.W + 1) : ℝ) < 1 := ((not_le.mp q1) :); have q4 : (0 : ℝ) ≤ f.W := ((@nonneg K qi1 ϖ f) :);
     (lt_irrefl _ (by linear_combination q2 + (1 / 16) * q3 + (1 / 16) * q4 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q6)

omit [NumberField K] in
lemma big : 1 ≤ f.B := by (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1
                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                           have q6 := fun (q1 : ¬1 ≤ B f) => have q3 : ((1000 * budget f.C f.W) : ℝ) < 1 := ((not_le.mp q1) :); have q4 : (1 : ℝ) ≤ (budget f.C f.W) := ((@budget_ok K qi1 ϖ f) :);
                             (lt_irrefl _ (by linear_combination q3 + 1000 * q4 : (0 : ℝ) < 0) :)
                           exact Classical.byContradiction q6)

variable (G : Game K) [G.Live] {m L : ℕ} {g a w : ℝ}
    {x p : Fin L → G.Ω → 𝓞 K}

lemma integral
    (hs : Scale m L a) (hg : 32 ≤ g)
    (hx : ∀ i s (σ : Arch K), ‖σ (x i s)‖ ≤ exp w)
    (hp : ∀ i s (σ : Arch K), ‖σ (p i s)‖ ≤ exp w)
    {t : Fin L → K}
    (factor : ∀ i, ∃ n ≤ L, (ϖ:K)^n * t i ^ m = ϖ ^ i.val) :
    G.Get (g+1) (fun U =>
      ∃ y : G.Ω → 𝓞 K,
        (∀ s (σ : Arch K), ‖σ (y s)‖ ≤
          exp (L*w + budget f.C f.W * L * (g + log L))) ∧
        ∀ v ∈ U, Prefix m g (ϖ:K) t
          (fun i => v.oe (x i)) (fun i => v.oe (p i)) (v.oe y)) := by
  refine (code G (ϖ := (ϖ:K)) (tint := t) f.ready hg hs.lower hs.dyadic
    f.nonneg ?_ (fun i => .integer (hx i)) (fun i => .integer (hp i))).map ?_

  · intro i
    obtain ⟨n,hn,e⟩ := factor i
    refine ⟨_,e,⟨ϖ^n,by simp⟩,?_⟩
    intro σ _
    rw [map_pow,norm_pow]
    calc
      _ ≤ exp f.W ^ n := pow_le_pow_left₀ (norm_nonneg _) (f.bound _) _
      _ = exp (n * f.W) := (exp_nat_mul ..).symm
      _ ≤ _ := exp_le_exp.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1 _ _ _
                                   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                   have q3 := @Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge n L hn
                                   have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q4
                                   have q6 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast L)) q5 q6
                                   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                   have q9 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre f.W 1 Cash.Proof.eps))
                                   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 f.W) q8 q9
                                   have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 (@nonneg K qi1 ϖ f)
                                   have q12 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                                   have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR f.W _ _ _ 1 q12) rfl
                                   have q14 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre f.W 1 Cash.Proof.eps)
                                   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast L) _ _ _ 1 q14) rfl
                                   have q16 := Cash.Proof.mulL _ _ _ _ _ _ q13 q15 (@Cash.Proof.aj ℝ _ _ _)
                                   have q17 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify _ _ _ _ q7 q3) q11 q16
                                   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR f.W _ _ _ 1 q12) rfl
                                   have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (@Cash.Proof.normAtom ℝ q2 f.W) q18
                                   have q20 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre f.W 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast L)) (@Cash.Proof.normAtom ℝ q2 f.W) q15) q20
                                   have q22 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre f.W 1 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast L) 1
                                     (Cash.Proof.pre f.W 1 Cash.Proof.eps)))
                                   have q25 := fun (q1 : ¬Nat.cast n * f.W ≤ Nat.cast L * f.W) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q19 q21 q22) (Cash.Proof.negLE _ _ _ q1) :);
                                     have q24 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q17 q23 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q20 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :);
                                     (Cash.Proof.hfalse q24 :)
                                   exact Classical.byContradiction q25))
  · rintro U ⟨y,hy,h⟩
    have int (s) : ∃ z : 𝓞 K, y s = z := hy.integral s
    choose z e using int
    have eq : y = liftO z := funext e
    subst y
    exact ⟨z, fun s σ => hy.norm s σ trivial,h⟩

omit [NumberField K] in
lemma tint_factor (i : Fin L) : ∃ n ≤ L, (ϖ:K)^n * (tint ϖ m i : K) ^ m = ϖ ^ i.val := by
  unfold tint
  split
  · exact ⟨i.val,i.isLt.le,by simp⟩
  · exact ⟨i.val-m,by omega, by rw [← pow_add, Nat.sub_add_cancel (by omega)]⟩

/-- Precision used for seed encodings. -/
def seedPrecision (ε : ℝ) := 32 - log ε

variable {ε D : ℝ}

lemma seed_big (hε : 0 < ε) (hle : ε ≤ 1) : 32 ≤ seedPrecision ε := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q4 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) (@Cash.Proof.normAtom ℝ q3 (log ε))
   have q5 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q6 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
   let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log ε) 1 Cash.Proof.eps)
   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q9 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q8 q9
   have q11 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q10 hε
   have q12 := @Cash.L.topD ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q13 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q14 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q15 := Cash.Proof.both _ _ _ _ _ _ _ q13 q14 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q16 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q16
   have q18 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
   have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q17 q18
   have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 hle
   have q21 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q22 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log ε) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 32) (@Cash.Proof.normNeg ℝ _ _ q7 _ (@Cash.Proof.normAtom ℝ q3 (log ε)) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _)) q23
   have q25 := Cash.Proof.right0 _ _ _ _ _ q21 (@Cash.Proof.azl ℝ q3 q7)
   have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 32) q24 q25
   have q29 := fun (q1 : ¬32 ≤ seedPrecision ε) => have q27 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q26 (Cash.Proof.negLE _ _ _ q1) :);
     (Cash.L.OrderBox.conflict _ _ _ _ _ _ q4 (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q5 q6) (@Cash.Proof.azr ℝ q3 q7) 1 _ 6 1 (Cash.L.packD _ _ q11) q12 (Cash.L.negD _ _ 5 q15 (Cash.L.packD _ _ q20))
        (Cash.L.packD _ _ q27) rfl :)
   exact Classical.byContradiction q29)

lemma seed_small (hε : 0 < ε) (hle : ε ≤ 1) :
    exp (-4*seedPrecision ε) ≤ ε / 100 := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q3 := -4 * seedPrecision ε
   let q4 := rexp q3
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q8 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
   let q9 := Cash.Proof.pre ε 1 Cash.Proof.eps
   let q10 := Cash.Proof.leaf ⟨1, 0, 99⟩ q9
   let q11 := Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps
   let q12 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsR ℝ q7 q9) rfl
   have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q15 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
   have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 ε) q14 q15
   have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 hε
   have q18 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 99⟩) rfl) q13 (Cash.L.packD _ _ q17)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q20 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q7 100) q19
   have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 ε) q20 q13
   have q22 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨1, 0, 99⟩) (⟨0, 1, 99⟩) rfl
   have q23 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 ε 100) q21) q22
   let q24 := Cash.Proof.pre q4 1 Cash.Proof.eps
   let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
   have q26 := @Cash.Proof.aj ℝ q7 q25 (Cash.Proof.leaf ⟨0, 1, 99⟩ q9)
   have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q23 q26
   have q29 := @Cash.Proof.cLeaf ℝ q7 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q30 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨0, 1, 99⟩) (⟨1, 0, 99⟩) rfl
   have q31 := @Cash.Proof.both ℝ _ q25 (Cash.Proof.leaf ⟨0, 1, 99⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ q24) q10 Cash.Proof.z Cash.Proof.z Cash.Proof.z q29 q30 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q32 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) (@Cash.Proof.normAtom ℝ _ _)
   have q33 := @Cash.Proof.cLeaf ℝ q7 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q34 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q24) q10 q25 Cash.Proof.z q10 q33 (@Cash.Proof.azl ℝ q7 q10)
   have q35 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   have q37 := Cash.Proof.left0 _ _ _ _ _ q35 (@Cash.Proof.azl ℝ q7 q36)
   have q38 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q39 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q40 := Cash.Proof.both _ _ _ _ _ _ _ q38 q39 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q44 := @Cash.Proof.hpos ℝ q7 (⟨100000000, 0, 69314718⟩) rfl
   have q45 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q46 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q47 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q48 := Cash.L.log2Upper _ _ q45 (Cash.Proof.left1 _ _ _ _ _ q46 q47)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q50 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q50 rfl
   have q52 := Cash.Proof.mulL _ _ _ _ _ _ q49 q51 (@Cash.Proof.aj ℝ _ _ _)
   have q53 := Cash.L.posScaleD _ _ _ 1 q44 q52 (Cash.L.packD _ _ q48)
   have q54 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q53
   have q55 := @Cash.Proof.hpos ℝ q7 (⟨21382694429513744973647, 0, 2499999999999⟩) rfl
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨21382694429513744973647, 0, 2499999999999⟩) (⟨21382694429513744973647, 0, 2499999999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨21382694429513744973647, 0, 2499999999999⟩) (⟨0, 308487067941713, 24999⟩) q50 rfl
   have q58 := Cash.Proof.mulL _ _ _ _ _ _ q56 q57 (@Cash.Proof.aj ℝ _ _ _)
   let q59 := Cash.Proof.pre (log ε) 1 Cash.Proof.eps
   have q60 := @Cash.Proof.cLeaf ℝ q7 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
   have q63 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 ε) (@Cash.Proof.normAtom ℝ q7 (log ε))
   have q64 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q65 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
   have q66 := @Cash.L.topD ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q67 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q68 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q69 := Cash.Proof.both _ _ _ _ _ _ _ q67 q68 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q70 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 ε) q70
   have q72 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
   have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) q71 q72
   have q74 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q73 hle
   have q76 := fun (q61 : Cash.L.D q62 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q63 (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q64 q65) (@Cash.Proof.azr ℝ q7 q62) 1 _ 6 _ (Cash.L.packD _ _ q17) q66
     (Cash.L.negD _ _ 5 q69 (Cash.L.packD _ _ q74)) q61 rfl
   let q77 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
   have q78 := @Cash.L.unpackD ℝ q7 q77 Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q60 (Cash.L.refute _ _ q76))
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ q7 q59) rfl
   have q80 := Cash.Proof.hmul _ _ _ _ _ q78 (@Cash.Proof.hpos ℝ q7 (⟨3, 0, 0⟩) rfl) q79
   have q81 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q54 q55 q58) q80 (@Cash.Proof.aj ℝ _ _ _)
   have q82 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)
   have q83 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50000, 0, 0⟩) q83 rfl
   have q85 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨232193, 0, 0⟩) (⟨1, 0, 0⟩) (⟨232193, 0, 0⟩) q85 rfl
   have q87 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000, 0⟩) (⟨50000, 0, 0⟩) rfl
   have q88 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨232193, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q89 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q82 q45 (@Cash.Proof.hpos ℝ q7 (⟨25, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q84 q86 (Cash.Proof.left1 _ _ _ _ _ q87 q88) (@Eq.refl Bool true)
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨232193, 0, 0⟩) (⟨1, 0, 232192⟩) (⟨1, 0, 0⟩) q50 rfl
   have q91 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 50000, 0⟩) (⟨1, 0, 232192⟩) (⟨0, 50000, 232192⟩) q91 rfl
   have q93 := Cash.Proof.mulL _ _ _ _ _ _ q90 q92 (@Cash.Proof.aj ℝ _ _ _)
   have q94 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 232192⟩) rfl) q93 (Cash.L.packD _ _ q89)
   have q95 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 50000, 232192⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q94
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨232193, 0, 49999⟩) (⟨232193, 0, 49999⟩) q50 rfl
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 50000, 232192⟩) (⟨232193, 0, 49999⟩) (⟨0, 1, 0⟩) q91 rfl
   have q98 := Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@Cash.Proof.aj ℝ _ _ _)
   have q99 := Cash.Proof.hmul _ _ _ _ _ q95 (@Cash.Proof.hpos ℝ q7 (⟨232193, 0, 49999⟩) rfl) q98
   have q100 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 308487067941713, 24999⟩) (⟨232193, 0, 49999⟩) (⟨0, 616974135651233, 49999⟩) rfl
   have q101 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨21382694429513744973647, 0, 2499999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 616974135651233, 49999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q102 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 3, 0⟩ q59) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q103 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨21382694429513744973647, 0, 2499999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 616974135651233, 49999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 0⟩ q59) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q104 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q100 q101) q102 q103
   have q105 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q81 q99 q104
   let q107 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q11) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 1⟩ q59) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
   have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 99⟩) (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨4, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q111 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q112 := Cash.L.assemble _ _ _ _ _ _ q45 q45 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q110 q111
   have q113 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q114 := Cash.L.assemble _ _ _ _ _ _ q82 q112 (@Cash.Proof.hpos ℝ q7 (⟨25, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q109 q113
   have q115 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q116 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q117 := Cash.Proof.both _ _ _ _ _ _ _ q115 q116 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q118 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q114 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 99⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨100, 0, 0⟩) rfl) q108 q117
   have q119 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q120 := @Cash.Proof.cLeaf ℝ q7 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q121 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q122 := Cash.Proof.both _ _ _ _ _ _ _ q120 q121 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q123 := Cash.Proof.left1 _ _ _ _ _ q122 (@Cash.Proof.azr ℝ q7 q36)
   have q124 := Cash.Proof.both _ _ _ _ _ _ _ q119 q123 (@Cash.Proof.azl ℝ q7 q36)
   have q125 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q63 q118 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q10) q13 (@Cash.Proof.right1 ℝ _ _ _ q62 _ _ (@Cash.Proof.aj ℝ _ q62 _) (@Cash.Proof.aj ℝ _ _ _)) q124
   have q126 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 99⟩) rfl) q13 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q17))
   have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q50 rfl
   have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q11) rfl
   have q129 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q59) rfl
   have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
   have q131 := Cash.Proof.mulL _ _ _ _ _ _ q129 q130 (@Cash.Proof.aj ℝ _ q77 _)
   let q132 := Cash.Proof.node q77 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q133 := Cash.Proof.mulL _ _ _ _ _ _ q128 q131 (@Cash.Proof.aj ℝ q7 q36 q132)
   have q134 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q36 q132)
   have q136 := fun (q106 : Cash.L.D q107 3) => have q135 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q127 q133 q134) q106 :); (Cash.L.orClash _ _ _ _ q125 q126 q135 :)
   have q137 := @Cash.L.unpackD ℝ q7 q107 Cash.Proof.Kind.eq (Cash.L.refute _ _ q136)
   have q138 := Cash.Proof.heqMul _ _ _ q137 (Cash.Proof.mulL _ _ _ _ _ _ q127 q133 q134)
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 127⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q7 q59) rfl
   have q140 := Cash.Proof.mLeaf _ _ _ (⟨128, 0, 0⟩) (⟨1, 0, 127⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 127⟩) (⟨1, 0, 127⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
   have q142 := Cash.Proof.mulL _ _ _ _ _ _ q140 q141 (@Cash.Proof.aj ℝ _ _ _)
   let q143 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 127⟩ q8)
   have q144 := @Cash.Proof.aj ℝ q7 q143 (Cash.Proof.leaf ⟨0, 1, 31⟩ q59)
   have q145 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q146 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q7 4) q145
   have q147 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log ε)) q60
   have q148 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) q77
   have q149 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 32) q147 q148
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨32, 0, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q59) rfl
   let q152 := Cash.Proof.leaf ⟨4, 0, 0⟩ q59
   have q153 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 128, 0⟩ Cash.Proof.eps) q152
   have q154 := Cash.Proof.normMul _ _ _ _ _ q146 q149 (Cash.Proof.mulR _ _ _ _ _ _ q150 q151 q153)
   have q155 := Cash.Proof.normSub _ _ _ _ _ q154 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q38) (@Cash.Proof.left0 ℝ _ _ q152 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q152))
   have q156 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q155 (And.right (Cash.L.Rules.exp q3))
   have q157 := @Cash.Proof.cLeaf ℝ q7 q59 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q158 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
   have q159 := Cash.Proof.both _ _ _ _ _ _ _ q158 q35 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q160 := Cash.Proof.both _ _ _ _ _ _ _ q159 q157 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q161 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 127⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q142 q139 q144) (Cash.L.negD _ _ 4 q160 (Cash.L.packD _ _ q156))
   have q162 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q143 (Cash.Proof.leaf ⟨0, 1, 31⟩ q59)) Cash.Proof.Kind.eq q161
   have q163 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 31⟩) (⟨0, 128, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q59) rfl
   have q164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 127⟩) (⟨0, 128, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
   have q166 := Cash.Proof.mulL _ _ _ _ _ _ q164 q165 (@Cash.Proof.aj ℝ _ _ _)
   let q167 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
   have q168 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 128, 0⟩ Cash.Proof.eps) q167) q152
   have q169 := Cash.Proof.heqMul _ _ _ q162 (Cash.Proof.mulL _ _ _ _ _ _ q166 q163 q168)
   have q170 := @Cash.Proof.hpos ℝ q7 (⟨50000000, 0, 34657358⟩) rfl
   have q171 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q172 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q173 := Cash.L.log2Lower _ _ q45 (Cash.Proof.left0 _ _ _ _ _ q171 q172)
   have q174 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q175 := Cash.Proof.both _ _ _ _ _ _ _ q171 q174 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q176 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q177 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q50 rfl
   have q178 := Cash.Proof.mulL _ _ _ _ _ _ q176 q177 (@Cash.Proof.aj ℝ _ _ _)
   have q179 := Cash.L.posScaleD _ _ _ 2 q170 q178 (Cash.L.negD _ _ 1 q175 (Cash.L.packD _ _ q173))
   have q180 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q181 := Cash.Proof.both _ _ _ _ _ _ _ q67 q180 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q182 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q181 q179)
   have q183 := @Cash.Proof.hpos ℝ q7 (⟨21382694109513744973647, 0, 2499999999999⟩) rfl
   have q184 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨21382694109513744973647, 0, 2499999999999⟩) (⟨0, 21382694109513744973647, 2499999999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q185 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨21382694109513744973647, 0, 2499999999999⟩) (⟨616974135551233, 0, 49999⟩) q50 rfl
   have q186 := Cash.Proof.mulL _ _ _ _ _ _ q184 q185 (@Cash.Proof.aj ℝ _ _ _)
   have q187 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨0, 128, 0⟩) (⟨0, 21382694109513744973647, 2499999999999⟩) (⟨0, 21382694429513744973647, 2499999999999⟩) rfl
   have q188 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 21382694429513744973647, 2499999999999⟩ Cash.Proof.eps) q167
   let q189 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 21382694429513744973647, 2499999999999⟩ Cash.Proof.eps) q167
   have q190 := @Cash.Proof.aj ℝ q7 q189 (Cash.Proof.leaf ⟨616974135551233, 0, 49999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q191 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q187 q188) q190
   have q192 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q189 (Cash.Proof.leaf ⟨616974135551233, 0, 49999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q152
   have q193 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q169 (Cash.Proof.hmul _ _ _ _ _ q182 q183 q186) (Cash.Proof.left0 _ _ _ _ _ q191 q192)
   have q194 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨616974135551233, 0, 49999⟩) (⟨616974135651233, 0, 49999⟩) rfl
   have q195 := @Cash.Proof.aj ℝ q7 q189 (Cash.Proof.leaf ⟨616974135651233, 0, 49999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q196 := @Cash.Proof.aLeaf ℝ q7 q59 (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨3, 0, 0⟩) rfl
   have q197 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨3, 0, 0⟩ q59) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q198 := Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ q59) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q199 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q196 q197) (@Cash.Proof.aj ℝ q7 q36 q198)
   have q200 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q189 (Cash.Proof.leaf ⟨616974135651233, 0, 49999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node q36 q198)
   have q201 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q194 q195) q199 q200
   have q202 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q138 q193 q201
   have q203 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 616974135651233, 49999⟩) (⟨616974135651233, 0, 49999⟩) rfl
   have q204 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨21382694429513744973647, 0, 2499999999999⟩) (⟨0, 21382694429513744973647, 2499999999999⟩) rfl
   have q205 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 21382694429513744973647, 2499999999999⟩ Cash.Proof.eps) q167 (Cash.Proof.leaf ⟨21382694429513744973647, 0, 2499999999999⟩ Cash.Proof.eps) Cash.Proof.z q167 q204
     (@Cash.Proof.azl ℝ q7 q167)
   have q206 := Cash.Proof.both _ _ _ _ _ _ _ q205 q203 (@Cash.Proof.azr ℝ q7 q167)
   have q207 := @Cash.Proof.cLeaf ℝ q7 q59 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
   have q208 := Cash.Proof.both _ _ _ _ _ _ _ q207 q116 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q209 := Cash.Proof.right1 _ _ _ _ _ q208 (@Cash.Proof.azr ℝ q7 q36)
   have q210 := Cash.Proof.both _ _ _ _ _ _ _ q206 q209 (@Cash.Proof.aj ℝ q7 q167 q36)
   have q211 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q105 q202 q210
   have q213 := fun (q1 : ¬q4 ≤ ε / 100) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (Cash.Proof.negLE _ _ _ q1) :); have q42 := (fun (q6 : Cash.L.D q12 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
     (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q10) q32 q34 q37 _ _ 2 5 q18 (@Cash.L.topD ℝ q7 q25) (Cash.L.negD _ _ 1 q31 (Cash.L.packD _ _ q28)) (Cash.L.negD _ _ _ q40 q6) (@Eq.refl Bool true) :);
     have q43 := (@Cash.L.unpackD ℝ q7 q12 Cash.Proof.Kind.gt (Cash.L.refute _ _ q42) :); have q212 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q43 q211 q40 :); (Cash.Proof.hfalse q212 :)
   exact Classical.byContradiction q213)

set_option maxHeartbeats 4000000 in
/-- Transaction on a lane for the seed gate. -/
lemma seed
    (hs : Scale m L a) (hε : 0 < ε) (hle : ε ≤ 1) (hD : f.B ≤ D)
    (hx : ∀ i s, Cube w (x i s))
    (hp : ∀ i s, Cube w (p i s)) :
    G.Win (0.9 * (L * ε)) (fun U =>
      ∃ y : G.Ω → 𝓞 K,
        (∀ s, Cube (L*w + L * (D * log (2*L/ε))) (y s)) ∧
        ∀ v ∈ U, Prefix m (seedPrecision ε) (ϖ:K) (fun _ => 1)
          (fun i => v.oe (x i)) (fun i => v.oe (p i)) (v.oe y)) := by
  have size {z : 𝓞 K} (h : Cube w z) (σ : Arch K) : ‖σ z‖ ≤ exp w :=
    (norm_le_har (h σ) (h _)).trans (by (set_option backward.isDefEq.respectTransparency false in
                                         have q5 := fun (q1 : ¬rexp w / 2 ≤ rexp w) => have q2 : (0 : ℝ) < (rexp w) := ((exp_pos w) :); have q3 : ((rexp w) : ℝ) < (rexp w / 2) := ((not_le.mp q1) :);
                                           (lt_irrefl _ (by linear_combination q2 + 2 * q3 : (0 : ℝ) < 0) :)
                                         exact Classical.byContradiction q5))
  have hL : 1 ≤ L := hs.pos.trans_le hs.lower

  refine ((f.integral G hs (seed_big hε hle)
    (fun i s => size (hx i s)) (fun i s => size (hp i s))
    (t := fun _ => 1) (fun i => ⟨i.val,i.isLt.le,by simp⟩)).win.weaken
      (by (set_option backward.isDefEq.respectTransparency false in
           let q2 := seedPrecision ε + 1
           let q3 := -q2
           let q4 := rexp q3
           let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
           have q6 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
           have q7 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨9, 0, 0⟩ Cash.Proof.eps)
           have q8 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
           have q9 := Cash.Proof.mLeaf _ _ _ (⟨198120, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198120, 0, 0⟩) q8 rfl
           have q10 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨9, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
           have q11 := Cash.Proof.mLeaf _ _ _ (⟨62500, 0, 0⟩) (⟨1, 0, 0⟩) (⟨62500, 0, 0⟩) q10 rfl
           have q12 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 198120, 0⟩) (⟨198120, 0, 0⟩) rfl
           have q13 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨62500, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨9, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           have q14 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q6 q7 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨9, 0, 0⟩) rfl) q9 q11 (Cash.Proof.left1 _ _ _ _ _ q12 q13) (@Eq.refl Bool true)
           have q15 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨9, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
           have q16 := Cash.Proof.mLeaf _ _ _ (⟨62500, 0, 0⟩) (⟨1, 0, 62499⟩) (⟨1, 0, 0⟩) q15 rfl
           have q17 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
           have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 198120, 0⟩) (⟨1, 0, 62499⟩) (⟨0, 9906, 3124⟩) q17 rfl
           have q19 := Cash.Proof.mulL _ _ _ _ _ _ q16 q18 (@Cash.Proof.aj ℝ _ _ _)
           have q20 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 62499⟩) rfl) q19 (Cash.L.packD _ _ q14)
           have q21 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨9, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 9906, 3124⟩ (Cash.Proof.pre (Cash.L.Lg
             (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q20
           have q22 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
           have q23 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q24 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
           have q25 := Cash.L.log2Upper _ _ q6 (Cash.Proof.left1 _ _ _ _ _ q23 q24)
           have q26 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
           have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q17 rfl
           have q28 := Cash.Proof.mulL _ _ _ _ _ _ q26 q27 (@Cash.Proof.aj ℝ _ _ _)
           have q29 := Cash.L.posScaleD _ _ _ 1 q22 q28 (Cash.L.packD _ _ q25)
           have q30 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q29
           have q31 := @Cash.Proof.hpos ℝ q5 (⟨29688449090777512582432083, 0, 13020781249999999⟩) rfl
           have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨29688449090777512582432083, 0, 13020781249999999⟩) (⟨29688449090777512582432083, 0, 13020781249999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
           have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨29688449090777512582432083, 0, 13020781249999999⟩) (⟨0, 856627553832469914, 260415624⟩) q17 rfl
           have q34 := Cash.Proof.mulL _ _ _ _ _ _ q32 q33 (@Cash.Proof.aj ℝ _ _ _)
           let q36 : ℝ := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)
           let q37 := Cash.Proof.pre (Cash.L.Lg q36) 1 Cash.Proof.eps
           let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
           have q39 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q40 := Cash.Proof.left0 _ _ _ _ _ q39 (@Cash.Proof.azl ℝ q5 q36)
           have q41 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
           have q42 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q43 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q44 := Cash.Proof.both _ _ _ _ _ _ _ q42 q43 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
           have q45 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q46 := Cash.Proof.both _ _ _ _ _ _ _ q39 q45 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
           have q47 := @Cash.Proof.sendCmp ℝ q5 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 L hL
           have q48 := Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q36 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normNat ℝ _ 1) q42) (@Cash.Proof.ajs ℝ _ q36 _)) q47
           have q49 := Cash.L.negD _ _ 6 q44 (Cash.L.negD _ _ 5 q46 (Cash.L.packD _ _ q48))
           have q51 := fun (q35 : Cash.L.D q38 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q36) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q40 (@Cash.Proof.azr ℝ q5 q38) _ 1 5 _
             (@Cash.L.topD ℝ q5 q36) q41 q49 q35 rfl
           have q52 := @Cash.L.unpackD ℝ q5 q38 Cash.Proof.Kind.ge (Cash.L.refute _ _ q51)
           let q54 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
           let q55 := Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre ε 1 Cash.Proof.eps)
           let q56 := Cash.Proof.leaf ⟨9, 0, 9⟩ q55
           let q57 := Cash.Proof.pre (Cash.L.Lg q56) 1 Cash.Proof.eps
           let q58 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q54) (Cash.Proof.leaf ⟨0, 1, 0⟩ q57)
           have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9, 0, 9⟩) (⟨9, 0, 9⟩) (@Cash.Proof.epsR ℝ q5 q55) rfl
           let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
           have q62 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre ε 1 Cash.Proof.eps)
           have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast L) _ _ _ 1 q62) rfl
           have q66 := fun (q64 : Cash.L.D q36 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q36) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q40 (@Cash.Proof.azr ℝ q5 q38) _ 1 5 _ q64 q41 q49
             (@Cash.L.topD ℝ q5 q38) rfl
           have q67 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
           have q68 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
           have q69 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 ε) q67 q68
           have q70 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q69 hε
           have q72 := fun (q60 : Cash.L.D q61 6) => Cash.L.Product.conflict _ _ _ q63 _ 1 _ (Cash.L.refute _ _ q66) (Cash.L.packD _ _ q70) q60 rfl
           have q73 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨9, 0, 9⟩) rfl) q59 (Cash.L.refute _ _ q72)
           have q74 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
           have q75 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q5 10)
           have q76 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
           have q77 := Cash.Proof.mLeaf _ _ _ (⟨9, 0, 0⟩) (⟨1, 0, 9⟩) (⟨9, 0, 9⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
           have q78 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 9) (Cash.Proof.invConst _ _ _ q75 q76) q77
           have q79 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (Nat.cast 9) (10 ^ 1)) q78
           have q80 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast L)) (@Cash.Proof.normAtom ℝ q5 ε) q63
           have q81 := Cash.Proof.mLeaf _ _ _ (⟨9, 0, 9⟩) (⟨1, 0, 0⟩) (⟨9, 0, 9⟩) (@Cash.Proof.epsL ℝ q5 q55) rfl
           have q82 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q5 9 1) q79) q80 q81
           have q83 := @Cash.Proof.cLeaf ℝ q5 q55 (⟨9, 0, 9⟩) (⟨0, 9, 9⟩) rfl
           let q84 := Cash.Proof.pre q4 1 Cash.Proof.eps
           let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q84
           let q86 := Cash.Proof.leaf ⟨0, 9, 9⟩ q55
           have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (Cash.Proof.normNeg _ _ _ q82 q83) (@Cash.Proof.aj ℝ q5 q85 q86)
           have q89 := @Cash.Proof.cLeaf ℝ q5 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q90 := @Cash.Proof.cLeaf ℝ q5 q55 (⟨0, 9, 9⟩) (⟨9, 0, 9⟩) rfl
           let q91 := Cash.Proof.leaf ⟨0, 1, 0⟩ q84
           have q92 := @Cash.Proof.both ℝ _ q85 q86 q91 q56 Cash.Proof.z Cash.Proof.z Cash.Proof.z q89 q90 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
           have q93 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (@Cash.Proof.normAtom ℝ _ _)
           have q94 := @Cash.Proof.cLeaf ℝ q5 q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q95 := @Cash.Proof.left0 ℝ _ q91 q56 q85 Cash.Proof.z q56 q94 (@Cash.Proof.azl ℝ q5 q56)
           have q96 := @Cash.Proof.cLeaf ℝ q5 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           let q97 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
           have q98 := Cash.Proof.left0 _ _ _ _ _ q96 (@Cash.Proof.azl ℝ q5 q97)
           have q99 := @Cash.Proof.cLeaf ℝ q5 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q100 := @Cash.Proof.cLeaf ℝ q5 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q101 := Cash.Proof.both _ _ _ _ _ _ _ q99 q100 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
           let q108 := Cash.Proof.pre (Cash.L.Lg q61) 1 Cash.Proof.eps
           let q109 := Cash.Proof.leaf ⟨1, 0, 0⟩ q108
           let q110 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
           let q111 := Cash.Proof.pre (log ε) 1 Cash.Proof.eps
           let q112 := Cash.Proof.leaf ⟨0, 1, 0⟩ q111
           let q113 := Cash.Proof.node q110 q112
           let q114 := Cash.Proof.node q109 q113
           have q115 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 ε) (@Cash.Proof.normAtom ℝ q5 (log ε))
           let q116 := Cash.Proof.leaf ⟨1, 0, 0⟩ q111
           have q117 := @Cash.Proof.cLeaf ℝ q5 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q118 := @Cash.Proof.cLeaf ℝ q5 q111 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q119 := Cash.Proof.both _ _ _ _ _ _ _ q117 q118 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
           have q120 := @Cash.Proof.left1 ℝ _ q109 q113 (Cash.Proof.node q38 q116) Cash.Proof.z q109 q119 (@Cash.Proof.azr ℝ q5 q109)
           have q121 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q36) q115 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q61) q63 (@Cash.Proof.aj ℝ q5 q38 q116) q120
           have q122 := @Cash.L.weaken ℝ _ q61 1 3 rfl (Cash.L.refute _ _ q72)
           have q123 := fun (q107 : Cash.L.D q114 3) => Cash.L.orClash _ _ _ _ q121 q122 q107
           have q124 := @Cash.L.unpackD ℝ q5 q114 Cash.Proof.Kind.eq (Cash.L.refute _ _ q123)
           have q125 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
           have q126 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
           have q127 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           have q128 := Cash.L.log2Lower _ _ q6 (Cash.Proof.left0 _ _ _ _ _ q126 q127)
           have q129 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q130 := Cash.Proof.both _ _ _ _ _ _ _ q126 q129 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
           have q131 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
           have q132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q17 rfl
           have q133 := Cash.Proof.mulL _ _ _ _ _ _ q131 q132 (@Cash.Proof.aj ℝ _ _ _)
           have q134 := Cash.L.posScaleD _ _ _ 2 q125 q133 (Cash.L.negD _ _ 1 q130 (Cash.L.packD _ _ q128))
           have q135 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
           have q136 := Cash.Proof.both _ _ _ _ _ _ _ q42 q135 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
           have q137 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q136 q134)
           have q138 := @Cash.Proof.hpos ℝ q5 (⟨29688448661091731332432083, 0, 13020781249999999⟩) rfl
           have q139 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨29688448661091731332432083, 0, 13020781249999999⟩) (⟨0, 29688448661091731332432083, 13020781249999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
           have q140 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨29688448661091731332432083, 0, 13020781249999999⟩) (⟨856627553792882237, 0, 260415624⟩) q17 rfl
           have q141 := Cash.Proof.mulL _ _ _ _ _ _ q139 q140 (@Cash.Proof.aj ℝ _ _ _)
           have q142 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
           have q143 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
           have q144 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q143 rfl
           have q145 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193494, 0, 0⟩) q8 rfl
           have q146 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 0⟩) (⟨83333, 0, 0⟩) rfl
           have q147 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨193494, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           have q148 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q142 q6 (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q144 q145 (Cash.Proof.left0 _ _ _ _ _ q146 q147) (@Eq.refl Bool true)
           have q149 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨193494, 0, 0⟩) (⟨0, 193494, 0⟩) rfl
           have q150 := Cash.Proof.both _ _ _ _ _ _ _ q146 q149 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
           have q151 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
           have q152 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 83332⟩) (⟨1, 0, 0⟩) q151 rfl
           have q153 := Cash.Proof.mLeaf _ _ _ (⟨0, 193494, 0⟩) (⟨1, 0, 83332⟩) (⟨0, 193494, 83332⟩) q17 rfl
           have q154 := Cash.Proof.mulL _ _ _ _ _ _ q152 q153 (@Cash.Proof.aj ℝ _ _ _)
           have q155 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 83332⟩) rfl) q154 (Cash.L.negD _ _ 1 q150 (Cash.L.packD _ _ q148))
           have q156 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q157 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 193494, 83332⟩) (⟨193494, 0, 83332⟩) rfl
           have q158 := Cash.Proof.both _ _ _ _ _ _ _ q156 q157 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
           have q159 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨193494, 0, 83332⟩ (Cash.Proof.pre
             (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q158 q155)
           have q160 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨856627553792882237, 0, 260415624⟩) (⟨193494, 0, 83332⟩) (⟨856627554397550987, 0, 260415624⟩) rfl
           have q161 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 29688448661091731332432083, 13020781249999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
             ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           have q162 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 29688448661091731332432083, 13020781249999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
             ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨856627554397550987, 0, 260415624⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           have q163 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q137 q138 q141) q159 (Cash.Proof.both _ _ _ _ _ _ _ q161 q160 q162)
           have q164 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q124 q163 (@Cash.Proof.both ℝ _ q109 q113 _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q109 _ _ (@Cash.Proof.ajs ℝ _ q109 _) (@Cash.Proof.aj ℝ _ _ _))
             (@Cash.Proof.left0 ℝ _ q110 q112 _ _ _ (@Cash.Proof.aj ℝ _ q110 _) (@Cash.Proof.aj ℝ _ _ q112)) (@Cash.Proof.aj ℝ _ _ _))
           have q165 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 32⟩) (⟨0, 1, 32⟩) (@Cash.Proof.epsR ℝ q5 q111) rfl
           have q166 := Cash.Proof.mLeaf _ _ _ (⟨33, 0, 0⟩) (⟨1, 0, 32⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
           have q167 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 32⟩) (⟨1, 0, 32⟩) (@Cash.Proof.epsR ℝ q5 q54) rfl
           have q168 := Cash.Proof.mulL _ _ _ _ _ _ q166 q167 (@Cash.Proof.aj ℝ _ _ _)
           let q169 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 32⟩ q54)
           have q170 := @Cash.Proof.aj ℝ q5 q169 (Cash.Proof.leaf ⟨0, 1, 32⟩ q111)
           have q171 := @Cash.Proof.cLeaf ℝ q5 q111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q172 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log ε)) q171
           have q173 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) q112
           have q174 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 32) q172 q173
           have q175 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (⟨33, 0, 0⟩) rfl
           have q176 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨33, 0, 0⟩ Cash.Proof.eps) q112
           have q177 := Cash.Proof.normAdd _ _ _ _ _ q174 (@Cash.Proof.normOne ℝ q5) (Cash.Proof.left0 _ _ _ _ _ q175 q176)
           have q178 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨33, 0, 0⟩) (⟨0, 33, 0⟩) rfl
           have q179 := Cash.Proof.both _ _ _ _ _ _ _ q178 q118 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
           have q180 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg q2 _ _ q177 q179) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q99) (@Cash.Proof.left0 ℝ _ _ q116 _ _ _ (@Cash.Proof.aj ℝ _ _ _)
             (@Cash.Proof.aj ℝ _ _ q116))
           have q181 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q180 (And.right (Cash.L.Rules.exp q3))
           have q182 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 33, 0⟩) (⟨33, 0, 0⟩) rfl
           have q183 := Cash.Proof.both _ _ _ _ _ _ _ q182 q96 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
           have q184 := Cash.Proof.both _ _ _ _ _ _ _ q183 q171 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
           have q185 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 32⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q168 q165 q170) (Cash.L.negD _ _ 4 q184 (Cash.L.packD _ _ q181))
           have q186 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q169 (Cash.Proof.leaf ⟨0, 1, 32⟩ q111)) Cash.Proof.Kind.eq q185
           have q187 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 32⟩) (⟨0, 33, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q111) rfl
           have q188 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 33, 0⟩) (⟨0, 33, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
           have q189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 32⟩) (⟨0, 33, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q54) rfl
           have q190 := Cash.Proof.mulL _ _ _ _ _ _ q188 q189 (@Cash.Proof.aj ℝ _ _ _)
           let q191 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
           have q192 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 33, 0⟩ Cash.Proof.eps) q191) q116
           have q193 := Cash.Proof.heqMul _ _ _ q186 (Cash.Proof.mulL _ _ _ _ _ _ q190 q187 q192)
           let q195 := Cash.Proof.leaf ⟨0, 1, 0⟩ q108
           let q196 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q195) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩
             (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨9, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q97)
           have q197 := Cash.Proof.mLeaf _ _ _ (⟨9, 0, 9⟩) (⟨10, 0, 0⟩) (⟨9, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
           have q198 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
           have q199 := Cash.L.assemble _ _ _ _ _ _ q6 q142 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) q198 (@Cash.Proof.ajs ℝ _ _ _)
           have q200 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q201 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨9, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           have q202 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨9, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           have q203 := Cash.Proof.both _ _ _ _ _ _ _ q200 (Cash.Proof.left1 _ _ _ _ _ q23 q201) q202
           have q204 := Cash.L.ratio _ _ _ _ _ _ q7 q199 (@Cash.Proof.hpos ℝ q5 (⟨9, 0, 9⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨10, 0, 0⟩) rfl) q197 q203
           have q205 := @Cash.Proof.cLeaf ℝ q5 q108 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q206 := Cash.Proof.both _ _ _ _ _ _ _ q156 q205 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
           have q207 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨9, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q208 := Cash.Proof.both _ _ _ _ _ _ _ q207 q129 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
           have q209 := Cash.Proof.left0 _ _ _ _ _ q208 (@Cash.Proof.azl ℝ q5 q97)
           have q210 := Cash.Proof.both _ _ _ _ _ _ _ q206 q209 (@Cash.Proof.azl ℝ q5 q97)
           have q211 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q204 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q61) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q56) q81 (@Cash.Proof.left0 ℝ _ _ _ q109 _ _ (@Cash.Proof.aj ℝ _ _ q109)
             (@Cash.Proof.aj ℝ _ _ _)) q210
           have q212 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨9, 0, 9⟩) rfl) q59 q122
           have q213 := fun (q194 : Cash.L.D q196 3) => Cash.L.orClash _ _ _ _ q211 q212 q194
           have q214 := @Cash.L.unpackD ℝ q5 q196 Cash.Proof.Kind.eq (Cash.L.refute _ _ q213)
           have q215 := @Cash.Proof.ajs ℝ q5 q191 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           let q216 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q191
           have q217 := Cash.Proof.right0 _ _ _ _ _ q215 (@Cash.Proof.aj ℝ q5 q216 q195)
           let q218 := Cash.Proof.node q216 q195
           have q219 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 33, 0⟩ Cash.Proof.eps) q218
           let q220 := Cash.Proof.node q116 q97
           have q221 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨9, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
             (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q220
           have q222 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q116 q97) q221
           have q223 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 33, 0⟩ Cash.Proof.eps) q218) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
             ⟨9, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q220)
           have q224 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q217 q219) q222 q223
           have q225 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨0, 29688448661091731332432083, 13020781249999999⟩) (⟨0, 33, 0⟩) (⟨0, 29688449090777512582432083, 13020781249999999⟩) rfl
           have q226 := @Cash.Proof.cLeaf ℝ q5 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q227 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q191 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
             ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q191 q200 (@Cash.Proof.azl ℝ q5 q191)
           have q228 := Cash.Proof.both _ _ _ _ _ _ _ q227 q226 (@Cash.Proof.azr ℝ q5 q191)
           have q229 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 29688449090777512582432083, 13020781249999999⟩ Cash.Proof.eps) q191
           have q230 := Cash.Proof.right0 _ _ _ _ _ q118 (@Cash.Proof.azl ℝ q5 q97)
           have q231 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨856627554397550987, 0, 260415624⟩) (⟨1, 0, 0⟩) (⟨856627554657966612, 0, 260415624⟩) rfl
           have q232 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨9, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨856627554657966612, 0, 260415624⟩ (Cash.Proof.pre (Cash.L.Lg
             (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           have q233 := @Cash.Proof.aj ℝ q5 q110 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨9, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨856627554657966612, 0, 260415624⟩
             (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
           have q234 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q231 q232) q233
           have q235 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q110 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨9, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
             ⟨856627554657966612, 0, 260415624⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) q97
           have q236 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q225 q228 q229) (Cash.Proof.both _ _ _ _ _ _ _ q234 q230 q235) (@Cash.Proof.aj ℝ _ _ _)
           have q237 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q164 (Cash.Proof.hadd _ _ _ _ _ q193 q214 q224) q236
           have q238 := @Cash.Proof.cLeaf ℝ q5 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q239 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 856627553832469914, 260415624⟩) (⟨856627554657966612, 0, 260415624⟩) (⟨9906, 0, 3124⟩) rfl
           have q240 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨9, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨9906, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           have q241 := @Cash.Proof.azl ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨9, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨9906, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg
             (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
           have q242 := Cash.Proof.both _ _ _ _ _ _ _ q238 (Cash.Proof.right1 _ _ _ _ _ q239 q240) q241
           have q243 := @Cash.Proof.azr ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨9, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨9906, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg
             (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
           have q244 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨29688449090777512582432083, 0, 13020781249999999⟩) (⟨0, 29688449090777512582432083, 13020781249999999⟩) rfl
           have q245 := Cash.Proof.both _ _ _ _ _ _ _ q244 q99 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
           have q246 := Cash.Proof.both _ _ _ _ _ _ _ q245 (Cash.Proof.both _ _ _ _ _ _ _ q242 q100 q243) q241
           have q249 := fun (q1 : ¬q4 ≤ 0.9 * (Nat.cast L * ε)) => have q88 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q87 (@Cash.Proof.negLE ℝ _ q4 _ q1) :); have q103 := (fun (q53 : Cash.L.D q58 6) =>
             Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q56) q93 q95 q98 _ _ 2 5 q73 (@Cash.L.topD ℝ q5 q85) (Cash.L.negD _ _ 1 q92 (Cash.L.packD _ _ q88)) (Cash.L.negD _ _ _ q101 q53)
             (@Eq.refl Bool true) :); have q104 := (@Cash.L.unpackD ℝ q5 q58 Cash.Proof.Kind.gt (Cash.L.refute _ _ q103) :); have q105 := (Cash.Proof.hadd _ _ _ _ _ q52 q104 (@Cash.Proof.right1 ℝ _ _ _ q38 _ _ (@Cash.Proof.aj ℝ _ q38 _)
             (@Cash.Proof.aj ℝ _ _ _)) :); have q106 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q30 q31 q34) q105 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
             (@Cash.Proof.right0 ℝ _ q38 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ q38) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q247 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q106 q237 q246 :);
             have q248 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q247 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
             (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q248 :)
           exact Classical.byContradiction q249))).map ?_
  rintro U ⟨y,hy,g⟩
  refine ⟨y,fun s σ => (abs_har_le ..).trans
    ((mul_le_mul_of_nonneg_left (hy s σ) (by (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              have q5 := fun (q1 : @Not (@LE.le ℝ _ 0 2)) => have q3 : (2 : ℝ) < 0 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 : (0 : ℝ) < 0) :)
                                              exact Classical.byContradiction q5))).trans ?_),g⟩
  have : seedPrecision ε + log L + 2 ≤ 100 * log (2*L/ε) := by
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
     let q4 := log (2 * Nat.cast L / ε)
     let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q6 := Cash.Proof.pre (log ε) 1 Cash.Proof.eps
     have q7 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 33⟩) (⟨0, 1, 33⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
     have q8 := Cash.Proof.mLeaf _ _ _ (⟨34, 0, 0⟩) (⟨1, 0, 33⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     let q9 := Cash.Proof.pre (log (Nat.cast L)) 1 Cash.Proof.eps
     have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 33⟩) (⟨1, 0, 33⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
     have q11 := Cash.Proof.mulL _ _ _ _ _ _ q8 q10 (@Cash.Proof.aj ℝ _ _ _)
     let q12 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 33⟩ q9)
     have q13 := @Cash.Proof.aj ℝ q5 q12 (Cash.Proof.leaf ⟨0, 1, 33⟩ q6)
     let q14 := Cash.Proof.pre q4 1 Cash.Proof.eps
     have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 100, 0⟩) (⟨1, 0, 33⟩) (⟨0, 50, 16⟩) (@Cash.Proof.epsR ℝ q5 q14) (@Eq.refl Bool true)
     let q16 := Cash.Proof.node q12 (Cash.Proof.leaf ⟨0, 1, 33⟩ q6)
     let q17 := Cash.Proof.leaf ⟨0, 50, 16⟩ q14
     have q18 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q11 q7 q13) q15 (@Cash.Proof.aj ℝ q5 q16 q17)
     have q19 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log ε)) q19
     let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
     have q22 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) q21
     have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 32) q20 q22
     let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
     have q25 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) q24
     have q26 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) q24) q21
     have q27 := Cash.Proof.normAdd _ _ _ _ _ q23 (@Cash.Proof.normAtom ℝ q5 (log (Nat.cast L))) (Cash.Proof.left0 _ _ _ _ _ q25 q26)
     have q28 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨2, 0, 0⟩) (⟨34, 0, 0⟩) rfl
     have q29 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨34, 0, 0⟩ Cash.Proof.eps) q24
     have q30 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨34, 0, 0⟩ Cash.Proof.eps) q24) q21
     have q31 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q28 q29) q30
     have q32 := Cash.Proof.normAdd (seedPrecision ε + log (Nat.cast L)) _ _ _ _ q27 (@Cash.Proof.normNat ℝ q5 2) q31
     have q33 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q14) rfl
     have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 100) (@Cash.Proof.normAtom ℝ q5 q4) q34
     have q36 := Cash.Proof.normSub _ _ _ _ _ q32 (Cash.Proof.normNeg _ _ _ q35 q33) (@Cash.Proof.aj ℝ _ _ _)
     have q40 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
     have q41 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     have q42 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q43 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
     have q44 := Cash.L.log2Upper _ _ q41 (Cash.Proof.left1 _ _ _ _ _ q42 q43)
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q46 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q46 rfl
     have q48 := Cash.Proof.mulL _ _ _ _ _ _ q45 q47 (@Cash.Proof.aj ℝ _ _ _)
     have q49 := Cash.L.posScaleD _ _ _ 1 q40 q48 (Cash.L.packD _ _ q44)
     have q50 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q49
     have q51 := @Cash.Proof.hpos ℝ q5 (⟨1223914877367121, 0, 16999999⟩) rfl
     have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1223914877367121, 0, 16999999⟩) (⟨1223914877367121, 0, 16999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1223914877367121, 0, 16999999⟩) (⟨0, 1765735900, 16⟩) q46 rfl
     have q54 := Cash.Proof.mulL _ _ _ _ _ _ q52 q53 (@Cash.Proof.aj ℝ _ _ _)
     let q56 : ℝ := Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps
     let q57 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ q56)) 1 Cash.Proof.eps
     let q58 := Cash.Proof.node q24 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q57))
     have q59 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast L)) (@Cash.Proof.normAtom ℝ q5 (log (Nat.cast L)))
     have q60 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ q56)
     have q61 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q56) rfl
     have q62 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q24
     have q63 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
     have q65 := Cash.Proof.left0 _ _ _ _ _ q42 (@Cash.Proof.azl ℝ q5 q64)
     have q66 := Cash.Proof.both _ _ _ _ _ _ _ q63 q65 (@Cash.Proof.azl ℝ q5 q64)
     have q67 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q41 q59 q60 q61 q62 q66
     have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q56) rfl
     let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
     have q71 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q72 := Cash.Proof.left0 _ _ _ _ _ q71 (@Cash.Proof.azl ℝ q5 q70)
     have q73 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
     have q74 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q75 := @Cash.Proof.cLeaf ℝ q5 q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q76 := Cash.Proof.both _ _ _ _ _ _ _ q74 q75 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q77 := @Cash.Proof.cLeaf ℝ q5 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q78 := Cash.Proof.both _ _ _ _ _ _ _ q71 q77 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q79 := @Cash.Proof.sendCmp ℝ q5 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 L hL
     have q80 := Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q70 _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast L)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normNat ℝ _ 1) q74) (@Cash.Proof.ajs ℝ _ q70 _)) q79
     have q81 := Cash.L.negD _ _ 6 q76 (Cash.L.negD _ _ 5 q78 (Cash.L.packD _ _ q80))
     have q83 := fun (q69 : Cash.L.D q70 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q59 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q72 (@Cash.Proof.azr ℝ q5 q24) _ 1 5 _ q69 q73 q81 (@Cash.L.topD ℝ q5 q24) rfl
     have q84 := @Cash.L.weaken ℝ _ q70 1 3 rfl (Cash.L.refute _ _ q83)
     have q85 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q68 q84
     have q86 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q87 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q88 := @Cash.Proof.cLeaf ℝ q5 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q89 := Cash.Proof.both _ _ _ _ _ _ _ q87 q88 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q90 := Cash.Proof.both _ _ _ _ _ _ _ q86 q89 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q92 := fun (q55 : Cash.L.D q58 3) => Cash.L.orClash _ _ _ _ q67 q85 (Cash.L.negD _ _ _ q90 q55)
     have q93 := @Cash.L.unpackD ℝ q5 q58 Cash.Proof.Kind.eq (Cash.L.refute _ _ q92)
     have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 50, 16⟩) (⟨0, 50, 16⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
     have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 50, 16⟩) (⟨0, 50, 16⟩) q46 rfl
     have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 50, 16⟩) (⟨50, 0, 16⟩) (@Cash.Proof.epsR ℝ q5 q57) rfl
     have q97 := Cash.Proof.mulL _ _ _ _ _ _ q95 q96 (@Cash.Proof.aj ℝ _ _ _)
     let q98 := Cash.Proof.leaf ⟨0, 50, 16⟩ q9
     let q99 := Cash.Proof.leaf ⟨50, 0, 16⟩ q57
     have q100 := @Cash.Proof.aj ℝ q5 q98 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 50, 16⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q99)
     have q101 := Cash.Proof.heqMul _ _ _ q93 (Cash.Proof.mulL _ _ _ _ _ _ q94 q97 q100)
     have q102 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1223914877367121, 0, 16999999⟩ Cash.Proof.eps) q98
     have q103 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1765735900, 16⟩) (⟨0, 50, 16⟩) (⟨0, 1765735950, 16⟩) rfl
     have q104 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1765735950, 16⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q99
     have q105 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1223914877367121, 0, 16999999⟩ Cash.Proof.eps) q98) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1765735950, 16⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q99)
     have q106 := Cash.Proof.both _ _ _ _ _ _ _ q102 (Cash.Proof.right0 _ _ _ _ _ q103 q104) q105
     have q107 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q50 q51 q54) q101 q106
     have q108 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
     have q109 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
     have q110 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q111 := Cash.L.log2Lower _ _ q41 (Cash.Proof.left0 _ _ _ _ _ q109 q110)
     have q112 := Cash.Proof.both _ _ _ _ _ _ _ q109 q87 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q113 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q114 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q46 rfl
     have q115 := Cash.Proof.mulL _ _ _ _ _ _ q113 q114 (@Cash.Proof.aj ℝ _ _ _)
     have q116 := Cash.L.posScaleD _ _ _ 2 q108 q115 (Cash.L.negD _ _ 1 q112 (Cash.L.packD _ _ q111))
     have q117 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
     have q118 := Cash.Proof.both _ _ _ _ _ _ _ q74 q117 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q119 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q118 q116)
     have q120 := @Cash.Proof.hpos ℝ q5 (⟨1223914894367121, 0, 16999999⟩) rfl
     have q121 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1223914894367121, 0, 16999999⟩) (⟨0, 1223914894367121, 16999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q122 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1223914894367121, 0, 16999999⟩) (⟨1765735950, 0, 16⟩) q46 rfl
     have q123 := Cash.Proof.mulL _ _ _ _ _ _ q121 q122 (@Cash.Proof.aj ℝ _ _ _)
     let q124 := Cash.Proof.pre (log ε⁻¹) 1 Cash.Proof.eps
     have q125 := @Cash.Proof.cLeaf ℝ q5 q124 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q126 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log ε⁻¹)) q125
     have q127 := @Cash.Proof.aj ℝ q5 q21 (Cash.Proof.leaf ⟨0, 1, 0⟩ q124)
     have q128 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q20 q126 q127) (And.right (And.right (Cash.L.Rules.inv ε)))
     have q129 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q130 := @Cash.Proof.cLeaf ℝ q5 q124 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q131 := Cash.Proof.both _ _ _ _ _ _ _ q129 q130 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     let q132 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
     have q133 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q132 (Cash.Proof.leaf ⟨1, 0, 0⟩ q124)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q131 (Cash.L.packD _ _ q128))
     have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 16⟩) (⟨50, 0, 16⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
     have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 16⟩) (⟨50, 0, 16⟩) (@Cash.Proof.epsR ℝ q5 q124) rfl
     have q136 := Cash.Proof.mulL _ _ _ _ _ _ q134 q135 (@Cash.Proof.aj ℝ _ _ _)
     have q139 := fun (q137 : Cash.L.D q24 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q59 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q72 (@Cash.Proof.azr ℝ q5 q24) _ 1 5 _ (@Cash.L.topD ℝ q5 q70) q73 q81 q137 rfl
     have q140 := @Cash.L.unpackD ℝ q5 q24 Cash.Proof.Kind.ge (Cash.L.refute _ _ q139)
     have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99, 0, 33⟩) (⟨99, 0, 33⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
     have q142 := Cash.Proof.hmul _ _ _ _ _ q140 (@Cash.Proof.hpos ℝ q5 (⟨99, 0, 33⟩) rfl) q141
     have q143 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q133 q136) q142 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q144 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q119 q120 q123) q143 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
       (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q145 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1223914877367121, 0, 16999999⟩) (⟨0, 1223914894367121, 16999999⟩) (⟨0, 1, 0⟩) rfl
     have q146 := @Cash.Proof.aLeaf ℝ q5 q9 (⟨0, 50, 16⟩) (⟨99, 0, 33⟩) (⟨0, 1, 33⟩) rfl
     have q147 := Cash.Proof.both _ _ _ _ _ _ _ q145 q146 (@Cash.Proof.aj ℝ _ _ _)
     have q148 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1765735950, 16⟩) (⟨1765735950, 0, 16⟩) rfl
     have q149 := @Cash.Proof.ajs ℝ q5 q99 (Cash.Proof.leaf ⟨50, 0, 16⟩ q6)
     let q150 := Cash.Proof.node (Cash.Proof.leaf ⟨50, 0, 16⟩ q6) q99
     have q151 := Cash.Proof.both _ _ _ _ _ _ _ q148 q149 (@Cash.Proof.azl ℝ q5 q150)
     let q152 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 33⟩ q9)
     have q153 := Cash.Proof.both _ _ _ _ _ _ _ q147 q151 (@Cash.Proof.aj ℝ q5 q152 q150)
     have q154 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q152 q150) (Cash.Proof.leaf ⟨50, 0, 16⟩ q124)
     have q155 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q107 q144 (Cash.Proof.right0 _ _ _ _ _ q153 q154)
     let q157 := Cash.Proof.node q64 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q124) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14))
     have q158 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 (Nat.cast L)) q61
     let q159 := Cash.Proof.pre ε⁻¹ 1 Cash.Proof.eps
     have q160 := Cash.Proof.preL (Nat.cast L) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q159)
     have q161 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q160 rfl
     have q162 := Cash.Proof.normMul _ _ _ _ _ q158 (@Cash.Proof.normAtom ℝ q5 (ε⁻¹)) q161
     have q163 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (2 * Nat.cast L) ε) q162
     have q164 := Cash.L.linkGiven _ _ _ q163 (@Cash.Proof.normAtom ℝ q5 q4)
     have q165 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q60 (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ ε ε _ _ (@Cash.Proof.normAtom ℝ _ ε) (@Cash.Proof.normAtom ℝ _ ε) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normAtom ℝ q5
       (log ε⁻¹))) q164 q161 (@Cash.Proof.aj ℝ _ q64 _) (@Cash.Proof.both ℝ _ _ _ q64 _ _ _ _ q88 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q130 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _))
     have q166 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Nat.cast L) 1 q159)
     have q167 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q166 rfl
     let q169 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 q159)
     have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q160 rfl
     have q172 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 ε))
     have q174 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q175 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q159)
     have q176 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (ε⁻¹)) q174 q175
     let q181 := Cash.Proof.pre ε 1 Cash.Proof.eps
     have q182 := @Cash.Proof.cLeaf ℝ q5 q181 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q183 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 ε) q182
     have q184 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q181)
     have q185 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q183 q184
     have q187 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q188 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q181)
     have q189 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 ε) q187 q188
     have q190 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q189 hε
     have q192 := fun (q180 : ε ≤ 0) => have q186 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q185 q180 :); have q191 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q186) (Cash.L.negD _ _ 1 q182 (Cash.L.packD _ _ q190)) :);
       (Cash.L.botD _ q191 :)
     have q193 := fun (q171 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q159) 6) => have q179 := (fun (q173 : 0 < ε⁻¹) => have q177 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q176 q173 :); have q178 := (Cash.L.intersect _ 1 _
       (Cash.L.packD _ _ q177) q171 :); (Cash.L.botD _ q178 :) :); (Or.elim (And.left q172) q179 q192 :)
     have q195 := fun (q168 : Cash.L.D q169 6) => Cash.L.Product.conflict _ _ _ q170 _ _ _ (Cash.L.refute _ _ q83) (Cash.L.refute _ _ q193) q168 rfl
     have q196 := @Cash.L.weaken ℝ _ q169 1 3 rfl (Cash.L.refute _ _ q195)
     have q197 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q167 q196
     have q198 := @Cash.Proof.cLeaf ℝ q5 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q199 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q200 := Cash.Proof.both _ _ _ _ _ _ _ q125 q199 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q201 := Cash.Proof.both _ _ _ _ _ _ _ q198 q200 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q203 := fun (q156 : Cash.L.D q157 3) => Cash.L.orClash _ _ _ _ q165 q197 (Cash.L.negD _ _ _ q201 q156)
     have q204 := @Cash.L.unpackD ℝ q5 q157 Cash.Proof.Kind.eq (Cash.L.refute _ _ q203)
     have q205 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 50, 16⟩) (⟨0, 50, 16⟩) (@Cash.Proof.epsR ℝ q5 q57) rfl
     have q206 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 50, 16⟩) (⟨0, 50, 16⟩) (@Cash.Proof.epsR ℝ q5 q124) rfl
     have q207 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 50, 16⟩) (⟨50, 0, 16⟩) (@Cash.Proof.epsR ℝ q5 q14) rfl
     have q208 := Cash.Proof.mulL _ _ _ _ _ _ q206 q207 (@Cash.Proof.aj ℝ _ _ _)
     let q209 := Cash.Proof.leaf ⟨50, 0, 16⟩ q14
     have q210 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 50, 16⟩ q57) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 50, 16⟩ q124) q209)
     have q211 := Cash.Proof.heqMul _ _ _ q204 (Cash.Proof.mulL _ _ _ _ _ _ q205 q208 q210)
     have q213 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 ε) (@Cash.Proof.normAtom ℝ q5 (log ε))
     have q214 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q181)
     have q215 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have q216 := @Cash.Proof.cLeaf ℝ q5 q181 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q217 := Cash.Proof.both _ _ _ _ _ _ _ q74 q216 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q218 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ ε _ _ _ (@Cash.Proof.normOne ℝ _) q183 (@Cash.Proof.aj ℝ _ _ _)) hle
     have q220 := fun (q212 : Cash.L.D q132 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q213 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q71 q214) (@Cash.Proof.azr ℝ q5 q132) 1 _ 6 _ (Cash.L.packD _ _ q190) q215
       (Cash.L.negD _ _ 5 q217 (Cash.L.packD _ _ q218)) q212 rfl
     have q221 := @Cash.L.unpackD ℝ q5 q21 Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q19 (Cash.L.refute _ _ q220))
     have q222 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99, 0, 33⟩) (⟨0, 99, 33⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
     have q223 := Cash.Proof.hmul _ _ _ _ _ q221 (@Cash.Proof.hpos ℝ q5 (⟨99, 0, 33⟩) rfl) q222
     have q224 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q211 q223 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     let q225 := Cash.Proof.leaf ⟨1, 0, 33⟩ q6
     have q226 := @Cash.Proof.aLeaf ℝ q5 q6 (⟨50, 0, 16⟩) (⟨0, 99, 33⟩) (⟨1, 0, 33⟩) rfl
     have q227 := @Cash.Proof.cLeaf ℝ q5 q57 (⟨50, 0, 16⟩) (⟨0, 50, 16⟩) rfl
     have q228 := Cash.Proof.both _ _ _ _ _ _ _ q226 q227 (@Cash.Proof.azr ℝ q5 q225)
     have q229 := Cash.Proof.left1 _ _ _ _ _ q228 (@Cash.Proof.aj ℝ q5 q152 q225)
     have q230 := @Cash.Proof.cLeaf ℝ q5 q124 (⟨50, 0, 16⟩) (⟨0, 50, 16⟩) rfl
     have q231 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 50, 16⟩ q124) q209 (Cash.Proof.leaf ⟨50, 0, 16⟩ q124) Cash.Proof.z q209 q230 (@Cash.Proof.azl ℝ q5 q209)
     have q232 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q152 q225) q209
     have q233 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q155 q224 (Cash.Proof.both _ _ _ _ _ _ _ q229 q231 q232)
     have q234 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 33⟩) (⟨1, 0, 33⟩) rfl
     have q235 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 33⟩) (⟨0, 1, 33⟩) rfl
     have q236 := Cash.Proof.both _ _ _ _ _ _ _ q74 q235 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q237 := Cash.Proof.both _ _ _ _ _ _ _ q236 q234 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q238 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨0, 50, 16⟩) (⟨50, 0, 16⟩) rfl
     have q239 := @Cash.Proof.both ℝ _ q16 q17 (Cash.Proof.node q152 q225) q209 Cash.Proof.z Cash.Proof.z Cash.Proof.z q237 q238 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q241 := fun (q1 : ¬seedPrecision ε + log (Nat.cast L) + 2 ≤ 100 * q4) => have q37 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q38 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5
       (⟨1, 0, 33⟩) rfl) q18 (Cash.L.packD _ _ q37) :); have q39 := (@Cash.L.unpackD ℝ q5 (Cash.Proof.node q16 q17) Cash.Proof.Kind.gt q38 :); have q240 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q233 q239 :);
       (Cash.Proof.hfalse q240 :)
     exact Classical.byContradiction q241)
  have g0 := seed_big hε hle
  have l := log_nonneg (show 1 ≤ (L:ℝ) by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                           have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast L)) q3
                                           have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps))
                                           have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q4 q5
                                           have q8 := @Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 L hL
                                           have q9 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 1) q9
                                           have q11 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                           have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast L)) q10 q11
                                           have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q14 := Cash.Proof.both _ _ _ _ _ _ _ q9 q13 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                           have q16 := fun (q1 : @Not (@LE.le ℝ _ 1 (Nat.cast L))) => have q7 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ q1) :); have q15 := (Cash.Proof.hadd _ _ _ _ _ q7
                                             (Cash.Proof.certify _ _ _ _ q12 q8) q14 :); (Cash.Proof.hfalse q15 :)
                                           exact Classical.byContradiction q16))
  have e : (L*w + budget f.C f.W * L * (seedPrecision ε + log L)) + 2 ≤
      L*w + L * (D * log (2*L/ε)) := by
    have e0 : budget f.C f.W * (seedPrecision ε + log L) + 2 ≤ D * log (2*L/ε) := by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 _ _
       let q2 := budget f.C f.W
       let q3 := log (Nat.cast L)
       have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q5 := log (2 * Nat.cast L / ε)
       let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       let q7 := Cash.Proof.pre q2 (nat_lit 1) Cash.Proof.eps
       have q8 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
       have q9 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q7) rfl
       have q10 := @Cash.Proof.normMul _ q6 _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 1000) (@Cash.Proof.normAtom ℝ q6 q2) q9
       have q11 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1000, 0⟩ q7)
       have q12 := @Cash.Proof.normSub _ q6 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 D) (@Cash.Proof.normNeg _ q6 _ _ _ q10 q8) q11
       have q13 := @Cash.Proof.certify _ q6 Cash.Proof.Kind.ge _ _ _ q12 hD
       have q14 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1000, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
       have q15 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre D 1 Cash.Proof.eps)
       have q16 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) q15 rfl
       let q17 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q7
       have q18 := @Cash.Proof.aj ℝ q6 q17 (Cash.Proof.leaf ⟨1, 0, 999⟩ (Cash.Proof.pre D 1 Cash.Proof.eps))
       have q19 := @Cash.Proof.hmul _ q6 _ _ _ _ _ q13 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 999⟩) rfl) (@Cash.Proof.mulL _ q6 _ _ _ _ _ _ q14 q16 q18)
       have q20 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨17, 0, 49⟩) (⟨17, 0, 49⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q21 := @Cash.Proof.hmul _ q6 _ _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨17, 0, 49⟩) rfl) q20
       let q22 := Cash.Proof.pre (seedPrecision ε) (nat_lit 1) Cash.Proof.eps
       let q23 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q22
       let q24 := Cash.Proof.pre q3 (nat_lit 1) Cash.Proof.eps
       let q25 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q24
       have q26 := @Cash.Proof.normAdd _ q6 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (seedPrecision ε)) (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.aj ℝ q6 q23 q25)
       let q27 := Cash.Proof.node q23 q25
       have q28 := @Cash.Proof.ajs ℝ q6 q27 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
       have q29 := @Cash.Proof.normAdd _ q6 _ _ _ _ _ q26 (@Cash.Proof.normNat ℝ q6 2) q28
       have q30 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q31 := @Cash.Proof.cLeaf ℝ q6 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q32 := @Cash.Proof.cLeaf ℝ q6 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q33 := @Cash.Proof.both _ q6 _ _ _ _ _ _ _ q31 q32 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q34 := @Cash.Proof.both _ q6 _ _ _ _ _ _ _ q30 q33 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       let q35 := Cash.Proof.pre q5 (nat_lit 1) Cash.Proof.eps
       have q36 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q35) (@Eq.refl Bool true)
       have q37 := @Cash.Proof.normMul _ q6 _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 100) (@Cash.Proof.normAtom ℝ q6 q5) q36
       let q38 := Cash.Proof.leaf { p := nat_lit 100, n := nat_lit 0, d := nat_lit 0 } q35
       have q39 := @Cash.Proof.ajs ℝ q6 q38 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
       have q40 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q38) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) (Cash.Proof.leaf ⟨0, 1, 0⟩ q24))
       have q41 := @Cash.Proof.normSub _ q6 _ _ _ _ _ q37 (@Cash.Proof.normNeg _ q6 _ _ _ q29 q34) (@Cash.Proof.right0 _ q6 _ _ _ _ _ q39 q40)
       have q42 := @Cash.Proof.certify _ q6 Cash.Proof.Kind.ge _ _ _ q41 this
       have q43 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 99⟩) (⟨0, 1, 49⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q44 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q35) (@Eq.refl Bool true)
       let q45 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q35
       have q46 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 49⟩ Cash.Proof.eps) q45
       have q47 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 99⟩) (⟨0, 1, 99⟩) (@Cash.Proof.epsR ℝ q6 q22) rfl
       have q48 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 99⟩) (⟨0, 1, 99⟩) (@Cash.Proof.epsR ℝ q6 q24) rfl
       have q49 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 99⟩ q22) (Cash.Proof.leaf ⟨0, 1, 99⟩ q24)
       let q50 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 99 } q22) (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 99 } q24)
       have q51 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 49⟩ Cash.Proof.eps) q45) q50
       have q52 := @Cash.Proof.mulL _ q6 _ _ _ _ _ _ (@Cash.Proof.mulL _ q6 _ _ _ _ _ _ q43 q44 q46) (@Cash.Proof.mulL _ q6 _ _ _ _ _ _ q47 q48 q49) q51
       have q53 := @Cash.Proof.hmul _ q6 _ _ _ _ _ q42 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 99⟩) rfl) q52
       have q54 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨17, 0, 49⟩) (⟨0, 1, 49⟩) (⟨8, 0, 24⟩) rfl
       have q55 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨8, 0, 24⟩ Cash.Proof.eps) q45
       let q56 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 8, n := nat_lit 0, d := nat_lit 24 } Cash.Proof.eps) q45
       have q57 := @Cash.Proof.right0 ℝ q6 (Cash.Proof.leaf ⟨0, 1, 49⟩ Cash.Proof.eps) q45 (Cash.Proof.leaf ⟨17, 0, 49⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨8, 0, 24⟩ Cash.Proof.eps) q56 q54 q55
       have q58 := @Cash.Proof.right0 _ q6 _ _ _ _ _ q57 (@Cash.Proof.aj ℝ q6 q56 q50)
       have q59 := @Cash.Proof.hadd _ q6 Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q21 q53 q58
       have q60 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
       have q61 := @Cash.Proof.normNeg _ q6 _ _ _ (@Cash.Proof.normNat ℝ q6 32) q60
       have q62 := @Cash.Proof.ajs ℝ q6 q23 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
       have q63 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
       have q64 := @Cash.Proof.normSub ℝ q6 (seedPrecision ε) 32 q23 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps) q23) (@Cash.Proof.normAtom ℝ q6 (seedPrecision ε)) q61 q62
       have q65 := @Cash.Proof.certify _ q6 Cash.Proof.Kind.ge _ _ _ q64 g0
       have q66 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 32, 0⟩) (⟨1, 0, 99⟩) (⟨0, 8, 24⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q67 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsR ℝ q6 q22) rfl
       let q68 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 99 } q22
       have q69 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 8, 24⟩ Cash.Proof.eps) q68
       have q70 := @Cash.Proof.hmul _ q6 _ _ _ _ _ q65 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 99⟩) rfl) (@Cash.Proof.mulL _ q6 _ _ _ _ _ _ q66 q67 q69)
       have q71 := @Cash.Proof.normNeg _ q6 _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q72 := @Cash.Proof.normSub ℝ q6 q3 0 q25 Cash.Proof.z q25 (@Cash.Proof.normAtom ℝ q6 q3) q71 (@Cash.Proof.azr ℝ q6 q25)
       have q73 := @Cash.Proof.certify ℝ q6 Cash.Proof.Kind.ge 0 q3 q25 q72 l
       have q74 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsR ℝ q6 q24) rfl
       have q75 := @Cash.Proof.hmul _ q6 _ _ _ _ _ q73 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 99⟩) rfl) q74
       have q76 := @Cash.Proof.aj ℝ q6 q68 (Cash.Proof.leaf ⟨1, 0, 99⟩ q24)
       have q77 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 8, 24⟩ Cash.Proof.eps) (Cash.Proof.node q68 (Cash.Proof.leaf ⟨1, 0, 99⟩ q24))
       have q78 := @Cash.Proof.hadd _ q6 Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q70 q75 (@Cash.Proof.left1 _ q6 _ _ _ _ _ q76 q77)
       have q79 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨8, 0, 24⟩) (⟨0, 8, 24⟩) rfl
       have q80 := @Cash.Proof.left0 ℝ q6 (Cash.Proof.leaf ⟨8, 0, 24⟩ Cash.Proof.eps) q45 (Cash.Proof.leaf ⟨0, 8, 24⟩ Cash.Proof.eps) Cash.Proof.z q45 q79 (@Cash.Proof.azl ℝ q6 q45)
       have q81 := @Cash.Proof.cLeaf ℝ q6 q22 (⟨0, 1, 99⟩) (⟨1, 0, 99⟩) rfl
       have q82 := @Cash.Proof.cLeaf ℝ q6 q24 (⟨0, 1, 99⟩) (⟨1, 0, 99⟩) rfl
       have q83 := @Cash.Proof.both _ q6 _ _ _ _ _ _ _ q81 q82 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q84 := @Cash.Proof.both _ q6 _ _ _ _ _ _ _ q80 q83 (@Cash.Proof.azr ℝ q6 q45)
       have q85 := @Cash.Proof.hadd _ q6 Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q59 q78 q84
       have q86 := @Cash.Proof.preR _ q6 q5 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q7)
       have q87 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q86 rfl
       have q88 := @Cash.Proof.preL _ q6 D _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q35)
       have q89 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) q88 (@Eq.refl Bool true)
       let q90 := Cash.Proof.pre q5 (nat_lit 1) q7
       let q91 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q90
       let q92 := Cash.Proof.pre D (nat_lit 1) q35
       let q93 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 999 } q92
       have q94 := @Cash.Proof.mulL _ q6 _ _ _ _ _ _ q87 q89 (@Cash.Proof.aj ℝ q6 q91 q93)
       have q95 := @Cash.Proof.hmul _ q6 Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q19 q85 q94
       have q96 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨9, 0, 499⟩) (⟨9, 0, 499⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q97 := @Cash.Proof.hmul _ q6 _ _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨9, 0, 499⟩) rfl) q96
       have q98 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q99 := @Cash.Proof.normNeg _ q6 _ _ _ (@Cash.Proof.normOne ℝ q6) q98
       let q100 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q7
       have q101 := @Cash.Proof.ajs ℝ q6 q100 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
       have q102 := @Cash.Proof.normSub _ q6 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q99 q101
       have q103 := @Cash.Proof.certify _ q6 Cash.Proof.Kind.ge _ _ _ q102 (@budget_ok K qi1 ϖ f)
       have q104 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 49⟩) (⟨0, 1, 49⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q105 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 49⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
       let q106 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 49 } q7
       have q107 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 49⟩ Cash.Proof.eps) q106
       have q108 := @Cash.Proof.hmul _ q6 _ _ _ _ _ q103 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 49⟩) rfl) (@Cash.Proof.mulL _ q6 _ _ _ _ _ _ q104 q105 q107)
       have q109 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨9, 0, 499⟩) (⟨0, 1, 49⟩) (⟨0, 1, 499⟩) rfl
       have q110 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 499⟩ Cash.Proof.eps) q106
       let q111 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 499⟩ Cash.Proof.eps) q106
       have q112 := @Cash.Proof.right0 ℝ q6 (Cash.Proof.leaf ⟨0, 1, 49⟩ Cash.Proof.eps) q106 (Cash.Proof.leaf ⟨9, 0, 499⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 499⟩ Cash.Proof.eps) q111 q109 q110
       have q113 := @Cash.Proof.hadd _ q6 Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q97 q108 q112
       have q114 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q115 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 1⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q35) rfl
       let q116 := Cash.Proof.leaf { p := nat_lit 50, n := nat_lit 0, d := nat_lit 0 } q35
       have q117 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q116
       have q118 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q22) rfl
       have q119 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q24) rfl
       have q120 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 1⟩ q22) (Cash.Proof.leaf ⟨0, 1, 1⟩ q24)
       have q121 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q116) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q22) (Cash.Proof.leaf ⟨0, 1, 1⟩ q24))
       have q122 := @Cash.Proof.mulL _ q6 _ _ _ _ _ _ (@Cash.Proof.mulL _ q6 _ _ _ _ _ _ q114 q115 q117) (@Cash.Proof.mulL _ q6 _ _ _ _ _ _ q118 q119 q120) q121
       have q123 := @Cash.Proof.hmul _ q6 _ _ _ _ _ q42 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q122
       have q124 := @Cash.Proof.preL _ q6 q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q22)
       have q125 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q124 rfl
       have q126 := @Cash.Proof.preL _ q6 q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q24)
       have q127 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q126 rfl
       let q128 := Cash.Proof.pre q2 (nat_lit 1) q22
       let q129 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q128
       let q130 := Cash.Proof.pre q2 (nat_lit 1) q24
       let q131 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q130
       have q132 := @Cash.Proof.mulR _ q6 _ _ _ _ _ _ q125 q127 (@Cash.Proof.aj ℝ q6 q129 q131)
       have q133 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
       have q134 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) q86 rfl
       let q135 := Cash.Proof.leaf { p := nat_lit 50, n := nat_lit 0, d := nat_lit 0 } q90
       have q136 := @Cash.Proof.mulR _ q6 _ _ _ _ _ _ q133 q134 (@Cash.Proof.aj ℝ q6 q17 q135)
       have q137 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q17 q135) (Cash.Proof.node q129 q131)
       have q138 := @Cash.Proof.right0 ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q100 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q100 q98 (@Cash.Proof.azl ℝ q6 q100)
       have q139 := @Cash.Proof.hadd ℝ q6 Cash.Proof.Kind.gt Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q100) q100 (@Cash.Proof.hpos ℝ q6
         (⟨1, 0, 0⟩) rfl) q103 q138
       have q140 := @Cash.Proof.hmul _ q6 Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q139 q123 (@Cash.Proof.mulR _ q6 _ _ _ _ _ _ q136 q132 q137)
       have q141 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 49⟩) (⟨0, 1, 49⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
       have q142 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q90) (@Eq.refl Bool true)
       let q143 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 49 } q7
       let q144 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q90
       have q145 := @Cash.Proof.mulL _ q6 _ _ _ _ _ _ q141 q142 (@Cash.Proof.aj ℝ q6 q143 q144)
       have q146 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 49⟩) (⟨0, 1, 99⟩) (@Cash.Proof.epsR ℝ q6 q128) (@Eq.refl Bool true)
       have q147 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 49⟩) (⟨0, 1, 99⟩) (@Cash.Proof.epsR ℝ q6 q130) (@Eq.refl Bool true)
       let q148 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 99 } q128
       let q149 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 99 } q130
       have q150 := @Cash.Proof.mulL _ q6 _ _ _ _ _ _ q146 q147 (@Cash.Proof.aj ℝ q6 q148 q149)
       let q151 := Cash.Proof.node q148 q149
       have q152 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q143 q144) q151
       have q153 := @Cash.Proof.hmul _ q6 Cash.Proof.Kind.ge _ _ _ _ q140 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 49⟩) rfl) (@Cash.Proof.mulL _ q6 _ _ _ _ _ _ q145 q150 q152)
       have q154 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 49⟩) (⟨0, 1, 49⟩) rfl
       have q155 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨0, 1, 499⟩ Cash.Proof.eps)
       have q156 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 499⟩ Cash.Proof.eps) q144
       let q157 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 499 } Cash.Proof.eps) q144
       have q158 := @Cash.Proof.right0 ℝ q6 q143 q144 q111 (Cash.Proof.leaf ⟨0, 1, 499⟩ Cash.Proof.eps) q157 (@Cash.Proof.left1 _ q6 _ _ _ _ _ q154 q155) q156
       have q159 := @Cash.Proof.right0 _ q6 _ _ _ _ _ q158 (@Cash.Proof.aj ℝ q6 q157 q151)
       have q160 := @Cash.Proof.hadd _ q6 Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q113 q153 q159
       have q161 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q124 rfl
       have q162 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q126 rfl
       let q163 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q128
       let q164 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q130
       have q165 := @Cash.Proof.mulR _ q6 _ _ _ _ _ _ q161 q162 (@Cash.Proof.aj ℝ q6 q163 q164)
       have q166 := @Cash.Proof.normMul _ q6 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q26 q165
       let q167 := Cash.Proof.node q163 q164
       have q168 := @Cash.Proof.ajs ℝ q6 q167 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
       have q169 := @Cash.Proof.normAdd _ q6 _ _ _ _ _ q166 (@Cash.Proof.normNat ℝ q6 2) q168
       have q170 := @Cash.Proof.cLeaf ℝ q6 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q171 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 rfl
       have q172 := @Cash.Proof.normMul ℝ q6 D q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps)) q45 (Cash.Proof.leaf ⟨1, 0, 0⟩ q92) (@Cash.Proof.normAtom ℝ q6 D) (@Cash.Proof.normAtom ℝ q6 q5) q171
       let q173 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q92
       have q174 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q173 q167)
       have q175 := @Cash.Proof.left1 _ q6 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q167 q173) q174
       have q176 := @Cash.Proof.normSub _ q6 _ _ _ _ _ q169 (@Cash.Proof.normNeg _ q6 _ _ _ q172 q170) q175
       have q178 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 499⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q179 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) (@Cash.Proof.epsR ℝ q6 q92) (@Eq.refl Bool true)
       have q180 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsR ℝ q6 q128) rfl
       have q181 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsR ℝ q6 q130) rfl
       let q182 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 999 } q128
       let q183 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 999 } q130
       have q184 := @Cash.Proof.mulL _ q6 _ _ _ _ _ _ q180 q181 (@Cash.Proof.aj ℝ q6 q182 q183)
       let q185 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 999 } q92
       let q186 := Cash.Proof.node q182 q183
       have q187 := @Cash.Proof.mulL _ q6 _ _ _ _ _ _ q179 q184 (@Cash.Proof.aj ℝ q6 q185 q186)
       have q188 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 499⟩ Cash.Proof.eps) (Cash.Proof.node q185 q186)
       have q190 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q191 := @Cash.Proof.hmul _ q6 _ _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨32, 0, 0⟩) rfl) q190
       have q192 := @Cash.Proof.right0 ℝ q6 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps) q27 (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q27 q60 (@Cash.Proof.azl ℝ q6 q27)
       have q193 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps) q27
       have q194 := @Cash.Proof.left1 ℝ q6 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps) q23 q25 q27 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps) q27) (@Cash.Proof.aj ℝ q6 q23 q25) q193
       have q195 := @Cash.Proof.hadd _ q6 Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q191 (@Cash.Proof.hadd _ q6 _ _ _ _ _ q65 q73 q194) q192
       have q196 := @Cash.Proof.hmul _ q6 Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q139 q195 q165
       have q197 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨9, 0, 999⟩) (⟨9, 0, 999⟩) (@Cash.Proof.epsR ℝ q6 q128) rfl
       have q198 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨9, 0, 999⟩) (⟨9, 0, 999⟩) (@Cash.Proof.epsR ℝ q6 q130) rfl
       have q199 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨9, 0, 999⟩ q128) (Cash.Proof.leaf ⟨9, 0, 999⟩ q130)
       have q200 := @Cash.Proof.hmul _ q6 Cash.Proof.Kind.gt _ _ _ _ q196 (@Cash.Proof.hpos ℝ q6 (⟨9, 0, 999⟩) rfl) (@Cash.Proof.mulL _ q6 _ _ _ _ _ _ q197 q198 q199)
       have q201 := @Cash.Proof.aLeaf ℝ q6 q128 (⟨1, 0, 999⟩) (⟨9, 0, 999⟩) (⟨1, 0, 99⟩) rfl
       have q202 := @Cash.Proof.aLeaf ℝ q6 q130 (⟨1, 0, 999⟩) (⟨9, 0, 999⟩) (⟨1, 0, 99⟩) rfl
       let q203 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 99 } q128
       let q204 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 99 } q130
       have q205 := @Cash.Proof.both _ q6 _ _ _ _ _ _ _ q201 q202 (@Cash.Proof.aj ℝ q6 q203 q204)
       let q206 := Cash.Proof.node q203 q204
       have q207 := @Cash.Proof.left1 _ q6 _ _ _ _ _ q205 (@Cash.Proof.aj ℝ q6 q185 q206)
       let q208 := Cash.Proof.node q185 q206
       have q209 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 499⟩ Cash.Proof.eps) q208
       have q211 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 499⟩) (⟨1, 0, 499⟩) rfl
       have q212 := @Cash.Proof.left0 ℝ q6 (Cash.Proof.leaf ⟨0, 1, 499⟩ Cash.Proof.eps) q144 (Cash.Proof.leaf ⟨1, 0, 499⟩ Cash.Proof.eps) Cash.Proof.z q144 q211 (@Cash.Proof.azl ℝ q6 q144)
       have q213 := @Cash.Proof.cLeaf ℝ q6 q128 (⟨0, 1, 99⟩) (⟨1, 0, 99⟩) rfl
       have q214 := @Cash.Proof.cLeaf ℝ q6 q130 (⟨0, 1, 99⟩) (⟨1, 0, 99⟩) rfl
       have q215 := @Cash.Proof.both ℝ q6 q148 q149 q203 q204 Cash.Proof.z Cash.Proof.z Cash.Proof.z q213 q214 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q216 := @Cash.Proof.right1 ℝ q6 q185 q206 q151 Cash.Proof.z q185 q215 (@Cash.Proof.azr ℝ q6 q185)
       have q217 := @Cash.Proof.both ℝ q6 q157 q151 (Cash.Proof.leaf ⟨1, 0, 499⟩ Cash.Proof.eps) q208 q144 q185 (Cash.Proof.node q144 q185) q212 q216 (@Cash.Proof.aj ℝ q6 q144 q185)
       have q219 := @Cash.Proof.cLeaf ℝ q6 q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q220 := @Cash.Proof.cLeaf ℝ q6 q92 (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) rfl
       have q221 := @Cash.Proof.both ℝ q6 q91 q93 q144 q185 Cash.Proof.z Cash.Proof.z Cash.Proof.z q219 q220 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q223 := fun (q1 : ¬q2 * (seedPrecision ε + q3) + 2 ≤ D * q5) => have q177 := (@Cash.Proof.certify _ q6 Cash.Proof.Kind.gt _ _ _ q176 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q189 := (@Cash.Proof.hmul _ q6 _ _ _ _ _ q177
         (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 999⟩) rfl) (@Cash.Proof.mulL _ q6 _ _ _ _ _ _ q178 q187 q188) :); have q210 := (@Cash.Proof.hadd _ q6 Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q189 q200
         (@Cash.Proof.left1 _ q6 _ _ _ _ _ q207 q209) :); have q218 := (@Cash.Proof.hadd _ q6 Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q160 q210 q217 :); have q222 := (@Cash.Proof.hadd ℝ q6 Cash.Proof.Kind.ge Cash.Proof.Kind.gt
         (Cash.Proof.node q91 q93) (Cash.Proof.node q144 q185) Cash.Proof.z q95 q218 q221 :); (@Cash.Proof.hfalse _ q6 q222 :)
       exact Classical.byContradiction q223)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _
     let q2 := budget f.C f.W
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := log (2 * Nat.cast L / ε)
     let q5 := D * q4
     let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q7 := @Cash.Proof.sendCmp ℝ q6 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 L hL
     have q8 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 1) q8
     let q10 : ℝ := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)
     have q11 := @Cash.Proof.ajs ℝ q6 q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast L)) q9 q11
     have q13 := Cash.Proof.right0 _ _ _ _ _ q8 (@Cash.Proof.azl ℝ q6 q10)
     have q14 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q12 q7) q13
     let q15 := Cash.Proof.pre q4 1 Cash.Proof.eps
     have q16 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q15)
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 (@Eq.refl Bool true)
     have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 D) (@Cash.Proof.normAtom ℝ q6 q4) q17
     have q19 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (seedPrecision ε) 1 Cash.Proof.eps)
     have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q19) rfl
     have q21 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (log (Nat.cast L)) 1 Cash.Proof.eps)
     have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q21) rfl
     let q23 := Cash.Proof.pre q2 1 (Cash.Proof.pre (seedPrecision ε) 1 Cash.Proof.eps)
     let q24 := Cash.Proof.pre q2 1 (Cash.Proof.pre (log (Nat.cast L)) 1 Cash.Proof.eps)
     let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
     have q26 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q23) q25
     have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.mulR _ _ _ _ _ _ q20 q22 q26)
     have q28 := Cash.Proof.normAdd _ _ _ _ _ q27 (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.left0 ℝ _ q25 _ _ _ _ (@Cash.Proof.ajs ℝ _ q25 _) (@Cash.Proof.aj ℝ _ _ _))
     have q29 := @Cash.Proof.cLeaf ℝ q6 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q30 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q31 := @Cash.Proof.cLeaf ℝ q6 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q32 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q25 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q24) Cash.Proof.z Cash.Proof.z Cash.Proof.z q30 q31
       (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q33 := Cash.Proof.both _ _ _ _ _ _ _ q32 q29 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q34 := Cash.Proof.normSub _ _ _ _ _ q18 (Cash.Proof.normNeg _ _ _ q28 q33) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 e0
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q24) (@Eq.refl Bool true)
     let q38 := Cash.Proof.leaf ⟨0, 1, 1⟩ q24
     have q39 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q38
     have q40 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q23) (@Eq.refl Bool true)
     let q41 := Cash.Proof.pre D 1 q15
     have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q41) (@Eq.refl Bool true)
     let q43 := Cash.Proof.leaf ⟨0, 1, 1⟩ q23
     let q44 := Cash.Proof.leaf ⟨1, 0, 1⟩ q41
     have q45 := Cash.Proof.mulL _ _ _ _ _ _ q40 q42 (@Cash.Proof.aj ℝ q6 q43 q44)
     have q46 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q38) (Cash.Proof.node q43 q44)
     have q47 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q36 q37 q39) q45 q46
     have q48 := Cash.Proof.hmul _ _ _ _ _ q35 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q47
     have q49 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)
     have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q49 rfl
     have q51 := @Cash.Proof.preL ℝ _ (Nat.cast L) Cash.Proof.eps q24 q24 1 (@Cash.Proof.epsL ℝ q6 q24)
     have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q51 (@Eq.refl Bool true)
     let q53 := Cash.Proof.pre (Nat.cast L) 1 q24
     have q54 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ q53)
     have q55 := @Cash.Proof.preL ℝ _ (Nat.cast L) Cash.Proof.eps q23 q23 1 (@Cash.Proof.epsL ℝ q6 q23)
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q55 (@Eq.refl Bool true)
     have q57 := @Cash.Proof.preL ℝ _ (Nat.cast L) Cash.Proof.eps q41 q41 1 (@Cash.Proof.epsL ℝ q6 q41)
     have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q57 (@Eq.refl Bool true)
     let q59 := Cash.Proof.pre (Nat.cast L) 1 q23
     let q60 := Cash.Proof.pre (Nat.cast L) 1 q41
     have q61 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 1⟩ q59) (Cash.Proof.leaf ⟨1, 0, 1⟩ q60)
     have q62 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q50 q52 q54) (Cash.Proof.mulR _ _ _ _ _ _ q56 q58 q61) (@Cash.Proof.ajs ℝ _ _ _)
     have q63 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q14 q48 q62
     have q64 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre w 1 Cash.Proof.eps)
     have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast L) _ _ _ 1 q64) rfl
     have q66 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast L)) (@Cash.Proof.normAtom ℝ q6 w) q65
     have q67 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre q2 1 Cash.Proof.eps)
     have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (Nat.cast L) _ _ _ 1 q67) rfl
     have q69 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 (Nat.cast L)) q68
     have q70 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (seedPrecision ε)) (@Cash.Proof.normAtom ℝ q6 (log (Nat.cast L))) (@Cash.Proof.aj ℝ _ _ _)
     have q71 := Cash.Proof.preL (Nat.cast L) _ _ _ 1 (Cash.Proof.preL q2 _ _ _ 1 q19)
     have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 (@Eq.refl Bool true)
     have q73 := Cash.Proof.preL (Nat.cast L) _ _ _ 1 (Cash.Proof.preL q2 _ _ _ 1 q21)
     have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 (@Eq.refl Bool true)
     have q75 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) (Cash.Proof.leaf ⟨1, 0, 0⟩ q53)
     have q76 := Cash.Proof.normMul _ _ _ _ _ q69 q70 (Cash.Proof.mulR _ _ _ _ _ _ q72 q74 q75)
     have q77 := Cash.Proof.normAdd _ _ _ _ _ q66 q76 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q78 := Cash.Proof.normAdd _ _ _ _ _ q77 (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
     let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
     have q81 := @Cash.Proof.normMul ℝ _ (Nat.cast L) q5 q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q41) q80 (@Cash.Proof.normAtom ℝ q6 (Nat.cast L)) q18 q79
     let q82 := Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre w 1 Cash.Proof.eps)
     let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q82
     have q84 := Cash.Proof.normAdd _ _ _ _ _ q66 q81 (@Cash.Proof.ajs ℝ q6 q83 q80)
     have q85 := @Cash.Proof.cLeaf ℝ q6 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q86 := @Cash.Proof.cLeaf ℝ q6 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q87 := @Cash.Proof.both ℝ _ q80 q83 (Cash.Proof.leaf ⟨0, 1, 0⟩ q60) (Cash.Proof.leaf ⟨0, 1, 0⟩ q82) Cash.Proof.z Cash.Proof.z Cash.Proof.z q85 q86 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q88 := Cash.Proof.normSub _ _ _ _ _ q78 (Cash.Proof.normNeg _ _ _ q84 q87) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left1 ℝ _ _ q83 _ _ _ q86 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q60) (@Eq.refl Bool true)
     have q91 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q59) (@Eq.refl Bool true)
     let q93 := Cash.Proof.leaf ⟨1, 0, 1⟩ q59
     have q94 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q93
     let q95 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q93
     let q96 := Cash.Proof.leaf ⟨0, 1, 1⟩ q60
     have q97 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q91 q92 q94) q90 (@Cash.Proof.aj ℝ q6 q95 q96)
     have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q53) (@Eq.refl Bool true)
     let q99 := Cash.Proof.leaf ⟨1, 0, 1⟩ q53
     have q100 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q95 q96) q99
     have q102 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q93 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) Cash.Proof.z q93 q8 (@Cash.Proof.azl ℝ q6 q93)
     let q103 := Cash.Proof.node q93 q96
     have q104 := @Cash.Proof.left0 ℝ _ q95 q96 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q93 q103 q102 (@Cash.Proof.aj ℝ q6 q93 q96)
     have q105 := @Cash.Proof.aj ℝ q6 q103 (Cash.Proof.node q99 q10)
     have q106 := Cash.Proof.both _ _ _ _ _ _ _ q104 (@Cash.Proof.aj ℝ q6 q99 q10) q105
     have q109 := fun (q1 : ¬Nat.cast L * w + q2 * Nat.cast L * (seedPrecision ε + log (Nat.cast L)) + 2 ≤ Nat.cast L * w + Nat.cast L * q5) => have q89 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q88 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q101 := (Cash.Proof.hmul _ _ _ _ _ q89 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q97 q98 q100) :); have q107 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q101
       (Cash.Proof.certify _ _ _ _ q12 q7) q106 :); have q108 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q63 q107 (@Cash.Proof.both ℝ _ _ _ q103 _ _ _ _ (@Cash.Proof.both ℝ _ _ _ q93 q96 _ _ _
       (@Cash.Proof.cLeaf ℝ _ q59 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q60 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.both ℝ _ _ _ q99 q10 _ _ _ (@Cash.Proof.cLeaf ℝ _ q53 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q108 :)
     exact Classical.byContradiction q109)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _ _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := budget f.C f.W
   let q4 := Nat.cast L * w + q3 * Nat.cast L * (seedPrecision ε + log (Nat.cast L))
   let q5 := rexp q4
   let q6 := log (2 * Nat.cast L / ε)
   let q7 := Nat.cast L * w + Nat.cast L * (D * q6)
   let q8 := rexp q7
   let q9 := q8 / 2
   let q11 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q12 := Cash.Proof.pre q8 1 Cash.Proof.eps
   let q13 := Cash.Proof.leaf ⟨1, 0, 1⟩ q12
   let q14 := Cash.Proof.pre (Cash.L.Lg q13) 1 Cash.Proof.eps
   let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   let q16 := Cash.Proof.pre q5 1 Cash.Proof.eps
   let q17 := Cash.Proof.leaf ⟨2, 0, 0⟩ q16
   let q18 := Cash.Proof.pre (Cash.L.Lg q17) 1 Cash.Proof.eps
   let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
   let q20 := Cash.Proof.node q15 q19
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q11 q12) (@Eq.refl Bool true)
   let q22 := log q8
   have q23 := @And.left (0 < q8) (q22 = q7) (Cash.L.Rules.exp q7)
   have q24 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q8) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q23
   have q25 := @Cash.L.posScaleD ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) q13 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) 1 (@Cash.Proof.hpos ℝ q11 (⟨1, 0, 1⟩) rfl) q21 (Cash.L.packD _ _ q24)
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps) rfl
   have q27 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q11 2) q26
   have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q8) q27 q21
   have q29 := @Cash.Proof.cLeaf ℝ q11 q12 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   let q30 := Cash.Proof.leaf ⟨0, 1, 1⟩ q12
   have q31 := @Cash.Proof.normNeg ℝ _ q9 q13 q30 (Eq.trans (@Cash.Rules.div_rule ℝ q11 q8 2) q28) q29
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 q16) (@Eq.refl Bool true)
   let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
   have q34 := @Cash.Proof.normMul ℝ _ 2 q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q33 q17 (@Cash.Proof.normNat ℝ q11 2) (@Cash.Proof.normAtom ℝ q11 q5) q32
   have q35 := Cash.Proof.normSub _ _ _ _ _ q34 q31 (@Cash.Proof.aj ℝ q11 q17 q30)
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q16) (@Eq.refl Bool true)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q11 q12) rfl
   let q39 := Cash.Proof.leaf ⟨0, 1, 3⟩ q12
   have q40 := Cash.Proof.mulL _ _ _ _ _ _ q37 q38 (@Cash.Proof.aj ℝ q11 q33 q39)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q16) rfl
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q11 q12) rfl
   have q44 := @Cash.Proof.mulL ℝ _ q33 q39 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q17 q30 (Cash.Proof.node q17 q30) q42 q43 (@Cash.Proof.aj ℝ q11 q17 q30)
   have q46 := @Cash.Proof.cLeaf ℝ q11 q12 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q47 := @Cash.Proof.left1 ℝ _ q17 q30 q13 Cash.Proof.z q17 q46 (@Cash.Proof.azr ℝ q11 q17)
   have q48 := @Cash.Proof.cLeaf ℝ q11 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
   have q50 := Cash.Proof.left0 _ _ _ _ _ q48 (@Cash.Proof.azl ℝ q11 q49)
   have q51 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q11 (⟨2, 0, 0⟩) rfl) q42 (@Cash.L.topD ℝ q11 q33)
   have q52 := @Cash.Proof.cLeaf ℝ q11 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q53 := @Cash.Proof.cLeaf ℝ q11 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q54 := Cash.Proof.both _ _ _ _ _ _ _ q52 q53 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q59 := @Cash.Proof.hpos ℝ q11 (⟨100000000, 0, 69314718⟩) rfl
   have q60 := @Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q61 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q62 := @Cash.Proof.azr ℝ q11 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q63 := Cash.L.log2Upper _ _ q60 (Cash.Proof.left1 _ _ _ _ _ q61 q62)
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps) rfl
   have q65 := @Cash.Proof.epsR ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q65 rfl
   have q67 := Cash.Proof.mulL _ _ _ _ _ _ q64 q66 (@Cash.Proof.aj ℝ _ _ _)
   have q68 := Cash.L.posScaleD _ _ _ 1 q59 q67 (Cash.L.packD _ _ q63)
   have q69 := @Cash.L.unpackD ℝ q11 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q68
   have q70 := @Cash.Proof.hpos ℝ q11 (⟨1063470849632879, 0, 24999999⟩) rfl
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1063470849632879, 0, 24999999⟩) (⟨1063470849632879, 0, 24999999⟩) (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps) rfl
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1063470849632879, 0, 24999999⟩) (⟨0, 61370564, 0⟩) q65 rfl
   have q73 := Cash.Proof.mulL _ _ _ _ _ _ q71 q72 (@Cash.Proof.aj ℝ _ _ _)
   have q74 := @Cash.Proof.hpos ℝ q11 (⟨50000000, 0, 34657358⟩) rfl
   have q75 := @Cash.Proof.cLeaf ℝ q11 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q76 := @Cash.Proof.azl ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q77 := Cash.L.log2Lower _ _ q60 (Cash.Proof.left0 _ _ _ _ _ q75 q76)
   have q78 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q79 := Cash.Proof.both _ _ _ _ _ _ _ q75 q78 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps) rfl
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q65 rfl
   have q82 := Cash.Proof.mulL _ _ _ _ _ _ q80 q81 (@Cash.Proof.aj ℝ _ _ _)
   have q83 := Cash.L.posScaleD _ _ _ 2 q74 q82 (Cash.L.negD _ _ 1 q79 (Cash.L.packD _ _ q77))
   have q84 := @Cash.Proof.cLeaf ℝ q11 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q85 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q86 := Cash.Proof.both _ _ _ _ _ _ _ q84 q85 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q87 := @Cash.L.unpackD ℝ q11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q86 q83)
   have q88 := @Cash.Proof.hpos ℝ q11 (⟨1063470799632879, 0, 24999999⟩) rfl
   have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1063470799632879, 0, 24999999⟩) (⟨0, 1063470799632879, 24999999⟩) (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps) rfl
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1063470799632879, 0, 24999999⟩) (⟨61370562, 0, 0⟩) q65 rfl
   have q91 := Cash.Proof.mulL _ _ _ _ _ _ q89 q90 (@Cash.Proof.aj ℝ _ _ _)
   have q92 := @Cash.Proof.aLeaf ℝ q11 Cash.Proof.eps (⟨1063470849632879, 0, 24999999⟩) (⟨0, 1063470799632879, 24999999⟩) (⟨2, 0, 0⟩) rfl
   have q93 := @Cash.Proof.aLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 61370564, 0⟩) (⟨61370562, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q94 := Cash.Proof.both _ _ _ _ _ _ _ q92 q93 (@Cash.Proof.aj ℝ _ _ _)
   have q95 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q69 q70 q73) (Cash.Proof.hmul _ _ _ _ _ q87 q88 q91) q94
   have q96 := @Cash.Proof.epsL ℝ q11 (Cash.Proof.pre w 1 Cash.Proof.eps)
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast L) _ _ _ 1 q96) rfl
   have q98 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 (Nat.cast L)) (@Cash.Proof.normAtom ℝ q11 w) q97
   let q99 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q100 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q99)
   have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 (@Eq.refl Bool true)
   have q102 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 D) (@Cash.Proof.normAtom ℝ q11 q6) q101
   let q103 := Cash.Proof.pre D 1 q99
   have q104 := Cash.Proof.preL (Nat.cast L) _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q103)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 (@Eq.refl Bool true)
   have q106 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 (Nat.cast L)) q102 q105
   have q107 := Cash.Proof.normAdd _ _ _ _ _ q98 q106 (@Cash.Proof.ajs ℝ _ _ _)
   let q108 := Cash.Proof.pre q22 1 Cash.Proof.eps
   have q109 := @Cash.Proof.cLeaf ℝ q11 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q110 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 q22) q109
   let q111 := Cash.Proof.pre (Nat.cast L) 1 q103
   let q112 := Cash.Proof.leaf ⟨1, 0, 0⟩ q111
   let q113 := Cash.Proof.leaf ⟨0, 1, 0⟩ q108
   let q114 := Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre w 1 Cash.Proof.eps)
   let q115 := Cash.Proof.leaf ⟨1, 0, 0⟩ q114
   have q116 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q113 q112) q115
   have q117 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q11 q112 q113) q116
   have q118 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q107 q110 q117) (And.right (Cash.L.Rules.exp q7))
   have q119 := @Cash.Proof.cLeaf ℝ q11 q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q120 := @Cash.Proof.cLeaf ℝ q11 q108 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q121 := @Cash.Proof.cLeaf ℝ q11 q111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q122 := Cash.Proof.leaf ⟨1, 0, 0⟩ q108
   let q123 := Cash.Proof.leaf ⟨0, 1, 0⟩ q111
   have q124 := @Cash.Proof.both ℝ _ q113 q112 q122 q123 Cash.Proof.z Cash.Proof.z Cash.Proof.z q120 q121 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q125 := Cash.Proof.both _ _ _ _ _ _ _ q124 q119 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   let q126 := Cash.Proof.leaf ⟨0, 1, 0⟩ q114
   have q127 := @Cash.L.unpackD ℝ q11 (Cash.Proof.node (Cash.Proof.node q122 q123) q126) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q125 (Cash.L.packD _ _ q118))
   have q128 := @Cash.Proof.cLeaf ℝ q11 q111 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   let q129 := Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre q3 1 (Cash.Proof.pre (log (Nat.cast L)) 1 Cash.Proof.eps))
   have q130 := @Cash.Proof.cLeaf ℝ q11 q129 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q131 := Cash.Proof.both _ _ _ _ _ _ _ q130 q128 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q132 := Cash.Proof.both _ _ _ _ _ _ _ q84 q131 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   let q133 := Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre q3 1 (Cash.Proof.pre (seedPrecision ε) 1 Cash.Proof.eps))
   have q134 := @Cash.Proof.cLeaf ℝ q11 q133 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q135 := Cash.Proof.both _ _ _ _ _ _ _ q132 q134 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q11 q129) (@Eq.refl Bool true)
   have q137 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q11 q111) rfl
   let q138 := Cash.Proof.leaf ⟨1, 0, 1⟩ q129
   let q139 := Cash.Proof.leaf ⟨0, 1, 1⟩ q111
   have q140 := Cash.Proof.mulL _ _ _ _ _ _ q136 q137 (@Cash.Proof.aj ℝ q11 q138 q139)
   let q141 := Cash.Proof.node q138 q139
   have q142 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q141
   have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q11 q133) (@Eq.refl Bool true)
   have q144 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q141) (Cash.Proof.leaf ⟨1, 0, 1⟩ q133)
   have q145 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q26 q140 q142) q143 q144
   have q146 := @Cash.Proof.cLeaf ℝ q11 q133 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q147 := @Cash.Proof.cLeaf ℝ q11 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q148 := @Cash.Proof.cLeaf ℝ q11 q129 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q149 := Cash.Proof.leaf ⟨0, 1, 0⟩ q129
   let q150 := Cash.Proof.leaf ⟨1, 0, 0⟩ q129
   have q151 := @Cash.Proof.both ℝ _ q149 q112 q150 q123 Cash.Proof.z Cash.Proof.z Cash.Proof.z q148 q121 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q152 := Cash.Proof.both _ _ _ _ _ _ _ q147 q151 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q153 := Cash.Proof.both _ _ _ _ _ _ _ q152 q146 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q154 := @Cash.Proof.epsR ℝ q11 (Cash.Proof.pre q3 1 Cash.Proof.eps)
   have q155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (Nat.cast L) _ _ _ 1 q154) rfl
   have q156 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q3) (@Cash.Proof.normAtom ℝ q11 (Nat.cast L)) q155
   have q157 := @Cash.Proof.epsL ℝ q11 (Cash.Proof.pre (seedPrecision ε) 1 Cash.Proof.eps)
   have q158 := Cash.Proof.preL (Nat.cast L) _ _ _ 1 (Cash.Proof.preL q3 _ _ _ 1 q157)
   have q159 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q158 (@Eq.refl Bool true)
   have q160 := @Cash.Proof.epsL ℝ q11 (Cash.Proof.pre (log (Nat.cast L)) 1 Cash.Proof.eps)
   have q161 := Cash.Proof.preL (Nat.cast L) _ _ _ 1 (Cash.Proof.preL q3 _ _ _ 1 q160)
   have q162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q161 (@Eq.refl Bool true)
   have q163 := Cash.Proof.mulR _ _ _ _ _ _ q159 q162 (@Cash.Proof.ajs ℝ _ _ q150)
   have q164 := Cash.Proof.normMul _ _ _ _ _ q156 (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.aj ℝ _ _ _)) q163
   have q165 := Cash.Proof.normAdd _ _ _ _ _ q98 q164 (@Cash.Proof.right1 ℝ _ q150 _ q115 _ _ (@Cash.Proof.ajs ℝ _ q115 _) (@Cash.Proof.aj ℝ _ q150 _))
   have q166 := Cash.Proof.normAdd _ _ _ _ _ q165 (@Cash.Proof.normNat ℝ q11 2) (@Cash.Proof.left0 ℝ _ q150 _ _ _ _ (@Cash.Proof.ajs ℝ _ q150 _) (@Cash.Proof.aj ℝ _ _ _))
   have q167 := @Cash.Proof.cLeaf ℝ q11 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q168 := @Cash.Proof.cLeaf ℝ q11 q129 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q169 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q150 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q149 Cash.Proof.z Cash.Proof.z Cash.Proof.z q167 q168 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q170 := @Cash.Proof.cLeaf ℝ q11 q133 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q171 := Cash.Proof.leaf ⟨1, 0, 0⟩ q133
   let q172 := Cash.Proof.leaf ⟨0, 1, 0⟩ q133
   have q173 := @Cash.Proof.both ℝ _ q171 q115 q172 q126 Cash.Proof.z Cash.Proof.z Cash.Proof.z q170 q119 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q174 := Cash.Proof.both _ _ _ _ _ _ _ q169 q173 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q175 := Cash.Proof.normSub _ _ _ _ _ q107 (Cash.Proof.normNeg _ _ _ q166 q174) (@Cash.Proof.both ℝ _ q112 q115 _ _ _ q172 _ (@Cash.Proof.right1 ℝ _ _ q149 q112 _ _ (@Cash.Proof.ajs ℝ _ q112 q149) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.right1 ℝ _ q172 q126 q115 _ q172 q119 (@Cash.Proof.azr ℝ _ q172)) (@Cash.Proof.aj ℝ _ _ q172))
   have q176 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q175 e
   have q177 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q11 (⟨1, 0, 1⟩) rfl) q145 (Cash.L.negD _ _ 5 q153 (Cash.L.packD _ _ q176))
   let q178 := Cash.Proof.leaf ⟨0, 1, 1⟩ q129
   let q179 := Cash.Proof.leaf ⟨1, 0, 1⟩ q111
   have q180 := @Cash.L.unpackD ℝ q11 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q178 q179)) (Cash.Proof.leaf ⟨0, 1, 1⟩ q133)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q135 q177)
   have q181 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q133) rfl
   have q182 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps) rfl
   have q183 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q129) rfl
   have q184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q111) rfl
   let q185 := Cash.Proof.node q149 q112
   have q186 := @Cash.Proof.mulL ℝ _ q178 q179 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q149 q112 q185 q183 q184 (@Cash.Proof.aj ℝ q11 q149 q112)
   have q187 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q185
   have q188 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q185) q172
   have q189 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q182 q186 q187) q181 q188
   have q190 := Cash.Proof.hmul _ _ _ _ _ q180 (@Cash.Proof.hpos ℝ q11 (⟨2, 0, 0⟩) rfl) q189
   have q191 := @Cash.Proof.cLeaf ℝ q11 q111 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q192 := @Cash.Proof.right1 ℝ _ q149 q112 q123 Cash.Proof.z q149 q191 (@Cash.Proof.azr ℝ q11 q149)
   let q193 := Cash.Proof.node q122 q149
   have q194 := @Cash.Proof.left1 ℝ _ q122 q123 q185 q149 q193 q192 (@Cash.Proof.aj ℝ q11 q122 q149)
   have q195 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q193
   have q196 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q193) (Cash.Proof.node q172 q126)
   have q197 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q194 q195) (@Cash.Proof.ajs ℝ q11 q126 q172) q196
   have q198 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q127 q190 q197
   let q199 := log q5
   let q200 := Cash.Proof.pre q199 1 Cash.Proof.eps
   have q201 := @Cash.Proof.cLeaf ℝ q11 q200 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q202 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 q199) q201
   let q203 := Cash.Proof.leaf ⟨0, 1, 0⟩ q200
   let q204 := Cash.Proof.node q203 q171
   have q205 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q11 q171 q203) (@Cash.Proof.aj ℝ q11 q204 q115)
   have q206 := @Cash.Proof.aj ℝ q11 q150 (Cash.Proof.node q204 q115)
   have q207 := Cash.Proof.normSub _ _ _ _ _ q165 q202 (Cash.Proof.left1 _ _ _ _ _ q205 q206)
   have q208 := @And.right (0 < q5) (q199 = q4) (Cash.L.Rules.exp q4)
   have q209 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q207 q208
   let q211 := Cash.Proof.node (Cash.Proof.node q122 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q57
   have q213 := fun (q210 : Cash.L.D q211 3) => Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked ℝ _ _ _ _ q13 q122 _ q15 _ _ (@Cash.L.linkGiven ℝ _ _ q8 _ q122 (@Cash.Proof.normAtom ℝ q11 q8) (@Cash.Proof.normAtom ℝ q11 q22))
     (@Cash.L.ratio ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkOne ℝ _ _) q60 (@Cash.Proof.hpos ℝ q11 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.hpos ℝ q11 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps)
     (@Eq.refl Bool true)) q61) (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q13) q21 (@Cash.Proof.aj ℝ _ q122 _) (@Cash.Proof.left0 ℝ _ _ q15 _ _ q15 (@Cash.Proof.both ℝ _ q113 _ q122 _ _ _ _ q120 q78 (@Cash.Proof.azl ℝ q11 Cash.Proof.z))
     (@Cash.Proof.azl ℝ _ q15))) (@Cash.L.posScaleD ℝ _ _ q13 _ 3 (@Cash.Proof.hpos ℝ q11 (⟨1, 0, 1⟩) rfl) q21 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (Cash.L.packD _ _ q24))) (@Cash.L.negD ℝ _ q211 _ 3
     (@Cash.Proof.both ℝ _ _ q57 _ q15 _ _ _ (@Cash.Proof.both ℝ _ q122 _ q113 _ _ _ _ q109 q61 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) q48 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) q210)
   have q214 := @Cash.L.unpackD ℝ q11 q211 Cash.Proof.Kind.eq (Cash.L.refute _ _ q213)
   have q215 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q14) rfl
   have q216 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q108) (@Eq.refl Bool true)
   have q217 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q65 rfl
   have q218 := @Cash.Proof.aj ℝ q11 q113 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q219 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q113 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q15
   have q220 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q216 q217 q218) q215 q219
   let q222 := Cash.Proof.leaf ⟨1, 0, 0⟩ q200
   let q223 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q222 q19)
   have q224 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q11 q5) (@Cash.Proof.normAtom ℝ q11 q199)
   have q225 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q222
   have q226 := @Cash.Proof.cLeaf ℝ q11 q200 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q227 := @Cash.Proof.left0 ℝ _ q203 q49 q222 Cash.Proof.z q49 q226 (@Cash.Proof.azl ℝ q11 q49)
   have q228 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q203 q49) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q222 Cash.Proof.z q49 q49 q61 q227 (@Cash.Proof.azl ℝ q11 q49)
   have q229 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q60 q224 (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q17) q32 q225 q228
   have q230 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q11) (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q231 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q5) q230 (@Cash.Proof.azr ℝ q11 q33)
   have q232 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q231 (And.left (Cash.L.Rules.exp q4))
   have q233 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q11 (⟨2, 0, 0⟩) rfl) q42 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q232))
   have q235 := fun (q221 : Cash.L.D q223 3) => Cash.L.orClash _ _ _ _ q229 q233 (@Cash.L.negD ℝ _ q223 _ 3 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q78 (@Cash.Proof.both ℝ _ q222 q19 q203 q49 _ _ _ q201 q53 (@Cash.Proof.azl ℝ q11 Cash.Proof.z))
     (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) q221)
   have q236 := @Cash.L.unpackD ℝ q11 q223 Cash.Proof.Kind.eq (Cash.L.refute _ _ q235)
   have q237 := @Cash.Proof.aLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q238 := @Cash.Proof.aj ℝ q11 q113 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q239 := Cash.Proof.node q222 q20
   have q240 := @Cash.Proof.right1 ℝ _ q222 q19 q15 q20 q239 (@Cash.Proof.aj ℝ q11 q15 q19) (@Cash.Proof.aj ℝ q11 q222 q20)
   have q241 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q113 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q239
   have q242 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q237 q238) q240 q241
   have q243 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q214 q220) q236 q242
   have q244 := @Cash.Proof.ajs ℝ q11 q150 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q245 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q150
   have q246 := Cash.Proof.right1 _ _ _ _ _ q244 (@Cash.Proof.aj ℝ q11 q113 q245)
   have q247 := @Cash.Proof.left0 ℝ _ q203 q171 q222 Cash.Proof.z q171 q226 (@Cash.Proof.azl ℝ q11 q171)
   let q248 := Cash.Proof.node q115 q20
   have q249 := Cash.Proof.both _ _ _ _ _ _ _ q247 (@Cash.Proof.aj ℝ q11 q115 q20) (@Cash.Proof.aj ℝ q11 q171 q248)
   have q250 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q113 q245) (Cash.Proof.node q171 q248)
   have q251 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q209)) q243 (Cash.Proof.both _ _ _ _ _ _ _ q246 q249 q250)
   have q252 := @Cash.Proof.azr ℝ q11 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q253 := @Cash.Proof.azl ℝ q11 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q254 := Cash.Proof.both _ _ _ _ _ _ _ q109 (Cash.Proof.right1 _ _ _ _ _ q148 q252) q253
   have q255 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q256 := @Cash.Proof.cLeaf ℝ q11 q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q257 := @Cash.Proof.right0 ℝ _ q115 q20 q126 Cash.Proof.z q20 q256 (@Cash.Proof.azl ℝ q11 q20)
   have q258 := @Cash.Proof.both ℝ _ q172 q126 q171 q248 Cash.Proof.z q20 q20 q146 q257 (@Cash.Proof.azl ℝ q11 q20)
   have q259 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q20
   have q260 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q254 q255) q258 q259
   have q261 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q198 q251 q260
   have q262 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q95 q261 (@Cash.Proof.right0 ℝ _ _ q20 _ _ q20 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q167 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) (@Cash.Proof.azl ℝ q11 q20))
   have q263 := @Cash.Proof.cLeaf ℝ q11 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q264 := Cash.Proof.both _ _ _ _ _ _ _ q48 q263 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q266 := fun (q1 : ¬2 * q5 ≤ q9) => have q36 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q35 (@Cash.Proof.negLE ℝ _ _ q9 q1) :); have q41 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q11 (⟨1, 0, 1⟩) rfl) q40
     (Cash.L.packD _ _ q36) :); have q45 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q11 (⟨2, 0, 0⟩) rfl) q44 q41 :); have q56 := (fun (q10 : Cash.L.D q20 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
     (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q17) (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q13) q47 q50 _ _ _ 6 q51 q25 q45 (Cash.L.negD _ _ _ q54 q10) (@Eq.refl Bool true) :); have q58 := (@Cash.L.unpackD ℝ q11
     (Cash.Proof.node q57 q49) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q54 (Cash.L.refute _ _ q56)) :); have q265 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q58 q262 q264 :); (Cash.Proof.hfalse q265 :)
   exact Classical.byContradiction q266)

end Fuel
end Crown

end OAI.NumberTheory.RankCircuits.Sharp
